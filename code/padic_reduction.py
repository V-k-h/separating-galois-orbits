"""Degeneration of genus-0 dessins at p (sage -python padic_reduction.py [p ...]).

For a genus-0 dessin with Belyi map beta over its field of moduli K (BelyiDB), the cells are the
points of P^1 over 0, 1, oo, grouped into K-irreducible factors F of the homogenised fibre
polynomials (each factor = cells of one length e over one point).  Three K-rational cells with
fixed labels (fibre, length) are moved to 0, 1, oo by a Moebius map; z is the new coordinate.
For each prime P of K above p, with v = v_P / e(P/p) (so v(p) = 1), and each factor F we record
  * how many roots reduce to 0, 1, oo (Newton polygons of F(z), F(z + 1), z^deg F(1/z));
  * the valuations of differences of roots within F and between factors (Newton polygons of
    resultants Res_z(F(z), G(z + y))), positive values meaning collisions mod P.
The marked configuration has good reduction at P iff no root reduces to 0, 1, oo except the
three normalising cells and no two roots collide.  Output: data/padic_reduction.json.
"""
import json
import os
import sys
from collections import Counter
from fractions import Fraction

from belyidb_maps import raw_maps, sage_map
from belyidb import load
from census import convert, quotient_index
from invariants import form
from monodromy import monodromy

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")

NAMES = ["8T50-[10,10,3]-521-521-3311-g0", "9T33-[10,10,4]-522-522-42111-g0",
         "9T34-[10,12,6]-5211-432-3222-g0", "9T34-[14,12,2]-72-432-222111-g0",
         "9T34-[14,3,6]-72-33111-3222-g0", "9T34-[15,20,2]-531-54-222111-g0",
         "9T34-[20,4,6]-54-42111-3222-g0", "9T34-[7,14,4]-711-72-411111-g0"]


def newton_slopes(coeffs, val):
    """Valuations of the roots of sum c_i y^i (coeffs low to high), via the Newton polygon."""
    pts = [(i, val(c)) for i, c in enumerate(coeffs) if c != 0]
    if not pts:
        return []
    # lower convex hull
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    out = []
    if pts[0][0] > 0:                       # roots at y = 0
        out += [Fraction(10 ** 9)] * pts[0][0]
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        s = Fraction(y1 - y2) / (x2 - x1)   # root valuation = -slope
        out += [s] * (x2 - x1)
    return out


def fibre_factors(f, d):
    """[(fibre, e, homogeneous factor)] for beta = f over K (univariate factorisation, then
    homogenise; a missing degree is a factor w^k, i.e. the point x = oo)."""
    from sage.all import PolynomialRing
    K = f.parent().base_ring()
    S = PolynomialRing(K, ["u", "w"])
    u, w = S.gens()
    num, den = f.numerator(), f.denominator()
    out = []
    for lab, poly in (("0", num), ("1", num - den), ("oo", den)):
        for g, e in poly.factor():
            if g.degree() > 0:
                out.append((lab, int(e), S(sum(c * u ** i * w ** (g.degree() - i)
                                              for i, c in enumerate(g.list())))))
        if poly.degree() < d:
            out.append((lab, d - poly.degree(), w))
    return out, S


def run_map(f, primes, d):
    from sage.all import PolynomialRing, QQ, matrix
    K = f.parent().base_ring()
    facs, S = fibre_factors(f, d)
    u, w = S.gens()
    # sanity: number of cells is d + 2 - 2g with g = 0
    ncells = sum(g.degree() for _, _, g in facs)
    assert ncells == d + 2, (ncells, d)
    labels = Counter((lab, e) for lab, e, g in facs for _ in range(g.degree()))
    # normalising cells: K-rational cells with unique label, by fibre order then length desc
    order = {"0": 0, "1": 1, "oo": 2}
    uniq = sorted([(order[lab], -e, lab, e, g) for lab, e, g in facs
                   if g.degree() == 1 and labels[(lab, e)] == 1], key=lambda t: t[:2])
    assert len(uniq) >= 3, "fewer than three canonical rational cells"
    norm = uniq[:3]
    pts = []
    for _, _, lab, e, g in norm:
        a, b = g.coefficient({u: 1, w: 0}), g.coefficient({u: 0, w: 1})   # a u + b w = 0
        pts.append((-b, a))                                               # (u : w)
    (u0, w0), (u1, w1), (ui, wi) = pts
    br = lambda P, Q: P[0] * Q[1] - P[1] * Q[0]
    # Moebius M with M(P0) = 0, M(P1) = 1, M(Pinf) = oo:
    # z = [X,P0][P1,Pinf] / ([X,Pinf][P1,P0]);  as matrix on (u, w)
    c1 = br((u1, w1), (ui, wi))
    c2 = br((u1, w1), (u0, w0))
    Mz = matrix(K, [[w0 * c1, -u0 * c1], [wi * c2, -ui * c2]])     # (u,w) -> (zn, zd)
    Mi = Mz.inverse()
    R = PolynomialRing(K, "z")
    z = R.gen()
    factors = []
    for lab, e, g in facs:
        # g(u, w) with (u, w) = Mi (z, 1)
        uu = Mi[0, 0] * z + Mi[0, 1]
        ww = Mi[1, 0] * z + Mi[1, 1]
        gz = R(g(uu, ww))
        is_norm = any(g is n[4] for n in norm)
        factors.append(dict(label=f"{lab}:{e}", deg=g.degree(), gz=gz, norm=is_norm))
    res = {}
    for p in primes:
        for iP, P in enumerate(K.primes_above(p) if K is not QQ else [None]):
            if P is None:
                val = lambda c, p=p: Fraction(int(QQ(c).valuation(p)))
                e_P, f_P = 1, 1
                Pname = str(p)
            else:
                e_P, f_P = int(P.ramification_index()), int(P.residue_class_degree())
                val = lambda c, P=P, e_P=e_P: Fraction(int(K(c).valuation(P)), e_P)
                Pname = f"{p}.{iP}"
            rows = []
            for F in factors:
                if F["norm"]:
                    continue
                gz = F["gz"]
                deg_drop = F["deg"] - gz.degree()          # roots at z = oo
                v0 = newton_slopes(gz.list(), val)
                v1 = newton_slopes(gz(z + 1).list(), val)
                to0 = sum(1 for s in v0 if s > 0)
                to1 = sum(1 for s in v1 if s > 0)
                toinf = deg_drop + sum(1 for s in v0 if s < 0)
                rows.append(dict(label=F["label"], deg=F["deg"], to0=to0, to1=to1, toinf=toinf))
            # collisions: pairwise differences among roots of the non-normalising factors and
            # the normalising points (which sit at 0, 1, oo and are covered above)
            coll = []
            fl = [F for F in factors if not F["norm"]]
            for i, F in enumerate(fl):
                for j in range(i, len(fl)):
                    G = fl[j]
                    Ky = PolynomialRing(K, "y")
                    Kyz = PolynomialRing(Ky, "zz")
                    yy, Z = Ky.gen(), Kyz.gen()
                    A = Kyz([Ky(c) for c in F["gz"].list()])
                    B = sum(Ky(c) * (Z + yy) ** k for k, c in enumerate(G["gz"].list()))
                    r = A.resultant(B)
                    cl = [K(c) for c in Ky(r).list()]
                    if i == j:                 # remove the deg F zero roots y = 0 (a = b)
                        k0 = F["gz"].degree()
                        cl = cl[k0:]
                    sl = newton_slopes(cl, val)
                    pos = sorted(s for s in sl if s > 0)
                    if pos:
                        coll.append(dict(pair=(F["label"], G["label"]),
                                         n_pairs=len(pos) if i != j else len(pos) // 2,
                                         vals=sorted(set(str(s) for s in pos))))
            good = all(r_["to0"] == r_["to1"] == r_["toinf"] == 0 for r_ in rows) and not coll
            res[f"p={p} P={Pname} e={e_P} f={f_P}"] = dict(good=good, rows=rows, collisions=coll)
    return dict(normalising=[f"{n[2]}:{n[3]}" for n in norm], primes=res)


def main(primes=(5, 7)):
    from sage.all import QQ
    db = load()
    qidx = quotient_index(db)
    rec_by = {r["name"]: r for r in db}
    out = []
    for name in NAMES:
        d = int(name.split("T")[0])
        sizes = [len(o) for o in rec_by[name]["orbits"]]
        seen_fields, maps = {}, []
        for rec in raw_maps(name):
            if not rec["genus0"]:
                continue
            key = tuple(rec["field"]) if rec["field"] else None
            K, f = sage_map(rec)
            if K is QQ:
                # identify the orbit of a Q-rational map by its monodromy
                from belyidb_maps import numeric, embeddings
                num, den = numeric(f, embeddings(K)[0])
                (s0, s1), _ = monodromy(num, den)
                lab = qidx.get(form((s0, s1)))
                key = ("Q", lab)
            if key in seen_fields:
                continue
            seen_fields[key] = True
            maps.append((key, K, f))
        print("==", name, "orbit sizes", sizes, flush=True)
        recs = []
        for key, K, f in maps:
            r = run_map(f, primes, d)
            fld = "Q" if K is QQ else str(K.defining_polynomial())
            orbit = key[1] if key[0] == "Q" else None
            r.update(field=fld, degree=1 if K is QQ else K.degree(), orbit=str(orbit))
            recs.append(r)
            print(f"  field {fld} (deg {r['degree']}, orbit {orbit if orbit is not None else '?'}),"
                  f" normalising cells {r['normalising']}", flush=True)
            for P, x in r["primes"].items():
                bad = [f"{w['label']}x{w['deg']}->0:{w['to0']},1:{w['to1']},oo:{w['toinf']}"
                       for w in x["rows"] if w["to0"] or w["to1"] or w["toinf"]]
                cl = [f"{c['pair'][0]}~{c['pair'][1]} ({c['n_pairs']} pair(s), v={'/'.join(c['vals'])})"
                      for c in x["collisions"]]
                print(f"    {P}: {'GOOD' if x['good'] else 'bad'}"
                      + (("  to 0/1/oo: " + "; ".join(bad)) if bad else "")
                      + (("  collisions: " + "; ".join(cl)) if cl else ""), flush=True)
        out.append(dict(name=name, orbit_sizes=sizes, maps=recs))
        json.dump(out, open(os.path.join(DATA, "padic_reduction.json"), "w"), indent=1, default=str)


if __name__ == "__main__":
    main(tuple(int(a) for a in sys.argv[1:]) or (5, 7))
