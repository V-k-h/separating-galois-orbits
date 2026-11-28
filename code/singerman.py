"""Pullbacks along Singerman's inclusions of triangle groups (sage -python singerman.py).

An inclusion Delta < Delta' of triangle groups is realised by a Belyi map psi between
the orbifolds; its three source cone points are the points over the target cone
points whose ramification index is smaller than the cone order.  When the cone points
are not all rational, psi cannot be normalised over Q, but the set of realisations
(all assignments of the cone points to 0, 1, oo, over all complex embeddings) is
Galois-stable and Galois preserves the cone TYPE of each point.  Hence, for each type
pattern T, the multiset of fingerprints of psi_r o beta over the realisations r with
pattern T is a Galois invariant of the dessin beta.

By the pullback theorem, for A_d/S_d monodromy a non-generic fingerprint means
that beta is a pullback psi_r^* E; E is extracted as the quotient of Mon(psi_r o beta)
by a block system transverse to the sheets.
"""
import json
import os
from collections import defaultdict

import numpy as np

from belyidb import load
from belyidb_maps import raw_maps, sage_map
from census import convert, quotient_index
from invariants import form
from monodromy import compose, wreath_recursion
from perm import cycle_type, genus, s_inf, transitive_id

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")

# family -> (source of psi, list of cone types (fibre, ramification index))
# fibre labels refer to the stored map's fibres over 0, 1, oo.
FAMILIES = {
    "k: D(2,n,2n)<D(2,3,2n) [3]": ("W5", [("0", 2), ("0", 1), ("1", 1)]),
    "j: D(3,n,3n)<D(2,3,3n) [4]": ("4T4-[3,3,2]-31-31-22-g0", [("0", 3), ("0", 1), ("1", 1)]),
    "j': D(3,n,3n)<D(2,3,3n) [4]": ("4T4-[3,3,2]-31-31-22-g0", [("1", 3), ("1", 1), ("0", 1)]),
    "i: D(n,2n,2n)<D(2,4,2n) [4]": ("4T3-[4,2,2]-4-22-211-g0", [("oo", 2), ("oo", 1), ("oo", 1)]),
    "h: D(n,4n,4n)<D(2,3,4n) [6]": ("6T8-[4,3,2]-411-33-222-g0", [("0", 4), ("0", 1), ("0", 1)]),
    "g: D(4,4,5)<D(2,4,5) [6]": ("6T14-[5,4,2]-51-411-222-g0", [("0", 1), ("1", 1), ("1", 1)]),
    "c: D(3,3,7)<D(2,3,7) [8]": ("8T37-[7,2,3]-71-2222-3311-g0", [("0", 1), ("oo", 1), ("oo", 1)]),
    "b: D(2,7,7)<D(2,3,7) [9]": ("9T27-[7,2,3]-711-22221-333-g0", [("0", 1), ("0", 1), ("1", 1)]),
}


def exact_maps(src):
    from sage.all import QQ, PolynomialRing
    if src == "W5":
        z = PolynomialRing(QQ, "x").fraction_field().gen()
        return [z ** 2 * (z - 1) / (z - QQ(4) / 3) ** 3]
    out = []
    for rec in raw_maps(src):
        if rec["genus0"]:
            K, f = sage_map(rec)
            if K is QQ:
                out.append(f)
    return out


def typed_points(f):
    """{(fibre, e): [complex points]} including the point at infinity (as None)."""
    from sage.all import QQbar
    n, d = f.numerator(), f.denominator()
    deg = max(n.degree(), d.degree())
    res = defaultdict(list)
    for lab, poly in (("0", n), ("1", n - d), ("oo", d)):
        for g, e in poly.factor():
            for r, _ in g.roots(QQbar):
                res[(lab, e)].append(complex(r))
        if deg - poly.degree() > 0:
            res[(lab, deg - poly.degree())].append(None)
    return res


def mobius_inv(c0, c1, cinf):
    if cinf is None:
        return (c1 - c0, c0, 0, 1)
    if c0 is None:
        return (cinf, c1 - cinf, 1, 0)
    if c1 is None:
        return (-cinf, c0, -1, 1)
    return (cinf * (c1 - c0), -c0 * (c1 - cinf), (c1 - c0), -(c1 - cinf))


def compose_numeric(f, M):
    """Coefficients (highest first) of f((a z + b)/(c z + d))."""
    a, b, c, d = M
    n, dn = f.numerator(), f.denominator()
    deg = max(n.degree(), dn.degree())
    def hom(poly):
        out = np.zeros(1, dtype=complex)
        coeffs = [complex(x) for x in poly.list()]
        tot = np.zeros(deg + 1, dtype=complex)
        for k, ck in enumerate(coeffs):
            term = np.array([ck], dtype=complex)
            for _ in range(k):
                term = np.convolve(term, [a, b])
            for _ in range(deg - k):
                term = np.convolve(term, [c, d])
            tot = tot + np.concatenate([np.zeros(deg + 1 - len(term)), term])
        return tot
    num, den = hom(n), hom(dn)
    s = max(np.abs(num).max(), np.abs(den).max())
    num, den = num / s, den / s
    # strip leading zeros
    while abs(num[0]) < 1e-12 and len(num) > 1:
        num = num[1:]
    while abs(den[0]) < 1e-12 and len(den) > 1:
        den = den[1:]
    return num, den


def realisations(family):
    src, cone = FAMILIES[family]
    out = []
    for f in exact_maps(src):
        pts = typed_points(f)
        avail = []
        for t in set(cone):
            need = cone.count(t)
            assert len(pts[t]) == need, (family, t, pts[t])
            avail += [(t, p) for p in pts[t]]
        from itertools import permutations
        for (t0, c0), (t1, c1), (ti, ci) in permutations(avail, 3):
            num, den = compose_numeric(f, mobius_inv(c0, c1, ci))
            _, rec = wreath_recursion(num, den)
            out.append(dict(pattern=(t0, t1, ti), rec=rec, degree=max(len(num), len(den)) - 1))
    return out


def fingerprint(gens):
    from sage.all import libgap
    G = libgap.Group([libgap.PermList([v + 1 for v in g]) for g in gens])
    return (int(G.Size()), int(len(G.AllBlocks())))


def transverse_quotients(C, d):
    from pullbacks import block_systems_full, quotient
    out = []
    for system in block_systems_full(C):
        if all(len({v // d for v in b}) == len(b) for b in system) and len(system[0]) > 1:
            out.append(quotient(C, system))
    return out


def main():
    db = {r["name"]: r for r in load()}
    qidx = quotient_index(list(db.values()))
    census = json.load(open(os.path.join(DATA, "census.json")))
    reals = {fam: realisations(fam) for fam in FAMILIES}
    for fam, rs in reals.items():
        print(f"{fam}: {len(rs)} realisations, degree {rs[0]['degree']}", flush=True)
    results = []
    for r in census:
        orbits = db[r["name"]]["orbits"]
        reps = [convert(o[0]) for o in orbits]
        d = len(reps[0][0])
        inv = [dict() for _ in reps]
        pulls = [[] for _ in reps]
        for fam, rs in reals.items():
            by_pat = defaultdict(lambda: [[] for _ in reps])
            for x in rs:
                for oi, D in enumerate(reps):
                    C = compose(x["rec"], *D)
                    fp = fingerprint(C)
                    by_pat[x["pattern"]][oi].append(fp)
            for pat, lists in by_pat.items():
                # generic value = the most common fingerprint over all orbits and realisations
                for oi in range(len(reps)):
                    inv[oi][(fam, pat)] = tuple(sorted(lists[oi]))
        sigs = [repr(sorted(v.items())) for v in inv]
        part0 = r["combos"]["all"]["partition"]
        from sweep import refine
        part = refine(part0, sigs)
        sing_part = refine([list(range(len(reps)))], sigs)
        # extract pullbacks where Singerman separates
        details = []
        if len(sing_part) > 1:
            for fam, rs in reals.items():
                for x in rs:
                    for oi, D in enumerate(reps):
                        C = compose(x["rec"], *D)
                        for Q in transverse_quotients(C, d):
                            lab = qidx.get(form(Q))
                            details.append(dict(orbit=oi, family=fam, pattern=x["pattern"],
                                                E_types=[cycle_type(t) for t in (Q[0], Q[1], s_inf(*Q))],
                                                E_genus=genus(*Q), E_label=lab[:2] if lab else None,
                                                E_degree=len(Q[0])))
        res = dict(name=r["name"], orbit_sizes=r["orbit_sizes"], partition_battery=part0,
                   partition_singerman=sing_part, partition_combined=part,
                   newly_separated=len(part) > len(part0), details=details)
        results.append(res)
        flag = "NEW" if res["newly_separated"] else ""
        print(f"{r['name']:40s} battery {part0} singerman {sing_part} combined {part} {flag}", flush=True)
    json.dump(results, open(os.path.join(DATA, "singerman.json"), "w"), indent=1, default=str)


if __name__ == "__main__":
    main()
