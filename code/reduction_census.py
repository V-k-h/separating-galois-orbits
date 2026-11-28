"""Reduction census at tame primes dividing |G| (sage -python reduction_census.py [maxdeg]).

For every genus-0 passport of BelyiDB with reliable orbit data and every prime p dividing |G| but
no cycle length ("tame p"), and for each Galois orbit (one exact Belyi map over its field of
moduli K), decide for every prime P of K above p whether the dessin has potentially good
reduction at P.  By Lemma lem:redcrit(b), in a coordinate z putting any three K-rational cells at
0, 1, oo, this holds iff the other cells stay distinct and away from 0, 1, oo modulo P, i.e. iff
H = z (z - 1) prod_F F(z) (F the remaining cell factors), made monic, has P-integral coefficients
and a P-unit discriminant.  Output: data/reduction_census.json.
"""
import json
import os
import sys
from math import gcd

from belyidb import load
from belyidb_maps import raw_maps, sage_map
from padic_reduction import fibre_factors

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def prime_divisors(n):
    out, q = [], 2
    while q * q <= n:
        if n % q == 0:
            out.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        out.append(n)
    return out


def coordinate_product(f, d):
    """(K, H): H in K[z] as above, for three K-rational cells moved to 0, 1, oo."""
    from sage.all import PolynomialRing, matrix
    K = f.parent().base_ring()
    facs, S = fibre_factors(f, d)
    u, w = S.gens()
    assert sum(g.degree() for _, _, g in facs) == d + 2
    lin = [(lab, e, g) for lab, e, g in facs if g.degree() == 1]
    if len(lin) < 3:
        return K, None
    norm = lin[:3]
    pts = []
    for _, _, g in norm:
        a, b = g.coefficient({u: 1, w: 0}), g.coefficient({u: 0, w: 1})
        pts.append((-b, a))
    (u0, w0), (u1, w1), (ui, wi) = pts
    br = lambda P, Q: P[0] * Q[1] - P[1] * Q[0]
    c1, c2 = br((u1, w1), (ui, wi)), br((u1, w1), (u0, w0))
    Mi = matrix(K, [[w0 * c1, -u0 * c1], [wi * c2, -ui * c2]]).inverse()
    R = PolynomialRing(K, "z")
    z = R.gen()
    H = z * (z - 1)
    for lab, e, g in facs:
        if any(g is n[2] for n in norm):
            continue
        gz = R(g(Mi[0, 0] * z + Mi[0, 1], Mi[1, 0] * z + Mi[1, 1]))
        if gz.degree() < g.degree():          # a cell went to z = oo: impossible for a distinct cell
            raise ValueError("non-normalising cell at infinity")
        H *= gz
    return K, H / H.leading_coefficient()


def good_at(K, H, P, p):
    """P = None means K = QQ and the prime p."""
    from sage.all import QQ
    if P is None:
        return all(QQ(c).valuation(p) >= 0 for c in H.list()) and QQ(H.discriminant()).valuation(p) == 0
    return all(c == 0 or K(c).valuation(P) >= 0 for c in H.list()) and K(H.discriminant()).valuation(P) == 0


def main(maxdeg=9, maxfield=16, shard=0, nshards=1):
    from sage.all import QQ
    db = [r for r in load() if r["genus"] == 0 and r["orbits"] and not r["bad"] and r["degree"] <= maxdeg]
    db = [r for i, r in enumerate(db) if i % nshards == shard]
    if nshards == 1:
        outpath = os.path.join(DATA, "reduction_census.json")
    else:
        os.makedirs(os.path.join(DATA, "census_shards"), exist_ok=True)
        outpath = os.path.join(DATA, "census_shards", "reduction_census.%d.json" % shard)
    out = []
    for rec in db:
        name, d, order = rec["name"], rec["degree"], rec["group_order"]
        parts = name.split("-")[2:5]
        lengths = {int(c) for part in parts for c in part}
        tame = [p for p in prime_divisors(order) if all(l % p for l in lengths)]
        if not tame:
            continue
        try:
            maps = [m for m in raw_maps(name) if m["genus0"]]
        except FileNotFoundError:
            continue
        entry = dict(name=name, group_order=order, orbit_sizes=[len(o) for o in rec["orbits"]],
                     tame_primes=tame, maps=[])
        seen = set()
        for m in maps:
            key = (str(m["field"]), m["expr"].replace("nu%d" % m["index"], "nu"))
            if key in seen:                                # a conjugate of an orbit already done
                continue
            seen.add(key)
            if m["field"] is not None and len(m["field"]) - 1 > maxfield:
                entry["maps"].append(dict(index=m["index"], error="field degree > %d" % maxfield))
                continue
            try:
                K, f = sage_map(m)
                K, H = coordinate_product(f, d)
            except Exception as exc:                       # noqa: BLE001
                entry["maps"].append(dict(index=m["index"], error=str(exc)[:80]))
                continue
            deg = 1 if K is QQ else int(K.degree())
            row = dict(index=m["index"], degree=deg,
                       field="Q" if K is QQ else str(K.defining_polynomial()), primes={})
            if H is None:
                row["error"] = "fewer than three rational cells"
                entry["maps"].append(row)
                continue
            for p in tame:
                if K is QQ:
                    row["primes"][str(p)] = [dict(e=1, f=1, good=good_at(QQ, H, None, p))]
                else:
                    row["primes"][str(p)] = [dict(e=int(P.ramification_index()), f=int(P.residue_class_degree()),
                                                  good=good_at(K, H, P, p)) for P in K.primes_above(p)]
            entry["maps"].append(row)
        out.append(entry)
        print(name, entry["orbit_sizes"], "tame", tame,
              [(r.get("degree"), {p: [(x["e"], x["f"], int(x["good"])) for x in v] for p, v in r.get("primes", {}).items()})
               if "error" not in r else r["error"] for r in entry["maps"]], flush=True)
        json.dump(out, open(outpath, "w"), indent=1, default=int)
    json.dump(out, open(outpath, "w"), indent=1, default=int)


def merge(nshards):
    out = []
    for k in range(nshards):
        out += json.load(open(os.path.join(DATA, "census_shards", "reduction_census.%d.json" % k)))
    out.sort(key=lambda e: e["name"])
    json.dump(out, open(os.path.join(DATA, "reduction_census.json"), "w"), indent=1, default=int)
    print("merged", len(out), "passports")


if __name__ == "__main__":
    if sys.argv[1:2] == ["merge"]:
        merge(int(sys.argv[2]))
    else:
        main(*(int(a) for a in sys.argv[1:]))
