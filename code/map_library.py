"""A systematic library of Belyi-extending maps over Q (sage -python map_library.py).

Source: every Q-rational genus-0 dessin E in BelyiDB of degree <= MAXDEG (an orbit of
size 1 whose stored map is defined over Q), plus the Singerman inclusion maps of
degree 8 and 9 (8T37-7.1_2.2.2.2_3.3.1.1 and 9T27-7.1.1_2.2.2.2.1_3.3.3, realising
Delta(3,3,7) < Delta(2,3,7) and Delta(2,7,7) < Delta(2,3,7)).  For each
such f in Q(x), the Q-rational special points are the rational roots of the
numerator, the denominator and numerator - denominator, together with infinity when
f(infinity) is in {0,1,oo}.  Every ordered triple (P0, P1, Poo) of distinct rational
special points gives the Belyi-extending map phi = f o mu^-1, with mu the Mobius map over
Q sending (P0, P1, Poo) to (0, 1, oo).  Maps are deduplicated up to post-composition
with Aut(P^1, {0,1,oo}), which does not change any monodromy-group invariant.

Output: data/map_library.json with, for each map, the exact rational function, its
source dessin, the exact Belyi-extending check and the numerical wreath recursion.
"""
import json
import os
import sys

import numpy as np

from belyidb import load
from belyidb_maps import raw_maps, sage_map
from monodromy import wreath_recursion

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "data", "map_library.json")
EXTRA = ["8T37-[7,2,3]-71-2222-3311-g0", "9T27-[7,2,3]-711-22221-333-g0"]


def rational_special_points(f):
    from sage.all import QQ, oo
    n, d = f.numerator(), f.denominator()
    pts = set()
    for poly in (n, d, n - d):
        for r, _ in poly.roots(QQ):
            pts.add(r)
    # value at infinity
    if n.degree() > d.degree():
        val = oo
    elif n.degree() < d.degree():
        val = QQ(0)
    else:
        val = n.leading_coefficient() / d.leading_coefficient()
    if val in (0, 1, oo):
        pts.add(oo)
    return sorted(pts, key=lambda p: (p == oo, p if p != oo else 0))


def mobius_inverse(P0, P1, Poo):
    """Return mu^{-1} as a function of the new variable z, where mu(P0,P1,Poo) = (0,1,oo)."""
    from sage.all import QQ, oo, PolynomialRing
    z = PolynomialRing(QQ, "z").fraction_field().gen()
    # mu(x) = ((x-P0)(P1-Poo)) / ((x-Poo)(P1-P0)) with the usual conventions at infinity
    if Poo == oo:
        return P0 + (P1 - P0) * z                     # mu(x) = (x-P0)/(P1-P0)
    if P0 == oo:
        return Poo + (P1 - Poo) / z                   # mu(x) = (P1-Poo)/(x-Poo)
    if P1 == oo:
        return (P0 - Poo * z) / (1 - z)               # mu(x) = (x-P0)/(x-Poo)
    a = (P1 - Poo) / (P1 - P0)
    # z = a (x-P0)/(x-Poo)  =>  x = (z Poo - a P0)/(z - a)
    return (z * Poo - a * P0) / (z - a)


def post_canonical(phi):
    """Canonical representative of {h o phi : h in S_3} (string of reduced fraction)."""
    hs = [lambda w: w, lambda w: 1 - w, lambda w: 1 / w, lambda w: w / (w - 1),
          lambda w: 1 / (1 - w), lambda w: (w - 1) / w]
    return min(str(h(phi)) for h in hs)


def build(maxdeg=6):
    recs = load()
    names = [r["name"] for r in recs if r["genus"] == 0 and r["degree"] <= maxdeg and r["degree"] >= 2
             and r["orbits"] and not r["bad"] and any(len(o) == 1 for o in r["orbits"])]
    names += [n for n in EXTRA]
    library, seen = [], set()
    for name in names:
        try:
            raws = raw_maps(name)
        except FileNotFoundError:
            continue
        for rec in raws:
            if not rec["genus0"]:
                continue
            K, f = sage_map(rec)
            from sage.all import QQ
            if K is not QQ:
                continue
            pts = rational_special_points(f)
            for P0 in pts:
                for P1 in pts:
                    for Poo in pts:
                        if len({str(P0), str(P1), str(Poo)}) < 3:
                            continue
                        phi = f(mobius_inverse(P0, P1, Poo))
                        key = post_canonical(phi)
                        if key in seen:
                            continue
                        seen.add(key)
                        library.append(dict(source=name, map_index=rec["index"], points=[str(P0), str(P1), str(Poo)],
                                            phi=str(phi), degree=max(phi.numerator().degree(), phi.denominator().degree())))
    return library


def finish(library):
    """Exact check + numerical wreath recursion for every map."""
    from sage.all import QQ, PolynomialRing, Infinity
    Rz = PolynomialRing(QQ, "z")
    F = Rz.fraction_field()
    out = []
    for i, m in enumerate(library):
        phi = F(m["phi"])
        N, D = phi.numerator(), phi.denominator()
        def value(pt):
            if pt == Infinity:
                if N.degree() > D.degree():
                    return Infinity
                return N.leading_coefficient() / D.leading_coefficient() if N.degree() == D.degree() else 0
            return Infinity if D(pt) == 0 else N(pt) / D(pt)
        ok_pts = all(value(p) in (0, 1, Infinity) for p in (0, 1, Infinity))
        num = np.array([complex(c) for c in reversed(N.list())])
        den = np.array([complex(c) for c in reversed(D.list())])
        s = max(np.abs(num).max(), np.abs(den).max())
        try:
            _, rec = wreath_recursion(num / s, den / s)
        except Exception as e:  # pragma: no cover
            print("recursion failed", m["source"], e)
            continue
        m = dict(m, extending=ok_pts, recursion=[[list(p), w] for p, w in rec],
                 gamma_order=None)
        out.append(m)
        if i % 50 == 0:
            print(f"  {i}/{len(library)}", flush=True)
    return out


if __name__ == "__main__":
    maxdeg = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    lib = build(maxdeg)
    print(len(lib), "distinct Belyi-extending maps (up to post-composition)")
    from collections import Counter
    print("by degree:", sorted(Counter(m["degree"] for m in lib).items()))
    lib = finish(lib)
    print("all pass the exact {0,1,oo} check:", all(m["extending"] for m in lib))
    json.dump(lib, open(OUT, "w"), default=int)
