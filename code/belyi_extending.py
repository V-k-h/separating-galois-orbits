"""A library of Belyi-extending maps over Q and their (cached) wreath recursions.
Run with `sage -python` (exact checks use Sage).

Each map is phi = num/den with integer/rational coefficients (numpy order, highest
degree first).  `check` verifies phi({0,1,oo}) in {0,1,oo} and that all critical
values lie in {0,1,oo} (exactly, with sympy).
"""
import json
import os
from fractions import Fraction

import numpy as np
import sympy as sp

from monodromy import wreath_recursion

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "..", "data", "wreath_recursions.json")
z = sp.symbols("z")

# name -> sympy expression in z
MAPS = {
    # degree 1: Aut(P^1, {0,1,oo}) = S_3
    "id": z,
    "1-z": 1 - z,
    "1/z": 1 / z,
    "z/(z-1)": z / (z - 1),
    "1/(1-z)": 1 / (1 - z),
    "(z-1)/z": (z - 1) / z,
    # powers (Wood's mu_n)
    "z^2": z ** 2,
    "z^3": z ** 3,
    # Belyi polynomials B_{a,b} = (a+b)^(a+b)/(a^a b^b) z^a (1-z)^b; B_{1,1} = 4z(1-z)
    "4z(1-z)": 4 * z * (1 - z),
    "B21": sp.Rational(27, 4) * z ** 2 * (1 - z),
    "B31": sp.Rational(256, 27) * z ** 3 * (1 - z),
    "B22": 16 * z ** 2 * (1 - z) ** 2,
    # Wood's cubic maps (Section 4 of Belyi-extending maps paper)
    "W2": -2 * z ** 3 + 3 * z ** 2,
    "W3": (z ** 3 + 3 * z ** 2) / 4,
    "W4": 27 * z ** 2 * (z - 1) / (3 * z - 1) ** 3,
    "W5": z ** 2 * (z - 1) / (z - sp.Rational(4, 3)) ** 3,
    # Wood's nu_2 and the S_3-quotient map xi
    "nu2": (z ** 2 + 1) ** 2 / (z ** 2 - 1) ** 2,
    "xi": 27 * z ** 2 * (z - 1) ** 2 / (4 * (z ** 2 - z + 1) ** 3),
}

MOBIUS = ["id", "1-z", "1/z", "z/(z-1)", "1/(1-z)", "(z-1)/z"]


def num_den(expr):
    n, d = sp.fraction(sp.together(expr))
    pn, pd = sp.Poly(n, z), sp.Poly(d, z)
    return ([complex(c) for c in pn.all_coeffs()], [complex(c) for c in pd.all_coeffs()])


def check(name):
    """Exact verification in Sage that MAPS[name] is Belyi-extending over Q:
    phi({0,1,oo}) is contained in {0,1,oo} and every critical value is in {0,1,oo}."""
    from sage.all import QQ, PolynomialRing, Infinity
    Rz = PolynomialRing(QQ, "z")
    Z = Rz.gen()
    n, d = sp.fraction(sp.together(MAPS[name]))
    N = Rz([QQ(str(c)) for c in reversed(sp.Poly(n, z).all_coeffs())])
    D = Rz([QQ(str(c)) for c in reversed(sp.Poly(d, z).all_coeffs())])
    g = N.gcd(D)
    N, D = N // g, D // g
    deg = max(N.degree(), D.degree())

    def value(pt):
        if pt == Infinity:
            if N.degree() > D.degree():
                return Infinity
            return N.leading_coefficient() / D.leading_coefficient() if N.degree() == D.degree() else 0
        return Infinity if D(pt) == 0 else N(pt) / D(pt)
    pts = {str(p): value(p) for p in (0, 1, Infinity)}
    W = N.derivative() * D - N * D.derivative()
    crit_vals = set()
    for fac, _ in W.factor():
        K = fac.splitting_field("u") if fac.degree() > 1 else QQ
        for rt, _ in fac.change_ring(K).roots():
            dv = D.change_ring(K)(rt)
            crit_vals.add("oo" if dv == 0 else str(N.change_ring(K)(rt) / dv))
    # a critical point at infinity maps to phi(oo), already required to lie in {0,1,oo}
    ok_pts = all(v in (0, 1, Infinity) for v in pts.values())
    return dict(degree=deg, points={k: str(v) for k, v in pts.items()}, critical_values=sorted(crit_vals),
                belyi_extending=ok_pts and crit_vals <= {"0", "1", "oo"})


def recursion(name):
    cache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}
    if name not in cache:
        num, den = num_den(MAPS[name])
        _, rec = wreath_recursion(np.array(num), np.array(den))
        cache[name] = [[list(p), w] for p, w in rec]
        json.dump(cache, open(CACHE, "w"), indent=0)
    return [(tuple(p), [list(w) for w in ws]) for p, ws in cache[name]]


if __name__ == "__main__":
    for name in MAPS:
        c = check(name)
        rec = recursion(name)
        print(f"{name:10s} deg={c['degree']} extending={c['belyi_extending']} 0,1,oo->{list(c['points'].values())} "
              f"crit.values={c['critical_values']}")
        if c["degree"] <= 2:
            print(f"{'':10s} recursion g0: perm {rec[0][0]} words {rec[0][1]};  g1: perm {rec[1][0]} words {rec[1][1]}")
