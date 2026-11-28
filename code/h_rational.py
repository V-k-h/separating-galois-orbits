"""The realisations of Singerman's inclusion (h) that separate 8T46-8_3.2.2.1_4.2.2 are one map over Q
(sage -python h_rational.py).

The base map of (h) is the 6T8 map f(x) = -27(x^2-2)/(x^2(2x-3)^2(2x+3)^2), with cone points +-sqrt2 (over 0, simple)
and oo (over 0, ramification 4).  Sending (sqrt2, oo, -sqrt2) or (-sqrt2, oo, sqrt2) to (0, 1, oo) gives the same map
H(z) = -108 z (z-1)^4 / ((z+1)^2 (z^2-34z+1)^2) = T o W5 o L, T(z) = z/(z-1), L(z) = ((z-1)/(z+1))^2.  Its recursion
passes the exact test of biset_certificate.py, and the composite monodromy groups on the two orbits of
8T46-[8,6,4]-8-3221-422-g1 have different orders.  Writes data/h_rational.log.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, PolynomialRing, NumberField, PermutationGroup  # noqa: E402
import numpy as np  # noqa: E402
import sympy as S  # noqa: E402
import singerman as Sg  # noqa: E402
from belyidb import load  # noqa: E402
from census import convert  # noqa: E402
from monodromy import wreath_recursion, compose  # noqa: E402
import biset_certificate as BC  # noqa: E402

LINES = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    LINES.append(s)


f = Sg.exact_maps("6T8-[4,3,2]-411-33-222-g0")[0]
x = f.parent().gen()
say("stored 6T8 map f =", f.factor())
say("f == -27(x^2-2)/(x^2(2x-3)^2(2x+3)^2):", f == -27 * (x**2 - 2) / (x**2 * (2*x - 3)**2 * (2*x + 3)**2))
Kq = NumberField(PolynomialRing(QQ, "s")([-2, 0, 1]), "r2"); r2 = Kq.gen()
Rz = PolynomialRing(Kq, "z").fraction_field(); z = Rz.gen()
fK = Rz(f.numerator().change_ring(Kq)(z)) / Rz(f.denominator().change_ring(Kq)(z))
def pull(c0, cinf):          # source 0 -> c0, 1 -> oo (ramification-4 point), oo -> cinf
    mu = (-cinf * z + c0) / (1 - z)          # mu(0) = c0, mu(1) = oo, mu(oo) = cinf
    num = f.numerator(); den = f.denominator()
    return Rz(num.change_ring(Kq)(mu)) / Rz(den.change_ring(Kq)(mu))
H1, H2 = pull(r2, -r2), pull(-r2, r2)
Hclaim = -108 * z * (z - 1)**4 / ((z + 1)**2 * (z**2 - 34*z + 1)**2)
say("H(sqrt2 -> 0, oo -> 1, -sqrt2 -> oo) equals the claimed H:", H1 == Hclaim, "; the other assignment gives the same map:", H2 == Hclaim)
W5 = 27 * z**2 * (z - 1) / (3*z - 4)**3
L = ((z - 1) / (z + 1))**2
T = lambda w: w / (w - 1)
say("H == T o W5 o L:", T(W5.subs(z=L)) == Hclaim)
# recursion of H, certified exactly
Hs = S.sympify("-108*z*(z-1)**4/((z+1)**2*(z**2-34*z+1)**2)")
n, d = [np.array([complex(c) for c in S.Poly(v, S.Symbol("z")).all_coeffs()]) for v in S.fraction(Hs)]
sc = max(abs(n).max(), abs(d).max())
_, rec = wreath_recursion(n / sc, d / sc)
R = [[list(map(int, p)), [list(w) for w in ws]] for p, ws in rec]
say("recursion of H certified exactly (peripheral certificate):", BC.certify_rational("H", Hs, R))
db = {r["name"]: r for r in load()}
name = "8T46-[8,6,4]-8-3221-422-g1"
for oi, orb in enumerate(db[name]["orbits"]):
    orders = []
    for t in orb:
        C = compose(R, *convert(t))
        orders.append(PermutationGroup([[v + 1 for v in g] for g in C]).order())
    say(name, "orbit", oi, "size", len(orb), "composite monodromy orders", orders)

open(os.path.join(HERE, "..", "data", "h_rational.log"), "w").write("\n".join(LINES) + "\n")
