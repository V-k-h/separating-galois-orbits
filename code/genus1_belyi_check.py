"""Exact check that the stored genus-1 maps of the two passports of genus1_monodromy.py are Belyi maps
(sage -python genus1_belyi_check.py).

For phi = N/D on E: y^2 + a1 x y + a3 y = f(x), reduce N - t D modulo the equation to A_t(x) y + B_t(x).  The
x-coordinates of the affine points of phi^-1(t) are the roots of R_t(x)/G(x) (genus1_monodromy.py), with
multiplicity the sum of the multiplicities of the points above them.  Let disc(t) be the discriminant in x of R_t/G
and lead(t) its leading coefficient.  For t outside {0, 1} with disc(t) lead(t) != 0 the fibre has d distinct affine
points, so t is not a branch value.  For each root t0 of disc * lead outside {0, 1} we check over Q(t0):
  * lead(t0) != 0 (no point at infinity of E in the fibre);
  * every multiple root x0 of R_t0/G is a double root with A_t0(x0) = B_t0(x0) = 0, and the two points above x0
    are distinct ((a1 x0 + a3)^2 + 4 f(x0) != 0); then both lie in the fibre and both are simple.
So the fibre over t0 is reduced, and phi is unramified outside {0, 1, oo}: a Belyi map.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import PolynomialRing, gcd  # noqa: E402

from genus1_monodromy import exact, read_maps, split_top, _reduce_y  # noqa: E402


def pencil_AB(rec, K, a):
    """A_t(x), B_t(x) in K[t][x] (as in genus1_monodromy.exact)."""
    from sage.all import Integer, RealNumber
    from sage.repl.preparse import preparse
    nu = K.gen() if K.degree() > 1 else K(1)
    env = {"nu": nu, "Integer": Integer, "RealNumber": RealNumber}
    k = rec["index"]
    R = PolynomialRing(K, "x,y,t")
    x, y, t = R.gens()
    env.update({"x": x, "y": y})
    phi = eval(preparse(rec["expr"].replace("nu%d" % k, "nu")), env)
    N, D = R(phi.numerator()), R(phi.denominator())
    W = y ** 2 + a[0] * x * y + a[2] * y - (x ** 3 + a[1] * x ** 2 + a[3] * x + a[4])
    F = N - t * D
    while F.degree(y) >= 2:
        F = _reduce_y(F, W, y)
    return F.coefficient({y: 1}), F.coefficient({y: 0}), (x, t)


def to_T_X(poly, xt, T, X):
    x, t = xt
    out = X(0)
    for (ex, ey, et), c in poly.dict().items():
        assert ey == 0
        out += c * T.gen() ** et * X.gen() ** ex
    return out


def check(name, rec):
    K, a, P, G = exact(rec)
    T = PolynomialRing(K, "t")
    t = T.gen()
    X = PolynomialRing(T, "X")
    F = sum(t ** k * X([T(c) for c in p.list()]) for k, p in enumerate(P) if p != 0)
    disc, lead = T(F.discriminant()), T(F.leading_coefficient())
    Araw, Braw, xt = pencil_AB(rec, K, a)
    A, Bp = to_T_X(Araw, xt, T, X), to_T_X(Braw, xt, T, X)
    bad = []
    for q, _ in (disc * lead).factor():
        if q.degree() == 1 and q(0) == 0 or q(1) == 0 and q.degree() == 1:
            continue
        L = K.extension(q, "t0") if q.degree() > 1 else K
        t0 = L.gen() if q.degree() > 1 else -q[0] / q[1]
        if lead(t0) == 0:
            bad.append("degree drop at a root of %s" % q)
            continue
        XL = PolynomialRing(L, "x")
        xv = XL.gen()
        Ft0 = XL([c(t0) for c in F.list()])
        A0 = XL([c(t0) for c in A.list()])
        B0 = XL([c(t0) for c in Bp.list()])
        fx = xv ** 3 + a[1] * xv ** 2 + a[3] * xv + a[4]
        g = gcd(Ft0, Ft0.derivative())
        if g.degree() == 0:
            continue
        # every multiple root: multiplicity 2, A = B = 0 there, two distinct points
        if gcd(g, g.derivative()).degree() > 0:
            bad.append("root of multiplicity > 2 over %s" % q)
            continue
        if (Ft0 % (g ** 3)) == 0 if g.degree() > 0 else False:
            bad.append("multiplicity 3")
        if (A0 % g) != 0 or (B0 % g) != 0:
            bad.append("multiple root not from an x-collision over %s" % q)
            continue
        dy = (a[0] * xv + a[2]) ** 2 + 4 * fx
        if gcd(dy, g).degree() > 0:
            bad.append("collision at a 2-torsion x over %s" % q)
    return bad


ok_all = True
for name in ["7T6-[7,5,5]-7-511-511-g1", "7T7-[6,6,6]-61-61-322-g1"]:
    for rec in read_maps(name):
        bad = check(name, rec)
        ok_all &= not bad
        print(name, "map", rec["index"], "Belyi map" if not bad else "NOT CERTIFIED: %s" % bad, flush=True)
print("all stored maps are Belyi maps:", ok_all)
