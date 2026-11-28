# Non-degeneracy invariants for the two characteristic-0 solutions of row 8 (Proposition prop:charp):
# N = x^7 (x^2 + a x + b), M = (x - 1)^7 (x - r)^2, D = N - M.  A solution is non-degenerate in
# characteristic p iff lc(D), disc(D), Res(N, M), disc(x^2 + a x + b), b and r - 1 are nonzero mod p.
# Run: sage -python row8_nondegeneracy.py  (output in data/row8_nondegeneracy.log)
from sage.all import ZZ, PolynomialRing, factor

R = PolynomialRing(ZZ, "x")
x = R.gen()
for a, b, r in [(-5, 8, -1), (3, -24, -5)]:
    assert a == -2 * r - 7 and b == r**2 + 14 * r + 21 and (r + 1) * (r + 5) == 0
    Q = x**2 + a * x + b
    N = x**7 * Q
    M = (x - 1)**7 * (x - r)**2
    D = N - M
    assert D.degree() == 5
    inv = [("lc(D)", D.leading_coefficient()), ("disc(D)", D.discriminant()),
           ("Res(N,M)", N.resultant(M)), ("disc(Q)", Q.discriminant()), ("b", ZZ(b)), ("r-1", ZZ(r - 1))]
    bad = sorted(set(p for _, v in inv for p, _ in factor(v)))
    print((a, b, r), "; ".join("%s = %s" % (n, factor(v)) for n, v in inv), "; degenerate exactly at p in", bad)
