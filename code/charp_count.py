"""Tame genus-0 Belyi maps in characteristic p (sage -python charp_count.py).

For a genus-0 passport whose ramification indices are all prime to p, a tame cover of P^1 over
F_p-bar branched at 0, 1, oo with that passport is a rational function with the prescribed
multiplicities (Riemann-Hurwitz leaves no room for further ramification).  By Grothendieck's
theory of the tame fundamental group, such covers lift uniquely to characteristic 0, so their
number equals the number of dessins of the passport with good reduction at a fixed prime above p.
We count them as the points of a zero-dimensional normal-form ideal, saturated by the
non-degeneracy conditions, over QQ (all dessins) and over GF(p).

Normal forms (canonical points: unique cells of their kind):
  9T34-7.1.1_7.2_4.1^5:   beta = N/(N - M),  N = x^7 (x^2 + a x + b),  M = (x - 1)^7 (x - r)^2,
                          deg(N - M) = 5  (the 4-fold pole at x = oo).
  8T50-5.2.1_5.2.1_3.3.1.1: beta = N/D,  N = x^5 (x - 1)^2 (x - s),  D = Q1^3 Q2 (monic quadratics),
                          beta(oo) = 1 with multiplicity 5: N - D = k (x - t)^2 (x - u).
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def count_points(I, conds):
    """Number of points over the algebraic closure of V(I) at which no polynomial in conds
    vanishes.  Each minimal associated prime P is irreducible over the base field, so a
    condition either lies in P (vanishes at all its points) or vanishes at none of them."""
    total, bad_dim = 0, []
    for P in I.minimal_associated_primes():
        if any(c in P for c in conds):
            continue
        if P.dimension() != 0:
            bad_dim.append(P)
            continue
        total += P.vector_space_dimension()
    assert not bad_dim, "non-degenerate positive-dimensional component"
    return total


def s9_pair(F):
    from sage.all import PolynomialRing
    R = PolynomialRing(F, ["a", "b", "r"], order="degrevlex")
    a, b, r = R.gens()
    Rx = PolynomialRing(R, "x")
    x = Rx.gen()
    N = x ** 7 * (x ** 2 + a * x + b)
    M = (x - 1) ** 7 * (x - r) ** 2
    Dp = N - M
    eqs = [Dp[k] for k in (8, 7, 6)]
    Q = x ** 2 + a * x + b
    D5 = sum(Dp[k] * x ** k for k in range(6))
    conds = [Dp[5], a ** 2 - 4 * b, b, 1 + a + b, r - 1, r, D5.discriminant(), D5.resultant(Q),
             D5.resultant(x - r), D5[0], D5(1), Q.resultant(x - r), Q.resultant(x - 1)]
    return count_points(R.ideal(eqs), conds)


def s8_521(F):
    from sage.all import PolynomialRing
    R = PolynomialRing(F, ["s", "p1", "p0", "q1", "q0"], order="degrevlex")
    s, p1, p0, q1, q0 = R.gens()
    Rx = PolynomialRing(R, "x")
    x = Rx.gen()
    N = x ** 5 * (x - 1) ** 2 * (x - s)
    Q1 = x ** 2 + p1 * x + p0
    Q2 = x ** 2 + q1 * x + q0
    D = Q1 ** 3 * Q2
    E = N - D                                   # leading x^8 terms cancel
    eqs = [E[k] for k in (7, 6, 5, 4)]
    E3 = sum(E[k] * x ** k for k in range(4))
    eqs.append(E3.discriminant())              # a double root over 1
    # the double root must not be a triple root: the second derivative must not vanish there
    E3d = E3.derivative()
    conds = [E3[3], E3d.discriminant(), s, s - 1, Q1.discriminant(), Q2.discriminant(),
             Q1.resultant(Q2), N.resultant(D), E3.resultant(D), E3.resultant(N)]
    return count_points(R.ideal(eqs), conds)


def main():
    from sage.all import QQ, GF
    out = {}
    for name, fn, primes in (("9T34-7.1.1_7.2_4.1^5", s9_pair, (5, 3, 11, 13)),
                             ("8T50-5.2.1_5.2.1_3.3.1.1", s8_521, (7, 11, 13))):
        res = {"0": int(fn(QQ))}
        for p in primes:
            res[str(p)] = int(fn(GF(p)))
        out[name] = res
        print(name, res, flush=True)
    json.dump(out, open(os.path.join(DATA, "charp_count.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
