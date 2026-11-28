"""Exact resolvent certificate for the type-IV tail of Proposition prop:row1at7 (sage -python row1_resolvent.py).

The tail polynomial is f = X^8 + X^4 - X^2 - u X + 4 over F_7(u).  Its 70 sums of four roots s_S are the roots of
P70(Y) = prod_S (Y - s_S); as the roots sum to 0, s_{S^c} = -s_S, so P70(Y) = R35(Y^2), where R35 is the resolvent of
the squares of the sums of four roots.  The coefficients of P70 are polynomials with integer coefficients in those of
f (symmetric functions), so we compute P70 over Q[u] for the lift of f to Z[u], from the power sums of the roots
(sum_S e^{t s_S} = e_4(e^{t r_1}, ..., e^{t r_8}), Newton's identities), and reduce modulo 7.  Then we check that
R7 = U^7 + U^5 - U^4 + 4 U^3 + 5 u^2 divides R35 in F_7[u][U].  This replaces the check at specialisations of u in
row1_wewers_check.py by an exact one.
"""
from sage.all import GF, QQ, PolynomialRing, ZZ, factorial

R = PolynomialRing(QQ, "u")
u = R.gen()
N = 70
f = [ZZ(4), -u, ZZ(-1), ZZ(0), ZZ(1), ZZ(0), ZZ(0), ZZ(0), ZZ(1)]   # coefficients of X^0..X^8
f = [R(c) for c in f]
# power sums p_m of the roots, m = 0..N (Newton's identities for a monic polynomial of degree 8)
n = 8
e = [R(1)] + [(-1) ** k * f[n - k] for k in range(1, n + 1)]          # elementary symmetric functions
p = [R(n)]
for m in range(1, N + 1):
    s = R(0)
    for k in range(1, min(m, n) + 1):
        if k < m:
            s += (-1) ** (k - 1) * e[k] * p[m - k]
        else:
            s += (-1) ** (k - 1) * k * e[k]
    p.append(s)
# q_k(t) = sum_i e^{k t r_i} as truncated power series in t with coefficients in Q[u]
S = PolynomialRing(R, "t")
t = S.gen()


def trunc(g):
    return S({i: c for i, c in g.dict().items() if i <= N})


def q(k):
    return S({m: (k ** m) * p[m] * (QQ(1) / factorial(m)) for m in range(N + 1)})


q1, q2, q3, q4 = q(1), q(2), q(3), q(4)
e4 = trunc(trunc(trunc(q1 * q1) * trunc(q1 * q1)) - 6 * trunc(trunc(q1 * q1) * q2) + 3 * trunc(q2 * q2)
           + 8 * trunc(q1 * q3) - 6 * q4) * (QQ(1) / 24)
P = [e4[m] * factorial(m) for m in range(N + 1)]                       # power sums of the 70 values s_S
assert P[0] == 70
# Newton's identities: coefficients c_k of prod (Y - s_S) = sum_k (-1)^k E_k Y^(70-k)
E = [R(1)]
for k in range(1, N + 1):
    E.append(R(sum((-1) ** (i - 1) * E[k - i] * P[i] for i in range(1, k + 1)) * (QQ(1) / k)))
assert all(c.denominator() == 1 for Ek in E for c in Ek.coefficients())
F7 = GF(7)
Ru = PolynomialRing(F7, "u")
RU = PolynomialRing(Ru, "U")
U = RU.gen()
uu = Ru.gen()
Ek7 = [Ru([F7(ZZ(c)) for c in Ek.list()]) for Ek in E]
# P70(Y) = sum_k (-1)^k E_k Y^(70-k); odd k must give 0 (P70 is even), and R35(U) = sum over even k
for k in range(1, N + 1, 2):
    assert Ek7[k] == 0, "P70 not even mod 7"
R35 = sum(Ek7[k] * U ** ((N - k) // 2) for k in range(0, N + 1, 2))
assert R35.degree() == 35
R7 = U ** 7 + U ** 5 - U ** 4 + 4 * U ** 3 + 5 * uu ** 2
q_, r_ = R35.quo_rem(R7)
print("R35 has degree", R35.degree(), "in U; remainder of division by R7:", r_)
assert r_ == 0
print("R7 divides R35 exactly in F_7[u][U]: CHECK PASSED")
