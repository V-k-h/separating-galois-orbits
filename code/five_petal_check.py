"""Petal trees versus the joint lifting invariant (python3 five_petal_check.py v_1 ... v_k, k odd; default 2 3 4 5 6).

Independent numerical check of Theorem thm:fivepetal (k = 5) and of its extension to a centre of any odd
valency k. A tree has a white centre of valency k joined to black petals of distinct valencies v_1..v_k,
petal j carrying v_j - 1 white leaves; n = sum v_j. The (k-1)! trees are the cyclic orders of the petals.
We fix s1 (the petal cycles) and let s0 run over the k-cycles of the central edges; sinf = (s0 s1)^-1
(left composition).

Ambient group: S_n with E = 2.S_n^+ (n even), A_n with E = 2.A_n (n odd). Lifts are computed in a
spinor representation (Jordan-Wigner), applied to vectors only, so n up to about 30 is cheap:
  n even: Cl_n on n/2 qubits, transposition (i j) -> (g_i - g_j)/sqrt2;
  n odd:  Cl_n^0 ~ Cl_{0,n-1} on (n-1)/2 qubits, f_i = u_i u_n -> i*g_i; even permutations are lifted
          as products of pairs of transpositions.
Lifted classes: odd-order lifts where the order is odd; otherwise transport by conjugation from a fixed
reference lift (by even conjugators when n is odd).  J(T) is computed as the N-orbit (N = S_n) of the
tuple (refined classes; product of lifts), exactly as in Definition def:jointlift, and the Galois action
A_u is computed from the discrepancies m(C,u).  Checked: (1) all lifts multiply to +-1; (2) J takes two
values, (k-1)!/2 trees each, and J(T_pi) = J(T_pi') iff sgn(pi) = sgn(pi'); (3) for units u, A_u maps
the J-value of sign s to the J-value of sign s*chi(u), chi the quadratic character of
Q(sqrt((-1)^((k-1)/2) v_1...v_k n)).
"""
import itertools
import math
import sys

import numpy as np
import scipy.sparse as sp

VAL = tuple(int(x) for x in sys.argv[1:]) if len(sys.argv) > 1 else (2, 3, 4, 5, 6)
K = len(VAL)
assert K % 2 == 1 and K >= 3 and len(set(VAL)) == K and min(VAL) >= 1
n = sum(VAL)
ODD = n % 2 == 1
X = sp.csr_matrix(np.array([[0, 1], [1, 0]], dtype=complex))
Y = sp.csr_matrix(np.array([[0, -1j], [1j, 0]], dtype=complex))
Z = sp.csr_matrix(np.array([[1, 0], [0, -1]], dtype=complex))
I2 = sp.identity(2, dtype=complex, format="csr")


def jordan_wigner(m):
    """2m Hermitian anticommuting matrices squaring to 1, on m qubits."""
    out = []
    for k in range(m):
        for P in (X, Y):
            M = sp.csr_matrix(np.array([[1]], dtype=complex))
            for f in [Z] * k + [P] + [I2] * (m - k - 1):
                M = sp.kron(M, f, format="csr")
            out.append(M)
    return out


if ODD:
    G = jordan_wigner((n - 1) // 2)          # n - 1 gammas
    F = [1j * g for g in G]                   # f_i = u_i u_{n-1}, i < n-1
    DIM = G[0].shape[0]
    ID = sp.identity(DIM, dtype=complex, format="csr")

    def uu(x, y):
        """matrix of u_x u_y in Cl_n^0 (0-based, special index n-1)."""
        s = n - 1
        if x == y:
            return ID
        if x < s and y < s:
            return -(F[x] @ F[y])
        if y == s:
            return F[x]
        return -F[y]

    def pair_matrix(t1, t2):
        (i, j), (k, l) = t1, t2
        M = (uu(i, k) - uu(i, l) - uu(j, k) + uu(j, l)) * 0.5
        return sp.csr_matrix(M)
else:
    G = jordan_wigner(n // 2)
    DIM = G[0].shape[0]

    def trans_matrix(t):
        i, j = t
        return sp.csr_matrix((G[i] - G[j]) / math.sqrt(2))

_cache = {}


def factor(key):
    if key not in _cache:
        _cache[key] = pair_matrix(*key) if ODD else trans_matrix(key)
    return _cache[key]


# ---------------- permutations (tuples, left composition) ----------------
def compose(s, t):
    return tuple(s[t[x]] for x in range(n))


def inverse(s):
    out = [0] * n
    for x in range(n):
        out[s[x]] = x
    return tuple(out)


def power(s, k):
    out = tuple(range(n))
    for _ in range(k):
        out = compose(out, s)
    return out


def transpositions(s):
    """s = t_1 o t_2 o ... o t_k."""
    p = list(s)
    out = []
    for i in range(n):
        if p[i] != i:
            j = p[i]
            out.append((i, j))
            p = [j if v == i else (i if v == j else v) for v in p]
    assert p == list(range(n))
    return out


def sign(s):
    return -1 if len(transpositions(s)) % 2 else 1


def cycles(s):
    seen, out = set(), []
    for x in range(n):
        if x not in seen:
            c, y = [], x
            while y not in seen:
                seen.add(y)
                c.append(y)
                y = s[y]
            out.append(c)
    return out


def conjugator(r, s):
    """g with g o r o g^-1 = s."""
    cr = sorted(cycles(r), key=len, reverse=True)
    cs = sorted(cycles(s), key=len, reverse=True)
    g = [None] * n
    for a, b in zip(cr, cs):
        assert len(a) == len(b)
        for x, y in zip(a, b):
            g[x] = y
    g = tuple(g)
    assert compose(compose(g, r), inverse(g)) == s
    return g


def order(s):
    return math.lcm(*[len(c) for c in cycles(s)])


# ---------------- lifts as operator words ----------------
class Lift:
    """A lift, stored as a sign and a word of factors (applied right to left)."""

    def __init__(self, word, sgn=1):
        self.word, self.sgn = list(word), sgn

    @staticmethod
    def of(s):
        ts = transpositions(s)
        if ODD:
            assert len(ts) % 2 == 0
            return Lift([(ts[2 * i], ts[2 * i + 1]) for i in range(len(ts) // 2)])
        return Lift(ts)

    def inv(self):
        if ODD:
            return Lift([(b, a) for (a, b) in reversed(self.word)], self.sgn)
        return Lift(list(reversed(self.word)), self.sgn)

    def __mul__(self, other):
        return Lift(self.word + other.word, self.sgn * other.sgn)

    def neg(self):
        return Lift(self.word, -self.sgn)

    def apply(self, v):
        for key in reversed(self.word):
            v = factor(key) @ v
        return self.sgn * v

    def pow(self, k):
        return Lift(self.word * k, self.sgn ** k)


RNG = np.random.default_rng(1)
V0 = RNG.standard_normal(DIM) + 1j * RNG.standard_normal(DIM)


def scalar_of(L):
    """L acts as +-1: return the sign."""
    w = L.apply(V0)
    if np.linalg.norm(w - V0) < 1e-6 * np.linalg.norm(V0):
        return 1
    if np.linalg.norm(w + V0) < 1e-6 * np.linalg.norm(V0):
        return -1
    raise ValueError("not +-1")


def same(L1, L2):
    """+1 if L1 = L2, -1 if L1 = -L2 (they lift the same permutation)."""
    return scalar_of(L1 * L2.inv())


def odd_order_lift(s):
    L = Lift.of(s)
    m = order(s)
    assert m % 2 == 1
    return L if scalar_of(L.pow(m)) == 1 else L.neg()


def even_conjugator(r, s, centr_odd):
    """even g with g r g^-1 = s; centr_odd: an odd element centralising r (or None)."""
    g = conjugator(r, s)
    if sign(g) == -1:
        assert centr_odd is not None
        g = compose(g, centr_odd)
    assert sign(g) == 1 and compose(compose(g, r), inverse(g)) == s
    return g


# ---------------- the trees ----------------
def build(order_):
    """s0, s1, sinf for the cyclic petal order (tuple of valencies)."""
    e = 0
    centre, petals = {}, {}
    for v in sorted(VAL):
        petals[v] = list(range(e, e + v))
        centre[v] = e
        e += v
    s1 = list(range(n))
    for v, cyc in petals.items():
        for k in range(len(cyc)):
            s1[cyc[k]] = cyc[(k + 1) % len(cyc)]
    s0 = list(range(n))
    for k in range(K):
        s0[centre[order_[k]]] = centre[order_[(k + 1) % K]]
    s0, s1 = tuple(s0), tuple(s1)
    return s0, s1, inverse(compose(s0, s1)), petals


def perm_sign(seq):
    idx = [sorted(VAL).index(v) for v in seq]
    inv = sum(1 for i in range(K) for j in range(i + 1, K) if idx[i] > idx[j])
    return -1 if inv % 2 else 1


def kron_char(D, u):
    """quadratic character of Q(sqrt D) at the odd unit u (Kronecker symbol (4D/u))."""
    def jacobi(a, m):
        a %= m
        res = 1
        while a:
            while a % 2 == 0:
                a //= 2
                if m % 8 in (3, 5):
                    res = -res
            a, m = m, a
            if a % 4 == 3 and m % 4 == 3:
                res = -res
            a %= m
        return res if m == 1 else 0
    return jacobi(4 * D, u)   # u odd: (4D/u) Jacobi = Kronecker


def main():
    orders = [(VAL[0],) + p for p in itertools.permutations(VAL[1:])]
    trees = [build(o) for o in orders]
    s1 = trees[0][1]
    petals = trees[0][3]
    even_petal_cycle = None
    for v, cyc in petals.items():
        if v % 2 == 0:
            c = list(range(n))
            for k in range(len(cyc)):
                c[cyc[k]] = cyc[(k + 1) % len(cyc)]
            even_petal_cycle = tuple(c)
            break
    k_even = sum(1 for v in VAL if v % 2 == 0)
    print("valencies", VAL, "n", n, "ambient", "A_n" if ODD else "S_n", "even petals", k_even,
          "gcd", math.gcd(*VAL), "dim", DIM, flush=True)

    tau = tuple([1, 0] + list(range(2, n)))       # an odd element (transposition (0 1))
    r0 = trees[0][0]
    rinf = trees[0][2]
    if ODD:
        # references: C_inf splits in A_n into the classes of rinf and tau rinf tau
        rinf_m = compose(compose(tau, rinf), tau)
        L0 = odd_order_lift(r0)
        Linf = {1: odd_order_lift(rinf), -1: odd_order_lift(rinf_m)}
        split1 = (k_even == 0)
        if split1:
            r1p, r1m = s1, compose(compose(tau, s1), tau)
            L1 = {1: odd_order_lift(r1p), -1: odd_order_lift(r1m)}
        else:
            L1 = {0: Lift.of(s1)}

        def label_inf(s):
            return sign(conjugator(rinf, s))       # +1: class of rinf, -1: class of rinf_m

        def label1(s):
            return sign(conjugator(s1, s)) if split1 else 0

        def lift0(s):
            return odd_order_lift(s)

        def liftinf(s):
            return odd_order_lift(s)

        def lift1(s):
            if split1:
                return odd_order_lift(s)
            g = even_conjugator(s1, s, even_petal_cycle)
            Lg = Lift.of(g)
            return Lg * L1[0] * Lg.inv()

        def T(s0, s1_, sinf):
            z = scalar_of(lift0(s0) * lift1(s1_) * liftinf(sinf))
            return (label1(s1_), label_inf(sinf), z)

        def J(tr):
            s0, s1_, sinf = tr[:3]
            a = tau                                   # N = S_n; A_n acts trivially on T
            conj = lambda s: compose(compose(a, s), a)
            return frozenset([T(s0, s1_, sinf), T(conj(s0), conj(s1_), conj(sinf))])
    else:
        L0 = odd_order_lift(r0)
        Lref1 = Lift.of(s1)
        Lrefinf = Lift.of(rinf)

        def transported(Lref, r, s):
            g = conjugator(r, s)
            Lg = Lift.of(g)
            return Lg * Lref * Lg.inv()

        def T(s0, s1_, sinf):
            z = scalar_of(odd_order_lift(s0) * transported(Lref1, s1, s1_) * transported(Lrefinf, rinf, sinf))
            return (0, 0, z)

        def J(tr):
            return frozenset([T(*tr[:3])])

    Js = [J(t) for t in trees]
    sg = [perm_sign(o) for o in orders]
    vals = sorted(set(Js), key=str)
    print("J values:", [sorted(v) for v in vals], flush=True)
    by_sign = {s: {Js[i] for i in range(len(trees)) if sg[i] == s} for s in (1, -1)}
    ok = len(vals) == 2 and all(len(by_sign[s]) == 1 for s in (1, -1)) and by_sign[1] != by_sign[-1]
    counts = {str(sorted(v)): Js.count(v) for v in vals}
    print("counts", counts, "| J determined by and determines sgn(pi):", ok, flush=True)
    Jplus, Jminus = next(iter(by_sign[1])), next(iter(by_sign[-1]))

    # Galois action A_u on the two values
    D = (-1) ** ((K - 1) // 2) * math.prod(VAL) * n
    exps = [order(t[x]) for t in trees[:1] for x in range(3)]
    expo = 2 * math.lcm(*exps)
    units = [u for u in range(3, min(expo, 400)) if math.gcd(u, expo) == 1][:12]
    galois_ok = True
    for u in units:
        # discrepancies m(C,u) for the reference lifted classes
        if ODD:
            def m_and_class(Lref, r, labelfun, liftfun):
                ru = power(r, u)
                return same(Lref.pow(u), liftfun(ru)), labelfun(ru)
            m0, _ = m_and_class(L0, r0, lambda s: 0, lift0)
            minf = {e: m_and_class(Linf[e], rinf if e == 1 else rinf_m, label_inf, liftinf) for e in (1, -1)}
            if split1:
                m1 = {e: m_and_class(L1[e], r1p if e == 1 else r1m, label1, lift1) for e in (1, -1)}
            else:
                m1 = {0: m_and_class(L1[0], s1, label1, lift1)}

            def Au(tup):
                e1, einf, z = tup
                mm1, c1 = m1[e1]
                mmi, ci = minf[einf]
                return (c1, ci, z * m0 * mm1 * mmi)
        else:
            m0 = same(L0.pow(u), odd_order_lift(power(r0, u)))
            m1 = same(Lref1.pow(u), transported(Lref1, s1, power(s1, u)))
            mi = same(Lrefinf.pow(u), transported(Lrefinf, rinf, power(rinf, u)))

            def Au(tup):
                return (0, 0, tup[2] * m0 * m1 * mi)
        chi = kron_char(D, u)
        img = frozenset(Au(t) for t in Jplus)
        expect = Jplus if chi == 1 else Jminus
        good = img == expect
        galois_ok &= good
        print("  u=%d chi=%+d A_u(J+) %s" % (u, chi, "OK" if good else "MISMATCH"), flush=True)
    print("RESULT", VAL, "partition_ok", ok, "galois_ok", galois_ok, flush=True)


if __name__ == "__main__":
    main()
