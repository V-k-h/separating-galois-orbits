"""Zapponi's trees IV_{2,3,4,5,6} versus the lifting invariant in 2.S_20 (sage -python zapponi_lifting.py).

A tree of type IV_{a,b,c,d,e} has a white centre of valency 5 joined to black petals of valencies
a..e, each petal carrying (valency - 1) white leaves; n = a+b+c+d+e edges. The 24 trees are the cyclic
orders of the petals around the centre. Passport: white 5.1^(n-5), black (a,b,c,d,e), faces n.

For each tree we compute the lifting invariant z = t_0 t_1 t_inf in the double covers 2.S_n^+ and
2.S_n^- (transpositions lift to elements of order 2, resp. 4), realised in the Pin group through the
2^(n/2)-dimensional representation of the Clifford algebra (Jordan-Wigner), lifting the transposition
(i j) to (g_i - g_j)/sqrt(2). Lifts t_x of the local monodromies are transported by conjugation from
fixed lifts of fixed class representatives, as in Theorem thm:extensions of the paper; all three classes
split in 2.S_n, so z = +-1 is well defined.
"""
import itertools
import sys
import numpy as np
import scipy.sparse as sp

VAL = (2, 3, 4, 5, 6)
n = sum(VAL)
nq = n // 2
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
I2 = np.eye(2, dtype=complex)


def kron_all(ms):
    out = sp.csr_matrix(np.array([[1]], dtype=complex))
    for m in ms:
        out = sp.kron(out, sp.csr_matrix(m), format="csr")
    return out


GAMMA = []
for k in range(nq):
    for P in (X, Y):
        GAMMA.append(kron_all([Z] * k + [P] + [I2] * (nq - k - 1)))
DIM = 2 ** nq


def lift_transposition(i, j, eps):
    x = (GAMMA[i] - GAMMA[j]) / np.sqrt(2)
    return x if eps == 1 else 1j * x


def compose(s, t):
    """(s o t)(x) = s(t(x)): apply t first."""
    return tuple(s[t[x]] for x in range(n))


def inverse(s):
    out = [0] * n
    for x in range(n):
        out[s[x]] = x
    return tuple(out)


def transpositions(s):
    """s = (i1 j1) o (i2 j2) o ... (left composition)."""
    p = list(s)
    out = []
    for i in range(n):
        if p[i] != i:
            j = p[i]
            out.append((i, j))
            # p <- (i j) o p
            p = [j if v == i else (i if v == j else v) for v in p]
    assert p == list(range(n))
    return out


def lift(s, eps):
    M = np.eye(DIM, dtype=complex)
    for i, j in transpositions(s):
        M = np.asarray(M @ lift_transposition(i, j, eps))   # dense x sparse: O(DIM^2)
    return M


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


def ctype(s):
    return tuple(sorted((len(c) for c in cycles(s)), reverse=True))


def conjugator(r, s):
    """g with g o r o g^-1 = s (same cycle type): map the cycles of r onto those of s."""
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


def tree(order):
    """Permutation triple (s0 = white, s1 = black, sinf) for the cyclic petal order."""
    edges = {}
    e = 0
    centre = []
    petals = []
    for v in order:
        c = e; e += 1
        pend = list(range(e, e + v - 1)); e += v - 1
        centre.append(c)
        petals.append([c] + pend)
    s0 = list(range(n))
    for k in range(5):
        s0[centre[k]] = centre[(k + 1) % 5]
    s1 = list(range(n))
    for cyc in petals:
        for k in range(len(cyc)):
            s1[cyc[k]] = cyc[(k + 1) % len(cyc)]
    s0, s1 = tuple(s0), tuple(s1)
    sinf = inverse(compose(s0, s1))
    return s0, s1, sinf


def main():
    orders = [(VAL[0],) + p for p in itertools.permutations(VAL[1:])]
    triples = [tree(o) for o in orders]
    types = [ctype(s) for s in triples[0]]
    for t in triples:
        assert [ctype(s) for s in t] == types, "passport mismatch"
    print("passport", types, "trees", len(triples), flush=True)
    refs = triples[0]
    for eps in (1, -1):
        Tref = [lift(r, eps) for r in refs]
        zs = []
        for o, t in zip(orders, triples):
            ts = []
            for x in range(3):
                g = conjugator(refs[x], t[x])
                Lg = lift(g, eps)
                ts.append(Lg @ Tref[x] @ Lg.conj().T)              # lifts are unitary
            P = ts[0] @ ts[1] @ ts[2]
            zp, zm = np.linalg.norm(P - np.eye(DIM)), np.linalg.norm(P + np.eye(DIM))
            assert min(zp, zm) < 1e-6, (zp, zm)
            zs.append(1 if zp < zm else -1)
            print("  eps=%+d order %s z=%+d" % (eps, o, zs[-1]), flush=True)
        print("2.S_%d^%s: z=+1 on %d trees, z=-1 on %d trees" % (n, "+" if eps == 1 else "-", zs.count(1), zs.count(-1)), flush=True)


if __name__ == "__main__":
    main()


def powering_discrepancies(eps):
    """For each unit u mod 60 (exponent of the three classes), the product over x of m(C_x, u),
    where T_x^u = m(C_x, u) * (lift of r_x^u transported from T_x); z is Galois invariant iff this
    product is 1 for every u (S_n classes are rational, so C^u = C)."""
    refs = tree((VAL[0],) + VAL[1:])
    T = [lift(r, eps) for r in refs]
    out = {}
    for u in [u for u in range(1, 60) if np.gcd(u, 60) == 1]:
        prod = 1
        for x in range(3):
            r = refs[x]
            ru = r
            for _ in range(u - 1):
                ru = compose(ru, r)
            g = conjugator(r, ru)
            Lg = lift(g, eps)
            A = np.linalg.matrix_power(T[x], u)
            B = Lg @ T[x] @ Lg.conj().T
            m = 1 if np.linalg.norm(A - B) < 1e-6 else (-1 if np.linalg.norm(A + B) < 1e-6 else None)
            assert m is not None
            prod *= m
        out[u] = prod
    return out


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "powering":
    for eps in (1, -1):
        print("eps", eps, powering_discrepancies(eps), flush=True)
