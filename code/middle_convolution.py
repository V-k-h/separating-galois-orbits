"""Ellenberg's symplectic braid invariant as a Katz middle convolution (sage -python).

Claim tested here.  Let beta = P/Q be a genus-0 Belyi map of degree d, written in a
coordinate where a canonical point P0 is at infinity.  The family of hyperelliptic
curves y^2 = P(x) - t Q(x) = Q(x) (beta(x) - t) has
    H^1(C_t) = MC_{-1}( beta_*(L_chi(Q)) )
where L_chi(Q) is the rank-one local system on X = P^1 with monodromy -1 around the
odd-order zeros of Q (odd faces other than P0) and around P0 when deg Q is odd, and
MC_{-1} is Katz's middle convolution with the quadratic character.  beta_*(L_chi(Q))
is the induced representation of a sign character of pi_1(X^o), i.e. a SIGNED
permutation representation (M_0, M_1) of the dessin: purely combinatorial.  We compute
MC_{-1} with the Dettweiler-Reiter algorithm over Z (on the image lattice), reduce
mod p, and compare the image orders with the numerically computed braid invariants.
"""
import json
import os
import sys

from perm import cycles, inv, mul, s_inf

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- sign cocycle

def sign_cocycle(s0, s1, S_black, S_white, S_faces):
    """Solve over GF(2) for a0, a1 (signs on the edges x -> x s0, x -> x s1) such that the
    product of signs around each cell (cycle of s0, of s1, of s0 s1) is -1 exactly for
    the cells in S.  Cells are given as sets of starting points (any point of the cycle).
    Returns (a0, a1) as lists of 0/1."""
    from sage.all import GF, matrix, vector
    d = len(s0)
    F = GF(2)
    rows, rhs = [], []
    def cyc_index(perm):
        idx = {}
        for k, c in enumerate(cycles(perm)):
            for x in c:
                idx[x] = k
        return idx, cycles(perm)
    i0, c0 = cyc_index(s0)
    i1, c1 = cyc_index(s1)
    s01 = mul(s0, s1)
    ii, cinf = cyc_index(s01)
    for c in c0:
        r = [0] * (2 * d)
        for x in c:
            r[x] = 1
        rows.append(r); rhs.append(1 if i0[c[0]] in {i0[x] for x in S_black} else 0)
    for c in c1:
        r = [0] * (2 * d)
        for x in c:
            r[d + x] = 1
        rows.append(r); rhs.append(1 if i1[c[0]] in {i1[x] for x in S_white} else 0)
    for c in cinf:
        r = [0] * (2 * d)
        for x in c:
            r[x] ^= 1
            r[d + s0[x]] ^= 1
        rows.append(r); rhs.append(1 if ii[c[0]] in {ii[x] for x in S_faces} else 0)
    A = matrix(F, rows)
    b = vector(F, rhs)
    sol = A.solve_right(b)
    return [int(v) for v in sol[:d]], [int(v) for v in sol[d:]]


def signed_matrices(s0, s1, a0, a1):
    """Right-action signed permutation matrices: e_x M_i = (-1)^{a_i[x]} e_{x s_i}."""
    from sage.all import ZZ, matrix
    d = len(s0)
    M0 = matrix(ZZ, d, d)
    M1 = matrix(ZZ, d, d)
    for x in range(d):
        M0[x, s0[x]] = -1 if a0[x] else 1
        M1[x, s1[x]] = -1 if a1[x] else 1
    return M0, M1


# ---------------------------------------------------------------- middle convolution

def middle_convolution(As, lam):
    """Dettweiler-Reiter MC_lam of the tuple As (left action on column vectors), over Q,
    returned as integer matrices on the image lattice of Z^{rd} in the quotient."""
    from sage.all import QQ, ZZ, identity_matrix, matrix, block_matrix, zero_matrix
    r = len(As)
    n = As[0].nrows()
    I = identity_matrix(QQ, n)
    Bs = []
    for k in range(r):
        rows = []
        for i in range(r):
            if i != k:
                rows.append([I if j == i else zero_matrix(QQ, n) for j in range(r)])
            else:
                row = []
                for j in range(r):
                    if j < k:
                        row.append(As[j].change_ring(QQ) - I)
                    elif j == k:
                        row.append(lam * As[j].change_ring(QQ))
                    else:
                        row.append(lam * (As[j].change_ring(QQ) - I))
                rows.append(row)
        Bs.append(block_matrix(QQ, rows, subdivide=False))
    N = r * n
    # K = sum of ker(A_i - 1) placed in block i
    Kvecs = []
    for i in range(r):
        for v in (As[i].change_ring(QQ) - I).right_kernel().basis():
            w = [0] * N
            for t in range(n):
                w[i * n + t] = v[t]
            Kvecs.append(w)
    from sage.all import VectorSpace
    V = VectorSpace(QQ, N)
    Ksp = V.subspace(Kvecs)
    Lsp = V
    for B in Bs:
        Lsp = Lsp.intersection((B - identity_matrix(QQ, N)).right_kernel())
    W = Ksp + Lsp
    # quotient map: complement coordinates via a matrix whose kernel is W
    Q = matrix(QQ, W.basis_matrix()).right_kernel_matrix()  # rows span W^perp
    # pi(v) = Q v  (coordinates of the class of v); image lattice of Z^N
    imgs = Q * identity_matrix(QQ, N)
    # Z-basis of the lattice spanned by the columns of Q
    den = Q.denominator()
    Lat = (den * Q).change_ring(ZZ).transpose().echelon_form()
    Lat = Lat[:Q.nrows()].transpose().change_ring(QQ) / den  # columns = Z-basis of image lattice
    res = []
    for B in Bs:
        # induced map on the quotient: Q B = M Q  ->  M = Q B Q^+ on the image
        Mq = (Q * B) * Q.transpose() * (Q * Q.transpose()).inverse()
        Mlat = Lat.inverse() * Mq * Lat
        assert Mlat.denominator() == 1, "lattice not invariant"
        res.append(Mlat.change_ring(ZZ))
    return res


def mc_image_order(s0, s1, P0, p):
    """P0 = (fibre, cycle) with fibre in {'0','1','oo'} and cycle a tuple of points."""
    from sage.all import GF, libgap, matrix
    d = len(s0)
    sinf = s_inf(s0, s1)
    faces = cycles(sinf)
    fib, cyc = P0
    e = len(cyc)
    degQ = d - e if fib == "oo" else d
    S_faces = [c[0] for c in faces if len(c) % 2 == 1 and not (fib == "oo" and set(c) == set(cyc))]
    S_black, S_white = [], []
    if degQ % 2 == 1:
        if fib == "0":
            S_black = [cyc[0]]
        elif fib == "1":
            S_white = [cyc[0]]
        else:
            S_faces.append(cyc[0])
    # faces are cycles of s_inf, but the solver uses cycles of s0 s1 = s_inf^{-1}: same cells
    a0, a1 = sign_cocycle(s0, s1, S_black, S_white, S_faces)
    M0, M1 = signed_matrices(s0, s1, a0, a1)
    # left action on column vectors via contragredient: A = (M^-1)^T
    A0, A1 = M0.inverse().transpose(), M1.inverse().transpose()
    mats = middle_convolution([A0, A1], -1)
    one = libgap.GF(p).One()
    gens = [libgap([[int(x) % p for x in row] for row in m.rows()]) * one for m in mats]
    return mats[0].nrows(), int(libgap.Group(gens).Size())


def middle_convolution_field(As, lam, F):
    """Dettweiler-Reiter MC_lam over the field F (no lattice choice): matrices of the
    induced action on F^{rn}/(K+L) in a basis of a complement."""
    from sage.all import identity_matrix, block_matrix, zero_matrix, matrix, VectorSpace
    r = len(As)
    As = [A.change_ring(F) for A in As]
    n = As[0].nrows()
    I = identity_matrix(F, n)
    Bs = []
    for k in range(r):
        rows = []
        for i in range(r):
            if i != k:
                rows.append([I if j == i else zero_matrix(F, n) for j in range(r)])
            else:
                rows.append([(As[j] - I) if j < k else (F(lam) * As[j] if j == k else F(lam) * (As[j] - I))
                             for j in range(r)])
        Bs.append(block_matrix(F, rows, subdivide=False))
    N = r * n
    V = VectorSpace(F, N)
    Kvecs = []
    for i in range(r):
        for v in (As[i] - I).right_kernel().basis():
            w = [F(0)] * N
            for t in range(n):
                w[i * n + t] = v[t]
            Kvecs.append(w)
    W = V.subspace(Kvecs)
    Lsp = V
    for B in Bs:
        Lsp = Lsp.intersection((B - identity_matrix(F, N)).right_kernel())
    W = W + Lsp
    # basis of V adapted to W: extend a basis of W by standard vectors
    Wb = list(W.basis())
    comp = []
    cur = V.subspace(Wb)
    for i in range(N):
        e = V.gen(i)
        if e not in cur:
            comp.append(e)
            cur = V.subspace(Wb + comp)
    P = matrix(F, Wb + comp).transpose()      # columns: basis of W then complement
    Pinv = P.inverse()
    k = len(Wb)
    res = []
    for B in Bs:
        M = Pinv * B * P
        res.append(M[k:, k:])                  # induced action on V/W
    return res


def mc_image_field(s0, s1, P0, p):
    """(dimension, image order) of MC_{-1} computed over GF(p)."""
    from sage.all import GF, libgap
    d = len(s0)
    sinf = s_inf(s0, s1)
    faces = cycles(sinf)
    fib, cyc = P0
    e = len(cyc)
    degQ = d - e if fib == "oo" else d
    S_faces = [c[0] for c in faces if len(c) % 2 == 1 and not (fib == "oo" and set(c) == set(cyc))]
    S_black, S_white = [], []
    if degQ % 2 == 1:
        if fib == "0":
            S_black = [cyc[0]]
        elif fib == "1":
            S_white = [cyc[0]]
        else:
            S_faces.append(cyc[0])
    a0, a1 = sign_cocycle(s0, s1, S_black, S_white, S_faces)
    M0, M1 = signed_matrices(s0, s1, a0, a1)
    A0, A1 = M0.inverse().transpose(), M1.inverse().transpose()
    F = GF(p)
    mats = middle_convolution_field([A0, A1], -1, F)
    gens = [libgap(m) for m in mats]
    return mats[0].nrows(), int(libgap.Group(gens).Size()), mats


def canonical_cells(s0, s1):
    """Canonical points as (label, (fibre, cycle)) matching braid_invariant's labels."""
    out = []
    for fib, perm in (("0", s0), ("1", s1), ("oo", s_inf(s0, s1))):
        cs = cycles(perm)
        lens = [len(c) for c in cs]
        for c in cs:
            if lens.count(len(c)) == 1:
                out.append((f"{fib}:e{len(c)}", (fib, c)))
    return out


if __name__ == "__main__":
    from belyidb import load
    from census import convert
    db = {r["name"]: r for r in load()}
    name = sys.argv[1] if len(sys.argv) > 1 else "8T50-[12,12,3]-431-431-3311-g0"
    primes = [int(p) for p in sys.argv[2].split(",")] if len(sys.argv) > 2 else [3, 5]
    out = []
    for oi, orb in enumerate(db[name]["orbits"]):
        for di, t in enumerate(orb):
            D = convert(t)
            for lab, P0 in canonical_cells(*D):
                res = {}
                for p in primes:
                    dim, order = mc_image_order(D[0], D[1], P0, p)
                    res[p] = order
                print(f"{name} orbit {oi} dessin {di} point {lab}: dim {dim} orders {res}", flush=True)
                out.append(dict(orbit=oi, dessin=di, point=lab, dim=dim, orders=res))
    json.dump(out, open(os.path.join(HERE, "..", "data", f"mc_{name}.json"), "w"), indent=1)
