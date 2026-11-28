"""Check of the lifting-rigidity conditions for small primitive groups (sage -python ...).

For a permutation group G of degree d and a prime p, with V = F_p^d, Delta = <(1,...,1)>, W_0 = sum-zero vectors:
  (L)  the G-submodules of V are only 0, Delta, W_0, V   (MeatAxe, MTX.BasesSubmodules);
  (C0) (V/Delta)^G = 0;
  (C1) H^1(G, V/Delta) = 0;
and H^1(G, W_0/(W_0 cap Delta)).  H^1(G, M) is computed by Fox calculus on a finite presentation:
cocycles are the solutions of f(r) = 0 for the relators r, coboundaries are g -> g m - m.
"""
from sage.all import libgap, GF, matrix, vector, identity_matrix, zero_matrix, block_matrix

GROUPS = [
    ("AGL(1,5)", "Group((1,2,3,4,5),(2,3,5,4))", [2, 5]),
    ("AGL(1,7)", "Group((1,2,3,4,5,6,7),(2,4,3,7,5,6))", [2, 3, 7]),
    ("PSL(3,2) on 7", "PSL(3,2)", [2, 3, 7]),
    ("PSL(2,4)=A5 on 5", "AlternatingGroup(5)", [2, 3, 5]),
    ("PSL(2,5) on 6", "PSL(2,5)", [2, 3, 5]),
    ("PSL(2,7) on 8", "PSL(2,7)", [2, 3, 7]),
    ("PSL(2,8) on 9", "PSL(2,8)", [2, 3, 7]),
    ("PSL(2,9) on 10", "PSL(2,9)", [2, 3, 5]),
    ("PSL(2,11) on 12", "PSL(2,11)", [2, 3, 5, 11]),
    ("PSL(2,13) on 14", "PSL(2,13)", [2, 3, 7, 13]),
    ("M11 on 11", "MathieuGroup(11)", [2, 3, 5, 11]),
    ("M11 on 12", "First(List(ConjugacyClassesMaximalSubgroups(MathieuGroup(12)), Representative), H -> Size(H) = 7920 and IsTransitive(H, [1..12]))", [2, 3, 5, 11]),
    ("M12 on 12", "MathieuGroup(12)", [2, 3, 5, 11]),
    ("AGL(3,2) on 8", "First(AllPrimitiveGroups(NrMovedPoints, 8), G -> Size(G) = 1344)", [2, 3, 7]),
    ("S4 on 4", "SymmetricGroup(4)", [2, 3]),
    ("A5", "AlternatingGroup(5)", [2, 3, 5]),
    ("A6", "AlternatingGroup(6)", [2, 3, 5]),
    ("A7", "AlternatingGroup(7)", [2, 3, 5, 7]),
    ("A8", "AlternatingGroup(8)", [2, 3, 5, 7]),
    ("A9", "AlternatingGroup(9)", [2, 3, 5, 7]),
    ("S9", "SymmetricGroup(9)", [2, 3, 5, 7]),
]


def rank_mod(rows, F):
    if not rows:
        return 0
    return matrix(F, rows).rank()


def h1(gens_mats, rels, F, k):
    """dim H^1 for the left module with generator matrices gens_mats (k x k over F), relators as lists of (i, e)."""
    ng = len(gens_mats)
    inv = [m.inverse() for m in gens_mats]
    # unknown vector: f(g_1), ..., f(g_ng) stacked (ng*k)
    eqs = []
    for rel in rels:
        # f(w) = sum over letters: (prefix action) * f(letter); f(g^-1) = -g^-1 f(g)
        coeff = [zero_matrix(F, k, k) for _ in range(ng)]
        pre = identity_matrix(F, k)
        for (i, e) in rel:
            if e > 0:
                for _ in range(e):
                    coeff[i] += pre
                    pre = pre * gens_mats[i]
            else:
                for _ in range(-e):
                    pre = pre * inv[i]
                    coeff[i] -= pre
        assert pre == identity_matrix(F, k), "relator does not act trivially"
        big = block_matrix(F, [coeff], subdivide=False)
        eqs += list(big.rows())
    A = matrix(F, eqs) if eqs else zero_matrix(F, 0, ng * k)
    dimZ = ng * k - A.rank()
    # coboundaries: f(g) = g m - m
    B = block_matrix(F, [[g - identity_matrix(F, k)] for g in gens_mats], subdivide=False)
    dimB = B.rank()
    return dimZ - dimB


def module_mats(perms, d, F, which):
    """matrices of generators on V, V/Delta, W_0, W_0/(W_0 cap Delta) as left modules."""
    mats = []
    for pi in perms:
        # left action L_g e_i = e_{i^(g^-1)}
        M = zero_matrix(F, d, d)
        ginv = pi ** -1
        for i in range(1, d + 1):
            M[int(libgap.OnPoints(i, ginv)) - 1, i - 1] = 1
        mats.append(M)
    one = vector(F, [1] * d)
    if which == "V":
        return mats, d
    if which == "V/Delta":
        # basis of quotient: e_1..e_{d-1} modulo Delta (e_d = one - sum others)
        out = []
        for M in mats:
            Q = zero_matrix(F, d - 1, d - 1)
            for j in range(d - 1):
                v = M.column(j)
                # reduce v modulo Delta: subtract v_d * one
                w = v - v[d - 1] * one
                for i in range(d - 1):
                    Q[i, j] = w[i]
            out.append(Q)
        return out, d - 1
    # W_0 basis: e_i - e_d, i < d
    basis = [vector(F, [1 if t == i else (-1 if t == d - 1 else 0) for t in range(d)]) for i in range(d - 1)]
    Bm = matrix(F, basis).transpose()          # d x (d-1)
    out = []
    for M in mats:
        X = Bm.solve_right(M * Bm)
        out.append(X)
    if which == "W0":
        return out, d - 1
    # W_0 / (W_0 cap Delta)
    p = F.characteristic()
    if d % p != 0:
        return out, d - 1
    onew = Bm.solve_right(one)                 # Delta inside W_0
    # choose basis of W_0 with onew last
    C = matrix(F, [list(onew)] + [list(r) for r in identity_matrix(F, d - 1).rows()])
    piv = C.transpose().pivots()
    cols = [C.row(i) for i in piv]
    T = matrix(F, cols).transpose()            # columns: onew, then completion
    res = []
    for X in out:
        Y = T.inverse() * X * T
        res.append(Y.submatrix(1, 1))
    return res, d - 2


def run():
    for name, expr, primes in GROUPS:
        G = libgap.eval(expr)
        d = int(libgap.LargestMovedPoint(G))
        gens = list(libgap.GeneratorsOfGroup(G))
        iso = libgap.IsomorphismFpGroupByGenerators(G, gens)
        H = libgap.Range(iso)
        rels = []
        for r in libgap.RelatorsOfFpGroup(H):
            er = libgap.LetterRepAssocWord(r)
            rels.append([(abs(int(x)) - 1, 1 if int(x) > 0 else -1) for x in er])
        stab_tr = libgap.IsTransitive(G, libgap.eval("[1..%d]" % d))
        for p in primes:
            if libgap.Order(G) % p != 0:
                continue
            F = GF(p)
            Vm, _ = module_mats(gens, d, F, "V")
            Mx = libgap.GModuleByMats([libgap(m) for m in Vm], libgap.GF(p))
            subs = libgap.eval("MTX.BasesSubmodules")(Mx)
            dims = sorted(int(libgap.Length(b)) for b in subs)
            L_ok = len(dims) == (4 if d % p == 0 else 4) and set(dims) <= {0, 1, d - 1, d}
            res = {}
            for which in ("V/Delta", "W0/(W0cap Delta)"):
                mats, k = module_mats(gens, d, F, "V/Delta" if which == "V/Delta" else "W0q")
                res[which] = h1(mats, rels, F, k)
            print("%-18s d=%-3d p=%-2d submodule dims %-28s (L) %-5s H1(V/Delta)=%d H1(W0/(W0capDelta))=%d"
                  % (name, d, p, dims, L_ok, res["V/Delta"], res["W0/(W0cap Delta)"]), flush=True)


if __name__ == "__main__":
    run()
