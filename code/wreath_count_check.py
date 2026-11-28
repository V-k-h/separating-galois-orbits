# Brute-force check of the lift count in Proposition prop:wreathkernel (paper/main.tex).
# Run: sage -python wreath_count_check.py  (output in data/wreath_count_check.log)
from sage.all import *
# Count: |T|^{-k} prod_x |Chat_x|/|C_x| * sum_{chi in Irr T} prod_c chi(D_c) / chi(1)^k, c over the cycles
# of sigma_0, sigma_1, sigma_inf on Omega, D_c the T-class of the product of coordinates along c.
# Convention: (f,s)(g,t) = (w -> f(w) g(w^s), s t), right actions.
from collections import Counter
from itertools import product

def check(T, G, s0, s1, label):
    k = G.degree()
    Om = list(range(1, k + 1))
    Tel = list(T)
    one = T.identity()
    tcls = T.conjugacy_classes()
    tidx = {}
    for i, c in enumerate(tcls):
        for t in c.list():
            tidx[t] = i
    X = T.character_table()
    nchi = X.nrows()
    def mul(a, b):
        f, s = a; g, t = b
        return (tuple(f[w - 1] * g[s(w) - 1] for w in Om), s * t)
    def inv(a):
        f, s = a
        si = s.inverse()
        # (f,s)^{-1} = (w -> f(w^{s^-1})^{-1}, s^{-1})
        return (tuple(f[si(w) - 1].inverse() for w in Om), si)
    E = [(tuple(f), g) for f in product(Tel, repeat=k) for g in G]
    # E-conjugacy classes by orbits under conjugation by generators
    gens = [(tuple(t if w == 1 else one for w in Om), G.identity()) for t in T.gens()]
    gens += [(tuple(one for w in Om), g) for g in G.gens()]
    cls = {}
    ncl = 0
    for e in E:
        if e in cls:
            continue
        orb = [e]; cls[e] = ncl
        for a in orb:
            for h in gens:
                b = mul(mul(inv(h), a), h)
                if b not in cls:
                    cls[b] = ncl; orb.append(b)
        ncl += 1
    csize = Counter(cls.values())
    sinf = (s0 * s1).inverse()
    sig = [s0, s1, sinf]
    Gcl = [G.conjugacy_class(s).cardinality() for s in sig]
    def Dc(a):
        f, s = a
        out = []
        for cyc in s.cycle_tuples(singletons=True):
            w = cyc[0]; p = one
            for _ in range(len(cyc)):
                p = p * f[w - 1]; w = s(w)
            out.append(tidx[p])
        return out
    # brute-force tally
    base = list(product(Tel, repeat=k))
    tally = Counter()
    for f0 in base:
        a0 = (f0, s0)
        for f1 in base:
            a1 = (f1, s1)
            ainf = inv(mul(a0, a1))
            tally[(cls[a0], cls[a1], cls[ainf])] += 1
    # formula over all class triples meeting the three fibres
    fib = []
    for s in sig:
        reps = {}
        for f in base:
            c = cls[(f, s)]
            reps.setdefault(c, (f, s))
        fib.append(reps)
    bad = 0; nz = 0
    for c0, c1, ci in product(fib[0], fib[1], fib[2]):
        reps = [fib[0][c0], fib[1][c1], fib[2][ci]]
        Ds = sum((Dc(r) for r in reps), [])
        S = sum(prod(X[j, d] for d in Ds) / X[j, 0] ** k for j in range(nchi))
        val = QQ(1) / T.order() ** k * prod(QQ(csize[c]) / Gcl[i] for i, c in enumerate((c0, c1, ci))) * S
        got = tally.get((c0, c1, ci), 0)
        if val != got:
            bad += 1
        nz += (got != 0)
    print(label, "k=%d |E|=%d classes=%d triples=%d nonzero=%d mismatches=%d total=%d"
          % (k, len(E), ncl, len(fib[0]) * len(fib[1]) * len(fib[2]), nz, bad, sum(tally.values())))

S3 = SymmetricGroup(3)
check(SymmetricGroup(3), S3, S3("(1,2)"), S3("(1,2,3)"), "T=S3, G=S3 on 3")
check(CyclicPermutationGroup(3), S3, S3("(1,2)"), S3("(2,3)"), "T=C3, G=S3 on 3")
A4 = AlternatingGroup(4)
check(CyclicPermutationGroup(3), A4, A4("(1,2,3)"), A4("(1,2)(3,4)"), "T=C3, G=A4 on 4")
check(SymmetricGroup(3), A4, A4("(1,2,3)"), A4("(2,3,4)"), "T=S3, G=A4 on 4 (3,3,2.2)")
D4 = PermutationGroup(["(1,2,3,4)", "(1,3)"])
check(QuaternionGroup(), D4, D4("(1,2,3,4)"), D4("(1,3)"), "T=Q8, G=D4 on 4")
