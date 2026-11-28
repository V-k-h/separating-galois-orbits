"""Coalescence invariant via 4-point Hurwitz curves (sage -python hurwitz_coalesce.py NAME oo,0,1).

For a passport (C0, C1, Coo) of S_d and classes C3, C4 (C3 = transpositions by default; any class via
the third argument, e.g. `hurwitz_coalesce.py NAME oo 3` for 3-cycles), consider the
Nielsen class of 4-tuples (g0, g1, gl, ginf) in C0 x C1 x C3 x C4, product 1 (convention of
perm.mul), generating S_d, modulo conjugation.  The pure braids
    A_oo = Q3^2,  A_1 = Q2^2,  A_0 = Q2 Q1^2 Q2^-1
are the monodromy of the reduced Hurwitz curve over the lambda-line (points 0, 1, lambda, oo).
Components = orbits.  A cusp over lambda = oo is an orbit of A_oo; its coalesced triple is
(g0, g1, gl*ginf).  For each dessin D of the passport we record the multiset of
(component type, cusp width) over the cusps whose coalesced triple is D.
"""
import sys, os, itertools, json
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm import mul, inv, cycles
from belyidb import load
from census import convert
from invariants import form

def ctype(g):
    return tuple(sorted((len(c) for c in cycles(g)), reverse=True))

def all_perms_of_type(d, t):
    out = []
    for p in itertools.permutations(range(d)):
        if ctype(p) == t:
            out.append(tuple(p))
    return out

def relabel_to(a, rep):
    """phi with phi a phi^-1 = rep, as a list: phi[x] = image."""
    ca = sorted(cycles(a), key=len, reverse=True)
    cr = sorted(cycles(rep), key=len, reverse=True)
    phi = [0] * len(a)
    for x, y in zip(ca, cr):
        assert len(x) == len(y)
        for i in range(len(x)):
            phi[x[i]] = y[i]
    return phi

def conj(g, phi):
    """phi g phi^-1 on lists: new[phi[p]] = phi[g[p]]."""
    n = [0] * len(g)
    for p in range(len(g)):
        n[phi[p]] = phi[g[p]]
    return tuple(n)

class Canon:
    def __init__(self, rep):
        self.rep = tuple(rep)
        d = len(rep)
        # centraliser of rep: relabelings mapping rep to itself
        cr = sorted(cycles(rep), key=len, reverse=True)
        self.cent = []
        lens = [len(c) for c in cr]
        groups = defaultdict(list)
        for i, c in enumerate(cr):
            groups[len(c)].append(i)
        # permutations of equal-length cycles and rotations
        idxs = list(groups.values())
        for perms in itertools.product(*[list(itertools.permutations(g)) for g in idxs]):
            mapping = {}
            for g, pg in zip(idxs, perms):
                for a, b in zip(g, pg):
                    mapping[a] = b
            for rots in itertools.product(*[range(len(c)) for c in cr]):
                phi = [0] * d
                for a, c in enumerate(cr):
                    tgt = cr[mapping[a]]
                    r = rots[a]
                    for i, x in enumerate(c):
                        phi[x] = tgt[(i + r) % len(tgt)]
                if conj(rep, phi) == self.rep:
                    self.cent.append(phi)
    def __call__(self, t):
        phi = relabel_to(t[0], self.rep)
        t = tuple(conj(g, phi) for g in t)
        return min(tuple(conj(g, c) for g in t) for c in self.cent)

def Q(t, i):
    """Hurwitz move at positions i, i+1: (a, b) -> (b, b^-1 a b) [product preserved]."""
    t = list(t)
    a, b = t[i], t[i + 1]
    t[i], t[i + 1] = b, mul(mul(inv(b), a), b)
    return tuple(t)

def Qinv(t, i):
    t = list(t)
    b, c = t[i], t[i + 1]          # (a, b) = (b' a' b'^-1 ... ) inverse: (x, y) -> (x y x^-1, x)
    t[i], t[i + 1] = mul(mul(b, c), inv(b)), b
    return tuple(t)

def generates_Sd(gens, d):
    # transitive
    seen = {0}; todo = [0]
    while todo:
        x = todo.pop()
        for g in gens:
            y = g[x]
            if y not in seen:
                seen.add(y); todo.append(y)
    if len(seen) < d:
        return False
    # primitive: minimal block containing {0, b} is everything
    for b in range(1, d):
        parent = list(range(d))
        def f(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]; x = parent[x]
            return x
        def union(x, y):
            x, y = f(x), f(y)
            if x != y:
                parent[x] = y; return True
            return False
        union(0, b)
        changed = True
        while changed:
            changed = False
            for g in gens:
                for x in range(d):
                    if f(x) == f(0) or True:
                        pass
                # images of pairs in same class must be in same class
                cls = defaultdict(list)
                for x in range(d):
                    cls[f(x)].append(x)
                for members in cls.values():
                    for x in members[1:]:
                        if union(g[members[0]], g[x]):
                            changed = True
        if len({f(x) for x in range(d)}) > 1:
            return False
    # primitive; now certify A_d <= <gens> (Jordan: a primitive group containing a p-cycle,
    # p prime, p <= d - 3, contains A_d); otherwise compute the order of the group
    return contains_Ad(gens, d)


def _isprime(m):
    return m > 1 and all(m % q for q in range(2, int(m ** 0.5) + 1))


def contains_Ad(gens, d):
    for g in gens:
        cyc = cycles(g)
        lens = [len(c) for c in cyc]
        for p in set(lens):
            if _isprime(p) and p <= d - 3:
                # g^(m) with m = lcm of the other cycle lengths not divisible by p kills them,
                # leaving the p-cycles; it is a single p-cycle iff exactly one cycle of length p
                # and every other cycle length is prime to p
                others = [l for l in lens if l != p and l > 1]
                if lens.count(p) == 1 and all(l % p for l in others):
                    return True
    from sage.all import PermutationGroup, factorial
    G = PermutationGroup([[x + 1 for x in g] for g in gens])
    return G.order() >= factorial(d) // 2

def generates_transitive(a, b, d):
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for g in (a, b):
            if g[x] not in seen:
                seen.add(g[x]); todo.append(g[x])
    return len(seen) == d


def run(name, split_point="oo", c3=None):
    db = {r["name"]: r for r in load()}
    orbits = [[convert(t) for t in o] for o in db[name]["orbits"]]
    s0, s1 = orbits[0][0]
    d = len(s0)
    sinf = inv(mul(s0, s1))
    # rotate so that the split point is last
    if split_point == "0":
        s0, s1 = s1, sinf
    elif split_point == "1":
        s0, s1 = sinf, s0
    sinf = inv(mul(s0, s1))
    T0, T1, Tinf = ctype(s0), ctype(s1), ctype(sinf)
    dessin_forms = {}
    for o, orb in enumerate(orbits):
        for k, (a, b) in enumerate(orb):
            c = inv(mul(a, b))
            if split_point == "0":
                a, b = b, c
            elif split_point == "1":
                a, b = c, a
            dessin_forms[form((a, b))] = (o, k)
    c3 = c3 or tuple([2] + [1] * (d - 2))
    C3 = all_perms_of_type(d, c3)
    C1 = all_perms_of_type(d, T1)
    rep = s0
    canon = Canon(rep)
    # pass 1: the C4 types that occur at a cusp whose coalesced class is C_inf (h = gl ginf in C_inf)
    relevant = set()
    for g1 in C1:
        h = inv(mul(rep, g1))
        if ctype(h) != Tinf:
            continue
        for gl in C3:
            relevant.add(ctype(mul(inv(gl), h)))
    # pass 2: the whole Nielsen class (g0 = rep, g1, gl, ginf) of each relevant C4 type, kept only in
    # canonical form (memory O(|Ni|) instead of O(|C1| |C3|))
    tuples = {T: set() for T in relevant}
    raw = defaultdict(int)
    for g1 in C1:
        h = inv(mul(rep, g1))
        for gl in C3:
            ginf = mul(inv(gl), h)
            T = ctype(ginf)
            if T in tuples:
                raw[T] += 1
                tuples[T].add(canon((rep, g1, gl, ginf)))
    print("relevant C4 types:", sorted(relevant), "raw sizes:", {T: raw[T] for T in relevant}, flush=True)
    out = {}
    for T4 in sorted(tuples):
        # only C4 types that coalesce with C3 to the passport class at some cusp
        Ni = [t for t in tuples[T4] if generates_Sd(t, d)]
        if not Ni:
            continue
        hits = [t for t in Ni if ctype(mul(t[2], t[3])) == Tinf]
        if not hits:
            continue
        idx = {t: i for i, t in enumerate(Ni)}
        def act(f):
            return [idx[canon(f(t))] for t in Ni]
        Ainf = act(lambda t: Q(Q(t, 2), 2))
        A1 = act(lambda t: Q(Q(t, 1), 1))
        A0 = act(lambda t: Q(Q(Q(Qinv(t, 1), 0), 0), 1))
        # components
        comp = [-1] * len(Ni); nc = 0
        for i in range(len(Ni)):
            if comp[i] >= 0:
                continue
            todo = [i]; comp[i] = nc
            while todo:
                x = todo.pop()
                for A in (Ainf, A1, A0):
                    y = A[x]
                    if comp[y] < 0:
                        comp[y] = nc; todo.append(y)
            nc += 1
        def cyc_type(A, members):
            seen, out = set(), []
            for x in members:
                if x in seen:
                    continue
                n, y = 0, x
                while y not in seen:
                    seen.add(y); y = A[y]; n += 1
                out.append(n)
            return tuple(sorted(out, reverse=True))
        ctypes = {}
        for c in range(nc):
            mem = [i for i in range(len(Ni)) if comp[i] == c]
            t0, t1, ti = cyc_type(A0, mem), cyc_type(A1, mem), cyc_type(Ainf, mem)
            n = len(mem)
            g = (sum(n - len(t) for t in (t0, t1, ti)) - 2 * n + 2) // 2
            ctypes[c] = (n, g, t0, t1, ti)
        # check the product relation on one component (sanity)
        # cusps over oo: orbits of Ainf
        per_dessin = defaultdict(Counter)
        seen = set()
        for i in range(len(Ni)):
            if i in seen:
                continue
            orb, y = [], i
            while y not in seen:
                seen.add(y); orb.append(y); y = Ainf[y]
            t = Ni[i]
            if ctype(mul(t[2], t[3])) != Tinf:
                continue
            if not generates_transitive(t[0], t[1], d):
                continue
            key = dessin_forms.get(form((t[0], t[1])))
            if key is None:
                continue
            c = ctypes[comp[i]]
            per_dessin[key][(c[0], c[1], len(orb))] += 1
        out[T4] = dict(n_components=nc, components=sorted(ctypes.values()), per_dessin=per_dessin)
        print(f"{name}  split {split_point}  C3={c3}  C4={T4}: |Ni| = {len(Ni)}, {nc} component(s): "
              + "; ".join(f"[deg {v[0]}, genus {v[1]}]" for v in sorted(ctypes.values())), flush=True)
        for key in sorted(per_dessin):
            print("     orbit %d dessin %d:" % key, dict(per_dessin[key]), flush=True)
    return out

if __name__ == "__main__":
    name = sys.argv[1]
    pts = sys.argv[2].split(",") if len(sys.argv) > 2 else ["oo"]
    c3 = None
    if len(sys.argv) > 3:           # cycle type of g_lambda, e.g. 3 or 2,2 (padded with 1s)
        d = int(name.split("T")[0])
        parts = [int(x) for x in sys.argv[3].split(",")]
        c3 = tuple(sorted(parts, reverse=True) + [1] * (d - sum(parts)))
    for sp in pts:
        run(name, sp, c3)
