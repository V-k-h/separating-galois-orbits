"""Galois invariants of dessins (run with `sage -python`).

Every function takes a dessin as a pair (s0, s1) of 0-based permutation tuples in
the convention of perm.py (right actions, s0 s1 s_inf = 1, s_i = monodromy of the
counterclockwise loop g_i at t = 1/2) and returns a hashable value.  Each invariant
comes with a proof of Galois invariance in the paper (Section "Invariant toolkit"):

  aut          |Aut(D)|                                            classical
  real         D isomorphic to its complex conjugate (orbit-level only, NOT an invariant)
  mobius_stab  {h in Aut(P^1,{0,1,oo}) : h o beta = beta o a}       classical
  refined      rational refined passport up to N_{S_d}(G)            classical (branch cycle lemma)
  wood[phi,h]  monodromy group of phi o h o beta (order, subdegrees) Wood 2006 / Ellenberg 2000
  blocks       multiset over block systems of (block size, Galois orbit of quotient)
"""
from collections import Counter
from math import gcd, lcm

from belyi_extending import MOBIUS, recursion
from monodromy import compose
from perm import (canonical, cycle_type, cycles, inv, is_transitive, mul, order, power,
                  s_inf, sign)

_REC = {}


def rec(name):
    if name not in _REC:
        _REC[name] = recursion(name)
    return _REC[name]


def apply_map(name, D):
    return compose(rec(name), D[0], D[1])


def form(D):
    return canonical(D)[0]


def aut(D):
    return canonical(D)[1]


def mirror(D):
    return (inv(D[0]), inv(D[1]))


def is_real(D):
    return form(mirror(D)) == form(D)


def mobius_stab(D):
    f = form(D)
    return tuple(h for h in MOBIUS if form(apply_map(h, D)) == f)


# ------------------------------------------------------------- refined passports

def _split_type(lam):
    return all(p % 2 == 1 for p in lam) and len(set(lam)) == len(lam)


def _standard(lam):
    d, p, k = sum(lam), list(range(sum(lam))), 0
    for part in lam:
        for i in range(part):
            p[k + i] = k + (i + 1) % part
        k += part
    return tuple(p)


def alt_epsilon(x):
    """For x in A_d whose cycle type has distinct odd parts: the sign of any g with
    x = g^-1 r g, r the standard element of that type.  Distinguishes the two
    A_d-classes; flipped by conjugation with an odd permutation."""
    lam = cycle_type(x)
    r = _standard(lam)
    rc = sorted(cycles(r), key=len, reverse=True)
    xc = sorted(cycles(x), key=len, reverse=True)
    g = [None] * len(x)
    for a, b in zip(rc, xc):
        assert len(a) == len(b)
        for u, v in zip(a, b):
            g[u] = v
    return sign(tuple(g))


def refined_alternating(D):
    trip = (D[0], D[1], s_inf(*D))
    split = [_split_type(cycle_type(t)) for t in trip]
    if not any(split):
        return ("A", None)
    N = lcm(*(order(t) for t in trip))
    best = None
    for k in range(1, N + 1):
        if gcd(k, N) != 1:
            continue
        eps = tuple(alt_epsilon(power(t, k)) if s else 0 for t, s in zip(trip, split))
        for flip in (1, -1):
            v = tuple(flip * e for e in eps)
            best = v if best is None or v < best else best
    return ("A", best)


class RefinedSmall:
    """Rational refined passport for a small reference group G (elements enumerated)."""

    def __init__(self, ref):
        from sage.all import libgap
        d = len(ref[0])
        G = libgap.Group([libgap.PermList([v + 1 for v in g]) for g in ref])
        self.d = d
        self.cls = {}
        self.reps = []
        for ci, C in enumerate(G.ConjugacyClasses()):
            self.reps.append(tuple(v - 1 for v in C.Representative().ListPerm(d).sage()))
            for g in C.AsList():
                self.cls[tuple(v - 1 for v in g.ListPerm(d).sage())] = ci
        self.elements = list(self.cls)

    def __call__(self, D):
        lam = [cycle_type(t) for t in (D[0], D[1], s_inf(*D))]
        f = form(D)
        found = set()
        for y0 in self.reps:
            if cycle_type(y0) != lam[0]:
                continue
            for y1 in self.elements:
                if cycle_type(y1) != lam[1]:
                    continue
                yi = s_inf(y0, y1)
                if cycle_type(yi) != lam[2] or not is_transitive((y0, y1)):
                    continue
                if form((y0, y1)) == f:
                    found.add((y0, y1, yi))
        N = lcm(*(order(t) for t in (D[0], D[1], s_inf(*D))))
        out = set()
        for (y0, y1, yi) in found:
            for k in range(1, N + 1):
                if gcd(k, N) == 1:
                    out.add(tuple(self.cls[power(t, k)] for t in (y0, y1, yi)))
        return ("G", tuple(sorted(out)))


def refined_factory(passport_dessins, group_order):
    """Return a refined-passport function appropriate for the passport's group."""
    from math import factorial
    d = len(passport_dessins[0][0])
    if group_order == factorial(d):
        return lambda D: ("S", None)
    if group_order == factorial(d) // 2:
        return refined_alternating
    return RefinedSmall(passport_dessins[0])


# ------------------------------------------------------------- Wood invariants

WOOD_MAPS = ["z^2", "z^3", "4z(1-z)", "B21", "B31", "B22", "W2", "W3", "W4", "W5", "nu2", "xi"]


def group_fingerprint(gens):
    from sage.all import libgap
    n = len(gens[0])
    G = libgap.Group([libgap.PermList([v + 1 for v in g]) for g in gens])
    size = int(G.Size())
    st = libgap.Stabilizer(G, 1)
    sub = tuple(sorted(Counter(int(len(o)) for o in libgap.Orbits(st, list(range(1, n + 1)))).items()))
    return (size, sub)


def wood(D, maps=WOOD_MAPS):
    out = {}
    for h in MOBIUS:
        Dh = apply_map(h, D)
        for phi in maps:
            out[(phi, h)] = group_fingerprint(apply_map(phi, Dh))
    return out


# ------------------------------------------------------------- block systems

def block_systems(D):
    """All nontrivial block systems of <s0, s1>, each with its quotient dessin."""
    from sage.all import libgap
    d = len(D[0])
    G = libgap.Group([libgap.PermList([v + 1 for v in g]) for g in D])
    out = []
    seen = set()
    for blk in G.AllBlocks():
        orb = libgap.Orbit(G, blk, libgap.OnSets)
        system = tuple(sorted(tuple(sorted(int(v) - 1 for v in b)) for b in orb))
        if system in seen or len(system) in (1, d):
            continue
        seen.add(system)
        where = {}
        for bi, b in enumerate(system):
            for v in b:
                where[v] = bi
        quot = tuple(tuple(where[g[b[0]]] for b in system) for g in D)
        out.append((len(system[0]), quot))
    return out
