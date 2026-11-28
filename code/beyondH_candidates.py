"""Which non-Moebius pullback candidates of Theorem thm:enumeration(d) are realised (sage -python beyondH_candidates.py).

* 7T7-5.2_5.2_3.3.1 (candidate along Singerman's (j)) and 8T49-6.2_6.2_3.3.1.1 (along (i)): for every realisation psi
  of the inclusion and every dessin D of the passport, the transverse block systems of Mon(psi o beta_D) with quotient
  of degree d are the pullback structures D = psi^* E (Theorem thm:pullback).
* 7T6-7_7_3.3.1 (four candidates over Delta(2,3,7)): E would be a transitive dessin of degree 7 over Delta(2,3,7).
  Every transitive pair (a, b) in S_7 with a^2 = b^3 = (ab)^7 = 1 generates a group of order 168 (PSL(2,7)), and
  Mon(psi^* E) is contained in Mon(E), so it is not A_7.
* Proposition prop:twomore (proof without enumeration) uses Lemma lem:scott: the terms d_j - c_j(g) + c_{j-1}(g)
  for n = 8, j = 2 (maximum 9 in order 2, 14 in order 4, 16 for type 6.2) and n = 7, j = 3 (6, 8, 12) are
  recomputed by brute force, and an exhaustive search confirms that no x of order 2 with x z of order 4 (z of type
  6.2) generates a group containing A_8.
* The rigid realisation in 7T7-5.2_5.2_3.3.1: one class of pairs with types (2.2.2.1, 3.3.1, 5.2), group S_7; one
  class with types (2.2, 3.1, 3.1), group A_4.
Writes data/beyondH_candidates.log.
"""
import itertools as it
from math import comb, gcd
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import Partitions, PermutationGroup  # noqa: E402

import singerman as Sg  # noqa: E402
from belyidb import load  # noqa: E402
from census import convert  # noqa: E402
from monodromy import compose  # noqa: E402
from perm import cycles, mul  # noqa: E402

LINES = []


def say(s):
    print(s, flush=True)
    LINES.append(s)


def ctype(p):
    return tuple(sorted(map(len, cycles(p)), reverse=True))


def transitive(gens, n):
    seen, todo = {0}, [0]
    while todo:
        j = todo.pop()
        for g in gens:
            if g[j] not in seen:
                seen.add(g[j])
                todo.append(g[j])
    return len(seen) == n


def divides(p, o):
    return all(o % len(c) == 0 for c in cycles(p))


def triangle_pairs(n, ords):
    """Transitive pairs (a, b), a running over one element of each cycle type, with a^o0 = b^o1 = (ab)^o2 = 1:
    Counter of (types, group order)."""
    perms = list(it.permutations(range(n)))
    reps = {}
    for p in perms:
        if p != tuple(range(n)) and divides(p, ords[0]):
            reps.setdefault(ctype(p), p)
    out = Counter()
    for a in reps.values():
        for b in perms:
            if divides(b, ords[1]) and divides(mul(a, b), ords[2]) and transitive([a, b], n):
                G = PermutationGroup([[v + 1 for v in a], [v + 1 for v in b]])
                out[(ctype(a), ctype(b), ctype(mul(a, b)), G.order())] += 1
    return out


def from_type(t):
    p, k = [], 0
    for c in t:
        p += [k + (i + 1) % c for i in range(c)]
        k += c
    return tuple(p)


def order(p):
    o = 1
    for c in cycles(p):
        o = o * len(c) // gcd(o, len(c))
    return o


def c_j(p, j):
    """Number of <p>-orbits on j-subsets, by brute force."""
    seen, cnt = set(), 0
    for S in it.combinations(range(len(p)), j):
        S = frozenset(S)
        if S in seen:
            continue
        cnt += 1
        T = S
        while T not in seen:
            seen.add(T)
            T = frozenset(p[x] for x in T)
    return cnt


def scott_term(t, j):
    n = sum(t)
    p = from_type(t)
    return comb(n, j) - comb(n, j - 1) - c_j(p, j) + c_j(p, j - 1)


def scott_checks():
    types8 = [tuple(t) for t in Partitions(8)]
    m2 = max(scott_term(t, 2) for t in types8 if order(from_type(t)) == 2)
    m4 = max(scott_term(t, 2) for t in types8 if order(from_type(t)) == 4)
    t62 = scott_term((6, 2), 2)
    say("Lemma lem:scott, n = 8, j = 2 (d_2 = 20): max term %d (order 2), %d (order 4), %d (type 6.2); sum %d < 40"
        % (m2, m4, t62, m2 + m4 + t62))
    assert (m2, m4, t62) == (9, 14, 16)
    z = from_type((6, 2))
    groups = Counter()
    for x in it.permutations(range(8)):
        if order(x) == 2 and order(mul(x, z)) == 4:
            groups[PermutationGroup([[v + 1 for v in x], [v + 1 for v in z]]).order()] += 1
    say("  pairs (x, z), x of order 2, z of type 6.2, xz of order 4: group orders %s" % dict(groups))
    assert max(groups) < 20160
    t7 = [scott_term(t, 3) for t in ((2, 2, 1, 1, 1), (3, 3, 1), (7,))]
    say("Lemma lem:scott, n = 7, j = 3 (d_3 = 14): terms %s for types 2.2.1.1.1, 3.3.1, 7; sum %d < 28" % (t7, sum(t7)))
    assert t7 == [6, 8, 12]


def rigid_checks():
    for types, order_ in (((2, 2, 2, 1), (3, 3, 1), (5, 2)), 5040), (((2, 2), (3, 1), (3, 1)), 12):
        n = sum(types[0])
        b = from_type(types[1])
        sols = [a for a in it.permutations(range(n)) if ctype(a) == types[0] and ctype(mul(a, b)) == types[2]]
        cent = [g for g in it.permutations(range(n)) if mul(g, b) == mul(b, g)]
        reps, left = [], set(sols)
        while left:
            a = left.pop()
            reps.append(a)
            for g in cent:
                gi = tuple(sorted(range(n), key=lambda v: g[v]))
                left.discard(mul(mul(gi, a), g))
        orders = [PermutationGroup([[v + 1 for v in a], [v + 1 for v in b]]).order() for a in reps]
        say("passport %s: %d class(es) of pairs, group orders %s" % (types, len(reps), orders))
        assert len(reps) == 1 and orders == [order_]


def main():
    db = {r["name"]: r for r in load()}
    for name, fams in (("7T7-[10,10,3]-52-52-331-g1", ("j:", "j'")), ("8T49-[6,6,3]-62-62-3311-g1", ("i:",))):
        rec = db[name]
        d = len(convert(rec["orbits"][0][0])[0])
        found = []
        for fam in Sg.FAMILIES:
            if not fam.startswith(fams):
                continue
            for x in Sg.realisations(fam):
                for oi, orb in enumerate(rec["orbits"]):
                    for ti, t in enumerate(orb):
                        Qs = [Q for Q in Sg.transverse_quotients(compose(x["rec"], *convert(t)), d) if len(Q[0]) == d]
                        if Qs:
                            found.append((fam.split(":")[0], tuple(map(tuple, x["pattern"])), oi, ti))
        say("%s: pullbacks along the realisations of %s: %s" % (name, "/".join(f.rstrip(":") for f in fams),
                                                                  found or "none"))
    pairs = triangle_pairs(7, (2, 3, 7))
    say("transitive (2,3,7)-pairs in S_7 (a fixed per cycle type): %s" % dict(pairs))
    assert {k[3] for k in pairs} == {168}
    say("so every degree-7 dessin over Delta(2,3,7) has monodromy PSL(2,7), and 7T6-7_7_3.3.1 (group A_7) is not a "
        "pullback over Delta(2,3,7)")
    scott_checks()
    rigid_checks()
    open(os.path.join(HERE, "..", "data", "beyondH_candidates.log"), "w").write("\n".join(LINES) + "\n")


if __name__ == "__main__":
    main()
