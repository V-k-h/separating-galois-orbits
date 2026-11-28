"""Exact certificate for the wreath recursions of the Belyi-extending maps (sage -python biset_certificate.py).

The recursions in data/wreath_recursions.json (Table 1), data/map_library.json (983 maps) and those of the Singerman
realisations (singerman.realisations) come from floating-point path tracking.  This script proves, with exact
arithmetic and permutation computations only, that each of them is a recursion of the right marked covering, up to
the choice of connecting paths and of the numbering of the fibre.  Such a change replaces w_{i,j} by
h_j w_{i,j} h_{p_i(j)}^{-1} and conjugates the monodromy of every composite phi o beta by a permutation, so it changes
no composite dessin.

Lemma (peripheral certificate).  Let phi be Belyi-extending of degree m, with monodromy (p, q) as a cover of
P^1 - {0,1,oo}, and let words w_{i,j} in F_2 = <a, b> be given on the edges of its Schreier graph.  For each cycle of
p, of q and of pq (the punctures of phi^-1(P^1 - {0,1,oo})) let its peripheral word be the product of the words
along the cycle (for pq the inverse of the product of w_{0,j} w_{1,p(j)}), up to conjugacy.  Suppose that the
peripheral words of the punctures other than the points 0, 1, oo of the source are trivial, and that those of 0, 1,
oo are conjugate to a, b, c = (ab)^-1.  Then the w_{i,j} are a recursion of phi up to the change above.
Proof.  The words define a homomorphism from pi_1 of the Schreier graph, i.e. of the punctured source, to F_2.  It
kills the unmarked peripheral loops, so it factors through pi_1(P^1 - {0,1,oo}) = F_2 of the source, and composed
with the inverse of the geometric identification it gives an endomorphism h of F_2 with h(a) ~ a, h(b) ~ b,
h(ab) ~ ab.  Such h is inner: after conjugation h(a) = a and h(b) = v b v^-1; write v = a^k v' b^l with v' neither
beginning with a^(+-1) nor ending with b^(+-1); if v' != 1 then a v' b v'^-1 is cyclically reduced of length
2 + 2|v'| > 2, so it is not conjugate to ab; hence v' = 1 and h is conjugation by a^k.  Two edge labellings with the
same homomorphism on closed loops differ by a change of connecting paths.

What remains is to know (p, q) up to conjugacy and which punctures are the source points 0, 1, oo:
  * Q-rational maps (Table 1 and the library): the cycle types are read off the exact factorisation of N, N - D, D;
    all transitive pairs with these cycle types are enumerated, and for each the real structures (involutions r with
    r p r = p^-1, r q r = q^-1) give the cyclic order of the real special points, which is matched with the exact
    order of the real roots of N, N - D, D.  Exactly one dessin and one marking up to automorphism survive.
  * Singerman realisations: the base dessin is the only one in its passport, the source points 0, 1, oo are the
    three cone points in all 3! orders, and the cone points are all the points of their types.  The multiset of
    certified markings of the six realisations, up to automorphism, equals that of the six orders.
(The ordered real points are computed with sympy's exact real root isolation; the rest is permutation arithmetic.)
Writes data/biset_certificate.log.
"""
import itertools as it
import json
import os
import sys
import time
from collections import Counter
from functools import lru_cache

import sympy as S

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from belyi_extending import MAPS  # noqa: E402
from monodromy import reduce_word  # noqa: E402
from perm import cycles, inv, mul  # noqa: E402

z = S.symbols("z")
A, B, C = (1,), (2,), (-2, -1)          # a, b, c = (ab)^-1 as cyclically reduced words


def cyclic(w):
    """Canonical form of the conjugacy class of a word of F_2."""
    w = reduce_word(w)
    while len(w) > 1 and w[0] == -w[-1]:
        w = w[1:-1]
    return min((tuple(w[k:] + w[:k]) for k in range(len(w))), default=())


def faces(p, q, w0, w1):
    """Punctures (type 0/1/oo, length, peripheral word) and the puncture of each (type, sheet)."""
    fs, loc = [], {}
    for typ, perm in enumerate((p, q, mul(p, q))):
        for cy in cycles(perm):
            w = []
            for j in cy:
                w += w0[j] if typ == 0 else w1[j] if typ == 1 else w0[j] + w1[p[j]]
            if typ == 2:
                w = [-x for x in w[::-1]]
            for j in cy:
                loc[typ, j] = len(fs)
            fs.append((typ, len(cy), cyclic(w)))
    return fs, loc


def conjugacies(p, q, r, s):
    """Permutations a with a p a^-1 = r, a q a^-1 = s (as maps of labels), for transitive (p, q)."""
    for root in range(len(p)):
        a, todo, ok = {0: root}, [0], True
        while todo and ok:
            j = todo.pop()
            for v, w in ((p[j], r[a[j]]), (q[j], s[a[j]])):
                if v in a:
                    if a[v] != w:
                        ok = False
                        break
                else:
                    a[v] = w
                    todo.append(v)
        if ok and len(a) == len(p) and len(set(a.values())) == len(p):
            yield tuple(a[j] for j in range(len(p)))


@lru_cache(None)
def passport_pairs(p, qt, rt):
    """Representatives, up to simultaneous conjugation, of the transitive pairs (p, q) with q of type qt and pq of
    type rt (p fixed: every pair is conjugate to one with this p)."""
    reps = []
    for q in it.permutations(range(len(p))):
        if tuple(sorted(map(len, cycles(q)))) != qt or tuple(sorted(map(len, cycles(mul(p, q))))) != rt:
            continue
        reached = {0}
        while True:
            nxt = reached | {p[j] for j in reached} | {q[j] for j in reached}
            if nxt == reached:
                break
            reached = nxt
        if len(reached) != len(p):
            continue
        if not any(any(conjugacies(p, q, p, q0)) for q0 in reps):
            reps.append(q)
    return reps


def marking_orbits(p, q, marks, loc):
    autos = list(conjugacies(p, q, p, q))
    rep = {v: (typ, j) for (typ, j), v in loc.items()}

    def moved(mark, a):
        return tuple(loc[rep[v][0], a[rep[v][1]]] for v in mark)
    return Counter(min(moved(mark, a) for a in autos) for mark in marks)


# ------------------------------------------------------------------ Q-rational maps

def algebraic_data(f):
    """Cycle types over 0, 1, oo and the ordered real special points (target type, ramification, mark) of f."""
    n, d = [S.Poly(v, z) for v in S.fraction(S.cancel(f))]
    m = max(n.degree(), d.degree())
    assert n.gcd(d).degree() == 0
    W = n.diff() * d - n * d.diff()
    assert (n * d * (n - d)).rem(W.sqf_part()).is_zero          # critical values in {0, 1, oo}
    for a in (0, 1):
        assert d.eval(a) == 0 or n.eval(a) in (0, d.eval(a))    # f(0), f(1) in {0, 1, oo}
    assert n.degree() != d.degree() or n.LC() == d.LC()         # f(oo) in {0, 1, oo}
    types, pts, infinity = [], [], None
    for typ, P in enumerate((n, n - d, d)):
        ram = []
        for fac, e in S.factor_list(P)[1]:
            ram += [e] * fac.degree()
        for (lo, hi), e in P.intervals(eps=S.Rational(1, 10 ** 14)):
            mark = 0 if lo == hi == 0 else 1 if lo == hi == 1 else None
            pts.append((lo, hi, typ, e, mark))
        if P.degree() < m:
            ram.append(m - P.degree())
            infinity = (typ, m - P.degree(), 2)
        types.append(tuple(sorted(ram)))
    pts.sort()
    assert all(x[1] < y[0] for x, y in zip(pts, pts[1:]))       # isolating intervals are disjoint
    assert infinity is not None
    return types, [(v[2], v[3], v[4]) for v in pts] + [infinity]


def markings(p, q, profile):
    """Markings (punctures of the source points 0, 1, oo) of the dessin (p, q) compatible with the real profile."""
    fs, loc = faces(p, q, [[] for _ in p], [[] for _ in q])
    sig = [f[:2] for f in fs]
    target = [v[:2] for v in profile]
    ip, iq, answers = inv(p), inv(q), set()
    for r in it.permutations(range(len(p))):
        if any(r[r[j]] != j or r[p[j]] != ip[r[j]] or r[q[j]] != iq[r[j]] for j in range(len(p))):
            continue
        edges = []                                               # real edges of the triangulation
        for j in range(len(p)):
            if r[j] == j:
                edges.append((loc[0, j], loc[1, j]))
            if r[j] == p[j]:
                edges.append((loc[0, j], loc[2, j]))
            if r[j] == iq[j]:
                edges.append((loc[1, j], loc[2, j]))
        adj = {}
        for k, (x, y) in enumerate(edges):
            adj.setdefault(x, []).append((y, k))
            adj.setdefault(y, []).append((x, k))
        if len(adj) != len(profile) or any(len(v) != 2 for v in adj.values()):
            continue
        for start in adj:
            for cur, prev in adj[start]:
                seq = [start]
                while cur != start and len(seq) <= len(profile):
                    seq.append(cur)
                    cur, prev = next((v, e) for v, e in adj[cur] if e != prev)
                if len(seq) != len(profile) or [sig[v] for v in seq] != target:
                    continue
                marks = [None] * 3
                for v, (_, _, mk) in zip(seq, profile):
                    if mk is not None:
                        marks[mk] = v
                answers.add(tuple(marks))
    return answers


def certify_rational(name, f, R):
    p, q = [tuple(r[0]) for r in R]
    w0, w1 = R[0][1], R[1][1]
    types, profile = algebraic_data(f)
    assert [tuple(sorted(map(len, cycles(t)))) for t in (p, q, mul(p, q))] == types, "cycle types"
    compatible = [qq for qq in passport_pairs(p, types[1], types[2]) if markings(p, qq, profile)]
    assert len(compatible) == 1, "real profile does not determine the dessin"
    assert any(conjugacies(p, q, p, compatible[0])), "stored permutations are not the dessin of f"
    fs, loc = faces(p, q, w0, w1)
    assert all(v[2] in ((), A, B, C) for v in fs), "a peripheral word is not trivial, a, b or c"
    assert all(sum(v[2] == w for v in fs) == 1 for w in (A, B, C))
    cand = tuple(next(i for i, v in enumerate(fs) if v[2] == w) for w in (A, B, C))
    allowed = marking_orbits(p, q, markings(p, q, profile), loc)
    assert len(allowed) == 1, "real profile does not determine the marking"
    assert set(marking_orbits(p, q, [cand], loc)) <= set(allowed), "marked punctures in the wrong place"
    return True


# ------------------------------------------------------------------ Singerman realisations

def certify_singerman():
    import singerman as Sg
    out = []
    for fam, (src, cone) in Sg.FAMILIES.items():
        reals = Sg.realisations(fam)
        p0, q0 = [tuple(int(x) for x in r[0]) for r in reals[0]["rec"]]
        qt = tuple(sorted(map(len, cycles(q0))))
        rt = tuple(sorted(map(len, cycles(mul(p0, q0)))))
        reps = passport_pairs(p0, qt, rt)
        assert len(reps) == 1, (fam, "base passport has %d dessins" % len(reps))
        label = {"0": 0, "1": 1, "oo": 2}
        cone_types = Counter((label[t], e) for t, e in cone)
        everything = []
        for real in reals:
            p, q = [tuple(int(x) for x in r[0]) for r in real["rec"]]
            w0, w1 = [list(map(list, r[1])) for r in real["rec"]]
            assert any(conjugacies(p, q, p0, reps[0])), (fam, "not the base dessin")
            fs, loc = faces(p, q, w0, w1)
            assert all(v[2] in ((), A, B, C) for v in fs), (fam, "peripheral word")
            assert all(sum(v[2] == w for v in fs) == 1 for w in (A, B, C)), fam
            cand = tuple(next(i for i, v in enumerate(fs) if v[2] == w) for w in (A, B, C))
            pat = tuple((label[t], e) for t, e in real["pattern"])
            assert tuple(fs[i][:2] for i in cand) == pat, (fam, "marked punctures of the wrong type")
            cone_faces = [i for i, v in enumerate(fs) if v[:2] in cone_types]
            assert Counter(fs[i][:2] for i in cone_faces) == cone_types, (fam, "cone points")
            # all 3! orders of the cone points, for the multiset comparison (in this labelling)
            everything = list(marking_orbits(p, q, list(it.permutations(cone_faces, 3)), loc).elements())
            ref = (p, q, loc)
        # compare in one labelling: map every certified marking to the labelling of the last realisation
        assert len(reals) == 6, fam
        ok = _same_multiset(reals, ref, everything)
        out.append((fam, src, len(reals), ok))
    return out


def _same_multiset(reals, ref, everything):
    """The certified markings of the six realisations, transported to one labelling, form the multiset of all
    3! orders of the cone points, up to automorphism."""
    pr, qr, locr = ref
    certified = Counter()
    for real in reals:
        p, q = [tuple(int(x) for x in r[0]) for r in real["rec"]]
        w0, w1 = [list(map(list, r[1])) for r in real["rec"]]
        fs, loc = faces(p, q, w0, w1)
        cand = tuple(next(i for i, v in enumerate(fs) if v[2] == w) for w in (A, B, C))
        a = next(conjugacies(p, q, pr, qr))                     # relabelling sheets j -> a[j]
        rep = {v: (typ, j) for (typ, j), v in loc.items()}
        moved = tuple(locr[rep[v][0], a[rep[v][1]]] for v in cand)
        certified += marking_orbits(pr, qr, [moved], locr)
    return certified == Counter(everything)


def main():
    t0 = time.time()
    lines = []
    table = json.load(open(os.path.join(HERE, "..", "data", "wreath_recursions.json")))
    library = json.load(open(os.path.join(HERE, "..", "data", "map_library.json")))
    rows = [("Table 1 " + name, f, table[name]) for name, f in MAPS.items()]
    rows += [("library %d" % k, S.sympify(r["phi"].replace("^", "**")), r["recursion"]) for k, r in enumerate(library)]
    n_ok = 0
    for name, f, R in rows:
        try:
            certify_rational(name, f, R)
            n_ok += 1
        except AssertionError as e:
            lines.append("%s: NOT CERTIFIED (%s)" % (name, e))
            print(lines[-1], flush=True)
    lines.append("Q-rational maps (18 of Table 1, 983 library maps): %d of %d recursions certified exactly (%.0fs)"
                 % (n_ok, len(rows), time.time() - t0))
    print(lines[-1], flush=True)
    sg = certify_singerman()
    for fam, src, n, ok in sg:
        lines.append("Singerman %s (%s): %d realisations certified, markings = all orders of the cone points: %s"
                     % (fam.split(":")[0], src, n, ok))
        print(lines[-1], flush=True)
    total = n_ok == len(rows) and all(ok for *_, ok in sg)
    lines.append("all recursions certified exactly: %s (%.0fs)" % (total, time.time() - t0))
    print(lines[-1])
    open(os.path.join(HERE, "..", "data", "biset_certificate.log"), "w").write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
