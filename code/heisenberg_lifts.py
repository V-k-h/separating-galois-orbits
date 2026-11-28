"""Lifts of dessins to the Clifford-Heisenberg extension E = Gamma_n x| S_n
(sage -python heisenberg_lifts.py [names...]).  Writes data/heisenberg_lifts.json.

Gamma_n = <-1, g_1, ..., g_n | g_i^2 = 1, g_i g_j = -g_j g_i (i != j)>, of order 2^(n+1): a
central extension of F_2^n by {+-1} whose squaring map is the S_n-invariant quadratic form
Q(I) = binom(|I|, 2).  S_n acts by permuting the g_i, and E = Gamma_n x| S_n.
For a dessin D with monodromy (s0, s1) in S_n, every pair of lifts (x0, x1) of (s0, s1) to E
defines a lift of the monodromy (pi_1 of P^1 minus three points is free), with
x_oo = (x0 x1)^-1.  The multiset of E-class triples (cl(x0), cl(x1), cl(x_oo)) over all lifts is
a Galois invariant of D up to simultaneous powering of the classes by units (the forgetful map of
Hurwitz spaces H(E) -> H(S_n) is defined over Q).  Elements are (eps, I, sigma) with eps in
{0, 1} (sign), I a bitmask, sigma a permutation tuple; the product follows perm.mul (first
sigma, then tau), with sigma acting on Gamma_n by g_i -> g_{sigma^-1(i)}.
"""
import json
import os
import sys
from collections import Counter
from math import gcd

from belyidb import load
from census import convert
from perm import mul, inv, cycles

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")

NAMES = ["8T50-[10,10,3]-521-521-3311-g0", "9T34-[10,12,6]-5211-432-3222-g0",
         "9T34-[14,12,2]-72-432-222111-g0", "9T34-[14,3,6]-72-33111-3222-g0",
         "9T34-[15,20,2]-531-54-222111-g0", "9T34-[20,4,6]-54-42111-3222-g0",
         "9T34-[7,14,4]-711-72-411111-g0", "7T7-[5,12,12]-511-43-43-g1",
         "7T7-[6,6,5]-61-61-511-g1", "7T7-[7,4,10]-7-4111-52-g1",
         "8T50-[8,4,4]-8-41111-44-g1", "8T50-[8,4,6]-8-41111-62-g1"]


def popcount(x):
    return bin(x).count("1")


def gmul(I, J):
    """g_I g_J = (-1)^s g_{I xor J}; s = #{(i in I, j in J): i > j}."""
    s, j = 0, J
    while j:
        b = j & -j
        s += popcount(I & ~((b << 1) - 1))      # elements of I greater than bit b
        j ^= b
    return s & 1, I ^ J


def act(sigma, I):
    """sigma . g_I, where g_i -> g_{sigma^-1(i)}: returns (sign, mask)."""
    si = inv(sigma)
    # g_I = g_{i1} ... g_{ik} (i1 < ... < ik) maps to g_{si(i1)} ... g_{si(ik)}
    eps, cur = 0, 0
    i = I
    while i:
        b = i & -i
        idx = b.bit_length() - 1
        e, cur = gmul(cur, 1 << si[idx])
        eps ^= e
        i ^= b
    return eps, cur


def emul(x, y):
    (e1, I, s), (e2, J, t) = x, y
    ea, Jt = act(s, J)
    eb, K = gmul(I, Jt)
    return (e1 ^ e2 ^ ea ^ eb, K, mul(s, t))


def einv(x):
    e, I, s = x
    si = inv(s)
    # (g, s)^-1 = (si . g^-1, si); g_I^-1 = g_I^{-1}: g_I g_I = (-1)^{binom(|I|,2)}
    k = popcount(I)
    einvI = (k * (k - 1) // 2) & 1
    ea, J = act(si, I)
    return (einvI ^ ea ^ e, J, si)


def econj(x, y):
    return emul(emul(einv(y), x), y)


def eorder(x):
    n, y = 1, x
    ident = (0, 0, tuple(range(len(x[2]))))
    while y != ident:
        y = emul(y, x)
        n += 1
    return n


def relabel(a, b):
    """h with h^-1 a h = b (perm.mul convention), for a, b of the same cycle type."""
    ca = sorted(cycles(a), key=len, reverse=True)
    cb = sorted(cycles(b), key=len, reverse=True)
    h = [0] * len(a)
    for x, y in zip(ca, cb):
        for i in range(len(x)):
            h[x[i]] = y[i]
    h = tuple(h)
    if mul(mul(inv(h), a), h) == tuple(b):
        return h
    h = inv(h)
    assert mul(mul(inv(h), a), h) == tuple(b)
    return h


class Classes:
    """E-classes over the S_n-classes of given representatives."""

    def __init__(self, n):
        self.n = n
        self.reps = {}      # cycle type -> (rep, {element over rep: class id})
        self.names = {}

    def ctype(self, s):
        return tuple(sorted((len(c) for c in cycles(s)), reverse=True))

    def setup(self, rep):
        n = self.n
        t = self.ctype(rep)
        if t in self.reps:
            return
        # centraliser generators of rep (in S_n): rotations of cycles and swaps of equal cycles
        cs = sorted(cycles(rep), key=len, reverse=True)
        gens = []
        for c in cs:
            if len(c) > 1:
                gens.append(tuple(rep[x] if x in c else x for x in range(n)))
        for a, b in zip(cs, cs[1:]):
            if len(a) == len(b):
                g = list(range(n))
                for x, y in zip(a, b):
                    g[x], g[y] = y, x
                gens.append(tuple(g))
        egens = [(0, 1 << i, tuple(range(n))) for i in range(n)] + [(0, 0, g) for g in gens]
        coset = [(e, I, tuple(rep)) for e in (0, 1) for I in range(1 << n)]
        label = {}
        k = 0
        for x in coset:
            if x in label:
                continue
            todo = [x]
            label[x] = k
            while todo:
                y = todo.pop()
                for g in egens:
                    z = econj(y, g)
                    if z not in label:
                        label[z] = k
                        todo.append(z)
            k += 1
        self.reps[t] = (tuple(rep), label)

    def cls(self, x):
        t = self.ctype(x[2])
        rep, label = self.reps[t]
        h = relabel(x[2], rep)
        y = econj(x, (0, 0, h))
        assert y[2] == rep
        return (t, label[y])


def invariant(C, s0, s1, units):
    n = len(s0)
    s0, s1 = tuple(s0), tuple(s1)
    s01 = mul(s0, s1)
    M = range(1 << n)
    c0 = {(e, I): C.cls((e, I, s0)) for e in (0, 1) for I in M}
    c1 = {(e, I): C.cls((e, I, s1)) for e in (0, 1) for I in M}
    act0 = [act(s0, J) for J in M]
    C.setup(inv(s01))
    cinv = {(e, K): C.cls(einv((e, K, s01))) for e in (0, 1) for K in M}
    cnt = Counter()
    for I0 in M:
        for J in M:
            ea, Jt = act0[J]
            eb, K = gmul(I0, Jt)
            for e0 in (0, 1):
                for e1 in (0, 1):
                    cnt[(c0[(e0, I0)], c1[(e1, J)], cinv[(e0 ^ e1 ^ ea ^ eb, K)])] += 1
    best = None
    for u, pw in units.items():
        key = tuple(sorted(((pw[a], pw[b], pw[c]), m) for (a, b, c), m in cnt.items()))
        if best is None or key < best:
            best = key
    return best


def selftest(n=5, trials=300):
    import random
    rnd = random.Random(1)
    def rel():
        s = list(range(n)); rnd.shuffle(s)
        return (rnd.randint(0, 1), rnd.randrange(1 << n), tuple(s))
    ident = (0, 0, tuple(range(n)))
    for _ in range(trials):
        a, b, c = rel(), rel(), rel()
        assert emul(emul(a, b), c) == emul(a, emul(b, c)), "associativity"
        assert emul(a, einv(a)) == ident and emul(einv(a), a) == ident, "inverse"
        assert emul(a, b)[2] == mul(a[2], b[2]), "projection"
    for i in range(n):
        gi = (0, 1 << i, tuple(range(n)))
        assert emul(gi, gi) == ident
        for j in range(n):
            if i != j:
                gj = (0, 1 << j, tuple(range(n)))
                x, y = emul(gi, gj), emul(gj, gi)
                assert x[1] == y[1] and x[0] != y[0], "anticommutation"
    return True


def powering_maps(C, reps_all, n):
    """For each unit u (mod lcm of element orders), a map class -> class of the u-th power."""
    # class representatives
    reps = {}
    for t, (rep, label) in C.reps.items():
        for x, k in label.items():
            reps.setdefault((t, k), x)
    N = 1
    for x in reps.values():
        o = eorder(x)
        N = N * o // gcd(N, o)
    units = {}
    for u in range(1, N):
        if gcd(u, N) != 1:
            continue
        pw = {}
        for key, x in reps.items():
            y, e = (0, 0, tuple(range(n))), u
            base = x
            while e:                     # x^u
                if e & 1:
                    y = emul(y, base)
                base = emul(base, base)
                e >>= 1
            C.setup(y[2])
            pw[key] = C.cls(y)
        units[u] = pw
    return units


def main(names):
    assert selftest()
    db = {r["name"]: r for r in load()}
    out = []
    for name in names:
        orbits = [[convert(t) for t in o] for o in db[name]["orbits"]]
        n = len(orbits[0][0][0])
        C = Classes(n)
        for orb in orbits:
            for s0, s1 in orb:
                for s in (s0, s1, inv(mul(tuple(s0), tuple(s1)))):
                    C.setup(s)
        units = powering_maps(C, None, n)
        per = []
        for orb in orbits:
            per.append([invariant(C, s0, s1, units) for s0, s1 in orb])
        const = all(len(set(v)) == 1 for v in per)
        forms = [v[0] for v in per]
        keyof = {f: i for i, f in enumerate(sorted(set(forms)))}
        part = {}
        for o, f in enumerate(forms):
            part.setdefault(keyof[f], []).append(o)
        rec = dict(name=name, orbit_sizes=[len(o) for o in orbits], constant_on_orbits=const,
                   partition=sorted(part.values()), n_values=len(set(forms)))
        out.append(rec)
        print(f"{name:36s} orbits {rec['orbit_sizes']}: constant {const}, partition {rec['partition']}",
              flush=True)
        json.dump(out, open(os.path.join(DATA, "heisenberg_lifts.json"), "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1:] or NAMES)
