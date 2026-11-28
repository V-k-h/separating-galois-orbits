"""Lifts of dessins along cyclic covers of prime order n (sage -python).

Usage:
    sage -python cyclic_lifts.py run N SHARD NSHARDS   # writes data/cyclic_lifts_N_SHARD.json
    sage -python cyclic_lifts.py aggregate N           # writes data/cyclic_lifts_N.json

Invariant.  For a dessin D, prescribe an exponent in Z/n for every packet (all cells of one
length over one of 0, 1, oo).  The characters chi: pi_1(X^o) -> Z/n with these local exponents
form an H^1(X, Z/n)-torsor (empty unless the exponents satisfy the residue condition).  Each
chi gives a lifted dessin of degree n d, with permutations (x, j) -> (x s_i, j + a_i[x]).
Galois conjugation multiplies all local exponents by the cyclotomic character mod n, so for
each orbit of exponent assignments under (Z/n)^x, the multiset over chi of the lifted
monodromy groups (up to conjugacy in S_{nd}: transitive identification and order) is a
Galois invariant.  This extends Proposition prop:signchar(a) from n = 2.

Exponents of face cells are taken in the code's orientation (the cycle of s0 s1 = s_inf^-1);
multiplying all exponents by a unit commutes with this convention, so orbits are unaffected.

Scope.  By the cyclic-lift theorem (A_d or S_d, d >= 7, n prime not dividing d: all lifts with
given local exponents have conjugate monodromy), full enumeration is done only where it can
help (n | d, or G not A_d/S_d) and in genus 0 (cheap, as a check); elsewhere only the
unramified characters (all exponents 0) are computed, as a check of that theorem.
"""
import json
import os
import sys
import time
from itertools import product
from math import factorial

from belyidb import load
from census import convert
from perm import cycles, mul
from mc_cells import cells, packets, refine, targets

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def zn_characters(s0, s1, expo, n):
    """Edge values (a0, a1) in Z/n, one per character with the prescribed local exponents
    expo[(fibre, frozenset(cycle))] (default 0), modulo the sheet gauge."""
    from sage.all import GF, matrix, vector, VectorSpace
    d = len(s0)
    F = GF(n)
    rows, rhs = [], []
    for c in cycles(s0):
        r = [0] * (2 * d)
        for x in c:
            r[x] = 1
        rows.append(r); rhs.append(expo.get(("0", frozenset(c)), 0))
    for c in cycles(s1):
        r = [0] * (2 * d)
        for x in c:
            r[d + x] = 1
        rows.append(r); rhs.append(expo.get(("1", frozenset(c)), 0))
    for c in cycles(mul(s0, s1)):
        r = [0] * (2 * d)
        for x in c:
            r[x] += 1
            r[d + s0[x]] += 1
        rows.append(r); rhs.append(expo.get(("oo", frozenset(c)), 0))
    A = matrix(F, rows)
    try:
        sol = A.solve_right(vector(F, rhs))
    except ValueError:
        return []
    V = VectorSpace(F, 2 * d)
    gauge = []
    for y in range(d):
        g = [0] * (2 * d)
        for x in range(d):
            g[x] = int(s0[x] == y) - int(x == y)
            g[d + x] = int(s1[x] == y) - int(x == y)
        gauge.append(V(g))
    cur = V.subspace(gauge)
    comp = []
    for v in A.right_kernel().basis():
        if v not in cur:
            comp.append(v)
            cur = V.subspace(list(cur.basis()) + [v])
    out = []
    for coeffs in product(range(n), repeat=len(comp)):
        v = sol + sum((F(c) * w for c, w in zip(coeffs, comp)), V(0))
        out.append(([int(t) for t in v[:d]], [int(t) for t in v[d:]]))
    return out


def lift_ident(s0, s1, a0, a1, n):
    from sage.all import libgap
    d = len(s0)
    def perm(s, a):
        return libgap.PermList([s[x % d] + d * (((x // d) + a[x % d]) % n) + 1 for x in range(n * d)])
    G = libgap.Group([perm(s0, a0), perm(s1, a1)])
    if not bool(libgap.IsTransitive(G, libgap.eval(f"[1..{n * d}]"))):
        return ["intrans", int(G.Size()), int(libgap.Length(libgap.Orbits(G, libgap.eval(f"[1..{n * d}]"))))]
    return ["T", int(libgap.TransitiveIdentification(G)), int(G.Size())]


def assignments(pk, n, full):
    """Orbit representatives, under multiplication by units, of packet exponent vectors
    satisfying the residue condition (code orientation: faces sum = black + white sums)."""
    keys = sorted(pk)
    if not full:
        return keys, [tuple(0 for _ in keys)]
    units = [u for u in range(1, n)]
    seen, reps = set(), []
    for v in product(range(n), repeat=len(keys)):
        lhs = sum(len(pk[k]) * e for k, e in zip(keys, v) if k[0] == "oo")
        rhs = sum(len(pk[k]) * e for k, e in zip(keys, v) if k[0] != "oo")
        if (lhs - rhs) % n:
            continue
        orbit = {tuple((u * e) % n for e in v) for u in units}
        rep = min(orbit)
        if rep not in seen:
            seen.add(rep)
            reps.append(rep)
    return keys, reps


def scope_full(r, n):
    d, G = r["degree"], r["group_order"]
    AS = G in (factorial(d), factorial(d) // 2)
    return r["genus"] == 0 or not AS or d % n == 0


def dessin_invariant(s0, s1, n, full):
    _, pk = packets(cells(s0, s1))
    keys, reps = assignments(pk, n, full)
    inv = {}
    for rep in reps:
        expo = {(fib, frozenset(c)): e for (fib, l), e in zip(keys, rep) for c in pk[(fib, l)]}
        chars = zn_characters(s0, s1, expo, n)
        if not chars:
            continue
        key = ",".join(f"{f}:{l}={e}" for (f, l), e in zip(keys, rep))
        inv[key] = sorted(json.dumps(lift_ident(s0, s1, a0, a1, n)) for a0, a1 in chars)
    return inv


def run(n, shard, nshards):
    db = {r["name"]: r for r in load()}
    tasks = []
    for r in targets():
        full = scope_full(r, n)
        for oi, orb in enumerate(db[r["name"]]["orbits"]):
            for di, t in enumerate(orb):
                tasks.append((r["name"], r["genus"], full, oi, di, t))
    mine = tasks[shard::nshards]
    path = os.path.join(DATA, f"cyclic_lifts_{n}_{shard}.json")
    out, t0 = [], time.time()
    for k, (name, genus, full, oi, di, t) in enumerate(mine):
        t1 = time.time()
        inv = dessin_invariant(*convert(t), n, full)
        out.append(dict(name=name, genus=genus, full=full, orbit=oi, dessin=di, invariants=inv))
        print(f"[{time.time()-t0:7.0f}s] {k+1}/{len(mine)} {name} orbit {oi} dessin {di}: "
              f"{len(inv)} assignments, {time.time()-t1:.1f}s", flush=True)
        json.dump(out, open(path, "w"))
    print("done", flush=True)


def aggregate(n):
    import glob
    rows = []
    for f in sorted(glob.glob(os.path.join(DATA, f"cyclic_lifts_{n}_[0-9]*.json"))):
        rows += json.load(open(f))
    rows = list({(r["name"], r["orbit"], r["dessin"]): r for r in rows}.values())
    report = []
    for r in targets():
        sub = [x for x in rows if x["name"] == r["name"]]
        n_orb = len(r["orbit_sizes"])
        sigs, const = {}, True
        for o in range(n_orb):
            invs = [x["invariants"] for x in sub if x["orbit"] == o]
            if not invs:
                continue
            const &= all(json.dumps(i, sort_keys=True) == json.dumps(invs[0], sort_keys=True) for i in invs)
            sigs[o] = invs[0]
        complete = all(sum(1 for x in sub if x["orbit"] == o) == r["orbit_sizes"][o] for o in range(n_orb))
        base = r["combos"]["all"]["partition"]
        comb = refine(base, {o: json.dumps(s, sort_keys=True) for o, s in sigs.items()}) if len(sigs) == n_orb else base
        diff = [k for k in (sigs.get(0) or {}) if len({json.dumps(s.get(k)) for s in sigs.values()}) > 1]
        rec = dict(name=r["name"], genus=r["genus"], full=sub[0]["full"] if sub else None,
                   orbit_sizes=r["orbit_sizes"], complete=complete, constant_on_orbits=const,
                   partition_battery=base, partition_combined=comb,
                   newly_separated=len(comb) > len(base), differing=diff[:20], n_differing=len(diff),
                   example={o: {k: [json.loads(v) for v in s[k]] for k in diff[:2]} for o, s in sigs.items()})
        report.append(rec)
        print(f"{r['name']:40s} g{r['genus']} {'full' if rec['full'] else 'unram'} battery {base} -> {comb}"
              f"{' NEW' if rec['newly_separated'] else ''}{'' if const else ' NONCONSTANT'}"
              f"{'' if complete else ' INCOMPLETE'} [{len(diff)} differing]", flush=True)
    json.dump(report, open(os.path.join(DATA, f"cyclic_lifts_{n}.json"), "w"), indent=1)


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif sys.argv[1] == "aggregate":
        aggregate(int(sys.argv[2]))
    elif sys.argv[1] == "time":
        db = {r["name"]: r for r in load()}
        name, n = sys.argv[2], int(sys.argv[3])
        r = next(x for x in targets() if x["name"] == name)
        t0 = time.time()
        inv = dessin_invariant(*convert(db[name]["orbits"][0][0]), n, scope_full(r, n))
        print(name, len(inv), "assignments", f"{time.time()-t0:.1f}s")
        k = next(iter(inv)); print(k, inv[k][:4])
