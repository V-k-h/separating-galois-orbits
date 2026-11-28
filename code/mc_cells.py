"""Generalised middle-convolution invariants on the unexplained passports (sage -python).

Usage:
    sage -python mc_cells.py run SHARD NSHARDS     # compute, writes data/mc_cells_SHARD.json
    sage -python mc_cells.py aggregate             # merge shards, report, writes data/mc_cells.json
    sage -python mc_cells.py lifts                 # lifted-dessin monodromy, writes data/mc_lifts.json

Invariants.  Let D be a dessin of genus h and S a Galois-canonical even set of cells: a union
of "packets", a packet being all cells of a given length over a given point 0, 1 or oo.  The
sign characters chi of pi_1(X^o) with monodromy -1 exactly around the cells in S form a torsor
under H^1(X, F_2), with 2^{2h} elements.  For each chi, K = Ind chi is a signed permutation
representation, and MC_lambda(K (x) F_p) is the monodromy of a geometric local system.  Galois
conjugation permutes the torsor and, for lambda of order r > 2, the primitive r-th roots.  So
for each S the multiset, over chi (and over primitive lambda of a fixed order), of the image
up to conjugacy is a Galois invariant.  Ellenberg's hyperelliptic family (Prop. prop:mc) is
the case h = 0, S = odd faces other than P0, plus P0 if deg Q is odd.

Fingerprint of an image G <= GL_n(F_p) (all conjugation invariants):
  n; sorted composition-factor dimensions, absolute irreducibility and dim End (MeatAxe); the
  dimensions of Hom(rho, rho (x) chi) for the quadratic characters chi_01, chi_0oo, chi_1oo
  (labels fixed by Galois); and |G| when p^n <= SIZE_LIMIT (GAP's Size enumerates vectors).

Checks: every invariant must be constant on every Galois orbit (database orbits); for genus 0
the hyperelliptic S at p = 3 must reproduce the orders in data/mc_census.json.
"""
import json
import os
import sys
import time
from itertools import product

from belyidb import load
from census import convert
from middle_convolution import middle_convolution_field, signed_matrices
from perm import cycles, mul, s_inf

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
SIZE_LIMIT = 3 ** 8          # GAP's Size enumerates vectors; larger is too slow at scale
# (label, p, lambdas): lambda = -1 at p = 3, 5, 7; primitive roots of order 3, 4, 6.
SPECS = [("l-1p3", 3, [-1]), ("l-1p5", 5, [-1]), ("l-1p7", 7, [-1]),
         ("o3p7", 7, [2, 4]), ("o4p5", 5, [2, 3]), ("o6p7", 7, [3, 5])]
QUAD = {"chi01": (-1, -1), "chi0oo": (-1, 1), "chi1oo": (1, -1)}


def targets():
    census = json.load(open(os.path.join(DATA, "census.json")))
    return sorted((r for r in census if not r["combos"]["all"]["explained"]),
                  key=lambda r: (r["genus"], r["degree"], r["name"]))


def cells(s0, s1):
    """List of (fibre, length, cycle) over all three points."""
    return [(fib, len(c), c) for fib, perm in (("0", s0), ("1", s1), ("oo", s_inf(s0, s1)))
            for c in cycles(perm)]


def packets(cs):
    keys = sorted({(fib, l) for fib, l, _ in cs})
    return keys, {k: [c for fib, l, c in cs if (fib, l) == k] for k in keys}


def canonical_sets(cs):
    """All unions of packets with an even number of cells."""
    keys, pk = packets(cs)
    out = []
    for choice in product([0, 1], repeat=len(keys)):
        chosen = [k for k, b in zip(keys, choice) if b]
        if sum(len(pk[k]) for k in chosen) % 2 == 0:
            out.append(chosen)
    return out, pk


def sign_characters(s0, s1, S_cells):
    """One edge-sign solution (a0, a1) per sign character of pi_1(X^o) with value -1 exactly
    around the cycles in S_cells (given as (fibre, cycle)): 2^{2h} of them.  Solutions are
    taken modulo the sheet-sign gauge, of dimension d - 1."""
    from sage.all import GF, matrix, vector, VectorSpace
    d = len(s0)
    F = GF(2)
    Sset = {(fib, frozenset(c)) for fib, c in S_cells}
    rows, rhs = [], []
    for c in cycles(s0):
        r = [0] * (2 * d)
        for x in c:
            r[x] = 1
        rows.append(r); rhs.append(1 if ("0", frozenset(c)) in Sset else 0)
    for c in cycles(s1):
        r = [0] * (2 * d)
        for x in c:
            r[d + x] = 1
        rows.append(r); rhs.append(1 if ("1", frozenset(c)) in Sset else 0)
    for c in cycles(mul(s0, s1)):            # same cells as the cycles of s_inf
        r = [0] * (2 * d)
        for x in c:
            r[x] ^= 1
            r[d + s0[x]] ^= 1
        rows.append(r); rhs.append(1 if ("oo", frozenset(c)) in Sset else 0)
    A = matrix(F, rows)
    sol = A.solve_right(vector(F, rhs))
    V = VectorSpace(F, 2 * d)
    gauge = []
    for y in range(d):
        g = [0] * (2 * d)
        for x in range(d):
            g[x] = (int(x == y) + int(s0[x] == y)) % 2
            g[d + x] = (int(x == y) + int(s1[x] == y)) % 2
        gauge.append(V(g))
    cur = V.subspace(gauge)
    comp = []
    for v in A.right_kernel().basis():
        if v not in cur:
            comp.append(v)
            cur = V.subspace(list(cur.basis()) + [v])
    out = []
    for bits in product([0, 1], repeat=len(comp)):
        v = sol + sum((b * w for b, w in zip(bits, comp)), V(0))
        out.append(([int(t) for t in v[:d]], [int(t) for t in v[d:]]))
    return out


def twist_dims(mats, F):
    """dim Hom(rho, rho (x) chi) for the three quadratic characters."""
    from sage.all import identity_matrix, matrix, block_matrix
    n = mats[0].nrows()
    I = identity_matrix(F, n)
    res = {}
    for name, vals in QUAD.items():
        blocks = [m.transpose().tensor_product(I) - F(v) * I.tensor_product(m)
                  for m, v in zip(mats, vals)]
        M = block_matrix(F, [[b] for b in blocks], subdivide=False)
        res[name] = int(n * n - M.rank())
    return res


def fingerprint(mats, p, quad):
    from sage.all import GF, libgap
    n = int(mats[0].nrows())
    if n == 0:
        return [0]
    F = GF(p)
    gens = [libgap(m) for m in mats]
    M = libgap.GModuleByMats(gens, libgap.GF(p))
    cf = libgap.eval("MTX.CompositionFactors")(M)
    dims = sorted(int(libgap.eval("MTX.Dimension")(c)) for c in cf)
    absirr = None
    if len(dims) == 1:
        absirr = bool(libgap.eval("MTX.IsAbsolutelyIrreducible")(M))
    dim_end = int(libgap.Length(libgap.eval("MTX.BasisModuleEndomorphisms")(M)))
    order = int(libgap.Group(gens).Size()) if p ** n <= SIZE_LIMIT else None
    fp = [n, dims, absirr, dim_end, order]
    if quad:
        td = twist_dims(mats, F)
        fp.append([td[k] for k in sorted(td)])
    return fp


def dessin_invariants(s0, s1):
    from sage.all import GF
    cs = cells(s0, s1)
    sets, pk = canonical_sets(cs)
    inv = {}
    for chosen in sets:
        S_cells = [(fib, c) for (fib, l) in chosen for c in pk[(fib, l)]]
        chars = sign_characters(s0, s1, S_cells)
        key = ",".join(f"{fib}:{l}" for fib, l in chosen) or "-"
        entry = {}
        for lab, p, lams in SPECS:
            F = GF(p)
            fps = []
            for a0, a1 in chars:
                M0, M1 = signed_matrices(s0, s1, a0, a1)
                A0, A1 = M0.inverse().transpose(), M1.inverse().transpose()
                for lam in lams:
                    mats = middle_convolution_field([A0, A1], F(lam), F)
                    fps.append(fingerprint(mats, p, quad=True))
            entry[lab] = sorted(json.dumps(f) for f in fps)
        inv[key] = entry
    return inv, len(sets)


def run(shard, nshards):
    db = {r["name"]: r for r in load()}
    tasks = []
    for r in targets():
        for oi, orb in enumerate(db[r["name"]]["orbits"]):
            for di, t in enumerate(orb):
                tasks.append((r["name"], r["genus"], oi, di, t))
    mine = tasks[shard::nshards]
    out = []
    t0 = time.time()
    path = os.path.join(DATA, f"mc_cells_{shard}.json")
    for k, (name, genus, oi, di, t) in enumerate(mine):
        D = convert(t)
        t1 = time.time()
        inv, nsets = dessin_invariants(*D)
        out.append(dict(name=name, genus=genus, orbit=oi, dessin=di, invariants=inv))
        print(f"[{time.time()-t0:7.0f}s] {k+1}/{len(mine)} {name} orbit {oi} dessin {di}: "
              f"{nsets} sets, {time.time()-t1:.1f}s", flush=True)
        json.dump(out, open(path, "w"))
    print("done", flush=True)


def refine(partition, key):
    out = []
    for cls in partition:
        groups = {}
        for i in cls:
            groups.setdefault(key[i], []).append(i)
        out.extend(groups.values())
    return sorted(out)


def aggregate():
    import glob
    rows = []
    for f in sorted(glob.glob(os.path.join(DATA, "mc_cells_[0-9]*.json"))):
        rows += json.load(open(f))
    census = {r["name"]: r for r in targets()}
    rows = list({(r["name"], r["orbit"], r["dessin"]): r for r in rows}.values())   # drop reruns
    by = {}
    for r in rows:
        by.setdefault(r["name"], {}).setdefault(r["orbit"], []).append(r)
    report = []
    for name, r in census.items():
        orbs = by.get(name, {})
        n_orb = len(r["orbit_sizes"])
        complete = all(len(orbs.get(o, [])) == r["orbit_sizes"][o] for o in range(n_orb))
        # constancy on each orbit, invariant by invariant
        nonconst = []
        sig = {}
        for o in range(n_orb):
            invs = [x["invariants"] for x in orbs.get(o, [])]
            if not invs:
                continue
            for S in invs[0]:
                for lab in invs[0][S]:
                    vals = {json.dumps(i.get(S, {}).get(lab)) for i in invs}
                    if len(vals) > 1:
                        nonconst.append((o, S, lab))
            sig[o] = invs[0]
        base = r["combos"]["all"]["partition"]
        # which (S, spec) entries separate orbits within a battery class?
        separating = []
        common = set.intersection(*[{(S, lab) for S in s for lab in s[S]} for s in sig.values()]) if sig else set()
        for S, lab in sorted(common):
            key = {o: json.dumps(sig[o][S][lab]) for o in sig}
            part = refine(base, key) if len(key) == n_orb else base
            if len(part) > len(base):
                separating.append(dict(set=S, spec=lab, partition=part))
        full_key = {o: json.dumps(sig[o], sort_keys=True) for o in sig}
        combined = refine(base, full_key) if len(full_key) == n_orb else base
        rec = dict(name=name, genus=r["genus"], orbit_sizes=r["orbit_sizes"], complete=complete,
                   partition_battery=base, partition_combined=combined,
                   newly_separated=len(combined) > len(base), nonconstant=nonconst[:20],
                   n_nonconstant=len(nonconst), separating=separating[:50],
                   n_separating=len(separating))
        report.append(rec)
        flag = " NEW" if rec["newly_separated"] else ""
        bad = f" NONCONSTANT({len(nonconst)})" if nonconst else ""
        inc = "" if complete else " INCOMPLETE"
        print(f"{name:40s} g{r['genus']} battery {base} -> {combined}{flag}{bad}{inc}"
              f" [{len(separating)} separating entries]")
    json.dump(report, open(os.path.join(DATA, "mc_cells.json"), "w"), indent=1)
    validate(rows)


def validate(rows):
    """Genus 0: Ellenberg's set S (odd faces other than P0, plus P0 if deg Q is odd) must give
    the mod-3 orders of data/mc_census.json at every canonical point."""
    ref = {}
    for f in ["mc_census.json"] + [f"mc_census_{i}.json" for i in range(6)]:
        path = os.path.join(DATA, f)
        if os.path.exists(path):
            for rec in json.load(open(path)):
                for oi, sig in enumerate(rec["per_orbit"]):
                    for x in sig:
                        if "3" in x["orders"]:
                            ref[(rec["name"], oi, x["point"])] = x["orders"]["3"]
    checked = mism = 0
    for r in rows:
        if r["genus"] != 0 or r["dessin"] != 0:
            continue
        inv = r["invariants"]
        keys = [tuple(k.split(":")) for S in inv for k in S.split(",") if S != "-"]
        faces = sorted({int(l) for f, l in keys if f == "oo"})
        d = int(r["name"].split("T")[0])
        for (name, oi, point), order in ref.items():
            if name != r["name"] or oi != r["orbit"]:
                continue
            fib, e = point.split(":e")
            e = int(e)
            degQ = d - e if fib == "oo" else d
            S = {("oo", l) for l in faces if l % 2 == 1}
            if fib == "oo":
                S.discard(("oo", e))
            if degQ % 2 == 1:
                S.add((fib, e))
            key = ",".join(f"{f}:{l}" for f, l in sorted(S)) or "-"
            if key not in inv:
                continue
            fps = [json.loads(s) for s in inv[key]["l-1p3"]]
            ours = fps[0][4] if fps and len(fps[0]) > 4 else None
            checked += 1
            if ours != order:
                mism += 1
                print("VALIDATION MISMATCH", name, oi, point, key, ours, order)
    print(f"validation against mc_census (genus 0, p = 3): {checked} checked, {mism} mismatches")


def lift_ident(s0, s1, a0, a1):
    """Monodromy of the degree-2d cover defined by the signed permutations (M0, M1): the
    dessin lifted along the double cover of X^o cut out by the sign character.  Returns
    ["T", transitive id, order] or ["intrans", order] (trivial character)."""
    from sage.all import libgap
    d = len(s0)
    def perm(s, a):
        return libgap.PermList([s[x % d] + d * (((x // d) + a[x % d]) % 2) + 1 for x in range(2 * d)])
    G = libgap.Group([perm(s0, a0), perm(s1, a1)])
    if not bool(libgap.IsTransitive(G, libgap.eval(f"[1..{2 * d}]"))):
        return ["intrans", int(G.Size())]
    return ["T", int(libgap.TransitiveIdentification(G)), int(G.Size())]


def lifts():
    """For every target, canonical S and sign character: the monodromy group (transitive id)
    of the lifted dessin of degree 2d.  For S empty and genus 1 these are the lifts along the
    three 2-isogenies onto X.  The multiset over the torsor is a Galois invariant.  Writes
    data/mc_lifts.json."""
    db = {r["name"]: r for r in load()}
    report = []
    for r in targets():
        orbits = [[convert(t) for t in o] for o in db[r["name"]]["orbits"]]
        sigs, const = [], True
        for orb in orbits:
            per = []
            for D in orb:
                sets, pk = canonical_sets(cells(*D))
                inv = {}
                for chosen in sets:
                    S_cells = [(fib, c) for (fib, l) in chosen for c in pk[(fib, l)]]
                    key = ",".join(f"{f}:{l}" for f, l in chosen) or "-"
                    inv[key] = sorted(json.dumps(lift_ident(D[0], D[1], a0, a1))
                                      for a0, a1 in sign_characters(D[0], D[1], S_cells))
                per.append(inv)
            const &= all(json.dumps(x, sort_keys=True) == json.dumps(per[0], sort_keys=True) for x in per)
            sigs.append(per[0])
        base = r["combos"]["all"]["partition"]
        comb = refine(base, {o: json.dumps(s, sort_keys=True) for o, s in enumerate(sigs)})
        diff = [S for S in sigs[0] if len({json.dumps(s.get(S)) for s in sigs}) > 1]
        rec = dict(name=r["name"], genus=r["genus"], orbit_sizes=r["orbit_sizes"],
                   constant_on_orbits=const, partition_battery=base, partition_combined=comb,
                   newly_separated=len(comb) > len(base), differing_sets=diff,
                   per_orbit=[{S: [json.loads(v) for v in s[S]] for S in diff} for s in sigs])
        report.append(rec)
        print(f"{r['name']:40s} battery {base} -> {comb}"
              f"{' NEW' if rec['newly_separated'] else ''}{'' if const else ' NONCONSTANT'}", flush=True)
    json.dump(report, open(os.path.join(DATA, "mc_lifts.json"), "w"), indent=1)


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(int(sys.argv[2]), int(sys.argv[3]))
    elif sys.argv[1] == "aggregate":
        aggregate()
    elif sys.argv[1] == "lifts":
        lifts()
    elif sys.argv[1] == "time":
        db = {r["name"]: r for r in load()}
        name = sys.argv[2]
        t = db[name]["orbits"][0][0]
        t0 = time.time()
        inv, n = dessin_invariants(*convert(t))
        print(name, n, "sets", f"{time.time()-t0:.1f}s")
        k = next(iter(inv))
        print(k, {lab: v[:2] for lab, v in inv[k].items()})
