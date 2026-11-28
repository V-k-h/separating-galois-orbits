"""Independent recomputation of the Hurwitz-curve lower bounds of hurwitz_lowerbound.py (sage -python hurwitz_lb_verify.py).

For every passport whose lower bound was raised by data/hurwitz_lb/, choose a smallest set of the recorded
configurations (split point, class of g_lambda, class of g') that together with the old signatures of
scan_uncomputed.py already gives the new bound, and recompute each of them by a different method:

  * the Nielsen class is enumerated with the SECOND entry fixed (hurwitz_lowerbound.py fixes the first), the
    other entry and g_lambda running over their classes;
  * tuples are identified up to S_d-conjugation by a breadth-first relabelling, minimised over the start point
    (hurwitz_lowerbound.py uses the centraliser of the fixed entry);
  * the three branch cycles of the lambda-line are sigma_2^2, sigma_1^2 and sigma_1 sigma_0^2 sigma_1^-1, and we
    check that their product is the identity on every Nielsen class;
  * components, genera (Riemann-Hurwitz), cusp widths over lambda = x and the dessin at each cusp are recomputed.

The per-dessin values must agree exactly with the stored ones; then the bound follows from recomputed data.
Writes data/hurwitz_lb_verify.json.
"""
import json
import os
import sys
from collections import Counter, defaultdict
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from scan_uncomputed import passport_triples  # noqa: E402  (input only: the triples of the passport)

DATA = os.path.join(HERE, "..", "data")
MAXCOST = float(os.environ.get("LBV_MAXCOST", 4e6))


def comp(a, b):                       # first a, then b
    return tuple(b[x] for x in a)


def inverse(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def cyc_type(g):
    seen, out = set(), []
    for i in range(len(g)):
        if i not in seen:
            n, j = 0, i
            while j not in seen:
                seen.add(j)
                j = g[j]
                n += 1
            out.append(n)
    return tuple(sorted(out, reverse=True))


def is_transitive(gens):
    d = len(gens[0])
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for g in gens:
            if g[x] not in seen:
                seen.add(g[x])
                todo.append(g[x])
    return len(seen) == d


def bfs_canon(gens):
    """Lexicographically least relabelling by breadth-first search from some point (gens transitive)."""
    d = len(gens[0])
    best = None
    for s in range(d):
        lab = {s: 0}
        order = [s]
        k = 0
        while k < len(order):
            x = order[k]
            k += 1
            for g in gens:
                y = g[x]
                if y not in lab:
                    lab[y] = len(order)
                    order.append(y)
        cand = tuple(tuple(lab[g[order[i]]] for i in range(d)) for g in gens)
        if best is None or cand < best:
            best = cand
    return best


_BYTYPE = {}


def of_type(d, t):
    if d not in _BYTYPE:
        b = defaultdict(list)
        for p in permutations(range(d)):
            b[cyc_type(p)].append(p)
        _BYTYPE[d] = b
    return _BYTYPE[d].get(tuple(t), [])


def hmove(t, i):
    t = list(t)
    a, b = t[i], t[i + 1]
    t[i], t[i + 1] = b, comp(comp(inverse(b), a), b)
    return tuple(t)


def hmove_inv(t, i):
    t = list(t)
    x, y = t[i], t[i + 1]
    t[i], t[i + 1] = comp(comp(x, y), inverse(x)), x
    return tuple(t)


def rotate(D, point):
    s0, s1 = D
    sinf = inverse(comp(s0, s1))
    return {"oo": (s0, s1), "0": (s1, sinf), "1": (sinf, s0)}[point]


def config(dessins, point, c3, T4):
    """Per-dessin invariant {dessin index: sorted [((deg, genus, width), count)]} for one Nielsen class."""
    rot = [rotate(D, point) for D in dessins]
    d = len(rot[0][0])
    for a, b in rot:
        x = inverse(comp(a, b))
        assert comp(comp(a, b), x) == tuple(range(d))
    T0, T1 = cyc_type(rot[0][0]), cyc_type(rot[0][1])
    Tx = cyc_type(inverse(comp(*rot[0])))
    dform = {bfs_canon(D): k for k, D in enumerate(rot)}
    rep1 = rot[0][1]
    C0, C3 = of_type(d, T0), of_type(d, c3)
    Ni = set()
    for g0 in C0:
        h = comp(g0, rep1)
        for gl in C3:
            gp = inverse(comp(h, gl))
            if cyc_type(gp) != T4:
                continue
            t = (g0, rep1, gl, gp)
            if is_transitive(t):
                Ni.add(bfs_canon(t))
    Ni = sorted(Ni)
    idx = {t: i for i, t in enumerate(Ni)}

    def act(f):
        return [idx[bfs_canon(f(t))] for t in Ni]
    Binf = act(lambda t: hmove(hmove(t, 2), 2))
    B1 = act(lambda t: hmove(hmove(t, 1), 1))
    B0 = act(lambda t: hmove_inv(hmove(hmove(hmove(t, 1), 0), 0), 1))
    n = len(Ni)
    # branch cycle relation on the lambda-line: some product of the three generators is trivial
    prods = {}
    for name, order in (("0,1,oo", (B0, B1, Binf)), ("oo,1,0", (Binf, B1, B0)), ("1,0,oo", (B1, B0, Binf)),
                        ("oo,0,1", (Binf, B0, B1)), ("0,oo,1", (B0, Binf, B1)), ("1,oo,0", (B1, Binf, B0))):
        P = list(range(n))
        for A in order:
            P = [A[x] for x in P]
        prods[name] = all(P[x] == x for x in range(n))
    assert any(prods.values()), "no product relation"
    compo = [-1] * n
    nc = 0
    for i in range(n):
        if compo[i] < 0:
            compo[i] = nc
            todo = [i]
            while todo:
                x = todo.pop()
                for A in (B0, B1, Binf):
                    if compo[A[x]] < 0:
                        compo[A[x]] = nc
                        todo.append(A[x])
            nc += 1
    mem = defaultdict(list)
    for i, c in enumerate(compo):
        mem[c].append(i)

    def cycles_on(A, M):
        seen, k = set(), 0
        for x in M:
            if x not in seen:
                k += 1
                while x not in seen:
                    seen.add(x)
                    x = A[x]
        return k
    dg = {}
    for c, M in mem.items():
        m = len(M)
        ram = sum(m - cycles_on(A, M) for A in (B0, B1, Binf))
        g2 = ram - 2 * m + 2
        assert g2 % 2 == 0 and g2 >= 0
        dg[c] = (m, g2 // 2)
    per = defaultdict(Counter)
    seen = set()
    for i in range(n):
        if i in seen:
            continue
        w, y = 0, i
        while y not in seen:
            seen.add(y)
            y = Binf[y]
            w += 1
        t = Ni[i]
        if cyc_type(comp(t[2], t[3])) != Tx or not is_transitive((t[0], t[1])):
            continue
        k = dform.get(bfs_canon((t[0], t[1])))
        if k is None:
            continue
        per[k][dg[compo[i]] + (w,)] += 1
    return {k: sorted(v.items()) for k, v in per.items()}, n


def stored_configs(r):
    """[(point, parts, T4 string)] in the order of the stored signature, and per-dessin values."""
    sigs = [json.loads(s) for s in r["dessin_sig"]]
    keys = [tuple(json.dumps(x[:3]) for x in s) for s in sigs]
    assert len(set(keys)) == 1
    confs = [tuple(x[:3]) for x in sigs[0]]
    vals = [[x[3] for x in s] for s in sigs]
    return confs, vals


def cost(dessins, point, parts):
    rot = rotate(dessins[0], point)
    d = len(rot[0])
    c3 = tuple(sorted(parts, reverse=True)) + (1,) * (d - sum(parts))
    return len(of_type(d, cyc_type(rot[0]))) * len(of_type(d, c3)), c3


def main():
    scan = {x["name"]: x for x in json.load(open(os.path.join(DATA, "scan_uncomputed.json")))}
    stored = {}
    for f in sorted(os.listdir(os.path.join(DATA, "hurwitz_lb"))):
        for r in json.load(open(os.path.join(DATA, "hurwitz_lb", f))):
            stored[r["name"]] = r
    names = sys.argv[1:] or sorted(n for n, r in stored.items() if r["hurwitz_classes"] > 1)
    out = {}
    for name in names:
        r = stored[name]
        old = scan[name]["signatures"]
        confs, vals = stored_configs(r)
        target = len({json.dumps([o, v]) for o, v in zip(old, vals)})
        if target <= scan[name]["lower_bound"]:
            continue
        dessins = passport_triples(name)
        assert len(dessins) == r["size"] == len(vals)
        # greedy choice of cheap configurations reaching the bound
        order = sorted(range(len(confs)), key=lambda j: cost(dessins, confs[j][0], confs[j][1])[0])
        chosen, cur = [], len({json.dumps(o) for o in old})
        for j in order:
            if cur >= target:
                break
            trial = chosen + [j]
            v = len({json.dumps([o, [vals[k][i] for i in trial]]) for k, o in enumerate(old)})
            if v > cur:
                chosen, cur = trial, v
        assert cur == target
        rec = dict(passport=name, size=r["size"], old_bound=scan[name]["lower_bound"], new_bound=target, configs=[])
        ok = True
        for j in chosen:
            point, parts, T4s = confs[j]
            cst, c3 = cost(dessins, point, parts)
            if cst > MAXCOST:
                rec["configs"].append(dict(config=[point, parts, T4s], skipped_cost=cst))
                ok = False
                continue
            T4 = tuple(json.loads(T4s.replace("(", "[").replace(")", "]").replace(",]", "]")))
            mine, n = config(dessins, point, c3, T4)
            want = {k: [[list(a), b] for a, b in vals[k][j]] for k in range(len(dessins)) if vals[k][j]}
            got = {k: [[list(a), b] for a, b in v] for k, v in mine.items()}
            agree = got == want
            ok &= agree
            rec["configs"].append(dict(config=[point, parts, T4s], nielsen=n, agree=agree))
            print(name, point, parts, T4s, "|Ni| =", n, "agree" if agree else "DISAGREE", flush=True)
        rec["verified"] = ok
        out[name] = rec
        print("==", name, "bound", rec["old_bound"], "->", target, "VERIFIED" if ok else "not verified", flush=True)
        json.dump(out, open(os.path.join(DATA, "hurwitz_lb_verify.json"), "w"), indent=1)
    print("verified:", sum(r["verified"] for r in out.values()), "of", len(out))


if __name__ == "__main__":
    main()
