"""Hurwitz-curve lower bounds for BelyiDB passports without Belyi maps (Section sec:hurwitz).

    sage -python hurwitz_lowerbound.py SHARD NSHARDS        # one shard of the candidate passports
    sage -python hurwitz_lowerbound.py merge NSHARDS        # combine with data/scan_uncomputed.json
    sage -python hurwitz_lowerbound.py test NAME            # one passport, verbose

For a passport (dessins = its permutation triples, from the BelyiDBPassport block) and a split of one branch
point sigma_x = g_lambda g' with g_lambda in the S_d-class c3, we take the Nielsen class of 4-tuples with the
prescribed S_d-classes, product 1 and TRANSITIVE generated group, modulo S_d-conjugation.  This is a Galois-stable
moduli problem (rational classes; Galois conjugation preserves transitivity), so its Hurwitz curve over the
lambda-line is defined over Q and the invariant of Section 10.1 (multiset of (component degree, genus, cusp width)
over the cusps that coalesce to D) is a Galois invariant of D.  Distinct values of the combined signature (the
invariants of scan_uncomputed.py together with all Hurwitz invariants) cannot be Galois conjugate, so their number
is a lower bound for the number of Galois orbits.  Large configurations are skipped (caps below).
"""
import json
import os
import sys
import time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from perm import mul, inv                                   # noqa: E402
from hurwitz_coalesce import Canon, Q, Qinv, ctype         # noqa: E402
from invariants import form                                 # noqa: E402
from scan_uncomputed import passport_triples                # noqa: E402
import itertools                                            # noqa: E402

DATA = os.path.join(HERE, "..", "data")
SPLITS = [(4,), (3,), (2, 2), (3, 2), (5,)]
CAP_PAIRS = 2.5e7          # |C1| * |C3| enumerated per configuration
CAP_NI = 150000            # Nielsen class size per C4 type

_TYPES = {}


def perms_of_type(d, t):
    if d not in _TYPES:
        byt = defaultdict(list)
        for p in itertools.permutations(range(d)):
            byt[ctype(p)].append(p)
        _TYPES[d] = byt
    return _TYPES[d].get(t, [])


def transitive(gens, d):
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for g in gens:
            y = g[x]
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return len(seen) == d


def run_config(dessins, d, split_point, c3, verbose=False):
    """Per-dessin invariants for one split; None if over the caps."""
    rot = []
    for (a, b) in dessins:
        c = inv(mul(a, b))
        if split_point == "0":
            a, b = b, c
        elif split_point == "1":
            a, b = c, a
        rot.append((a, b))
    s0, s1 = rot[0]
    T1, Tinf = ctype(s1), ctype(inv(mul(s0, s1)))
    forms = {form(t): k for k, t in enumerate(rot)}
    C3 = perms_of_type(d, c3)
    C1 = perms_of_type(d, T1)
    if not C3 or len(C1) * len(C3) > CAP_PAIRS:
        return None
    rep = s0
    canon = Canon(rep)
    relevant = set()
    for g1 in C1:
        h = inv(mul(rep, g1))
        if ctype(h) != Tinf:
            continue
        for gl in C3:
            relevant.add(ctype(mul(inv(gl), h)))
    tuples = {T: set() for T in relevant}
    for g1 in C1:
        h = inv(mul(rep, g1))
        for gl in C3:
            ginf = mul(inv(gl), h)
            T = ctype(ginf)
            if T in tuples:
                tuples[T].add(canon((rep, g1, gl, ginf)))
    result = {}
    for T4 in sorted(tuples):
        Ni = [t for t in tuples[T4] if transitive(t, d)]
        if not Ni or not any(ctype(mul(t[2], t[3])) == Tinf for t in Ni):
            continue
        if len(Ni) > CAP_NI:
            return None
        idx = {t: i for i, t in enumerate(Ni)}

        def act(f):
            return [idx[canon(f(t))] for t in Ni]
        Ainf = act(lambda t: Q(Q(t, 2), 2))
        A1 = act(lambda t: Q(Q(t, 1), 1))
        A0 = act(lambda t: Q(Q(Q(Qinv(t, 1), 0), 0), 1))
        comp = [-1] * len(Ni)
        nc = 0
        for i in range(len(Ni)):
            if comp[i] >= 0:
                continue
            todo = [i]
            comp[i] = nc
            while todo:
                x = todo.pop()
                for A in (Ainf, A1, A0):
                    y = A[x]
                    if comp[y] < 0:
                        comp[y] = nc
                        todo.append(y)
            nc += 1
        members = defaultdict(list)
        for i, c in enumerate(comp):
            members[c].append(i)

        def ncyc(A, mem):
            seen, n = set(), 0
            for x in mem:
                if x not in seen:
                    n += 1
                    y = x
                    while y not in seen:
                        seen.add(y)
                        y = A[y]
            return n
        ctyp = {}
        for c, mem in members.items():
            n = len(mem)
            g = (3 * n - ncyc(A0, mem) - ncyc(A1, mem) - ncyc(Ainf, mem) - 2 * n + 2) // 2
            ctyp[c] = (n, g)
        per = defaultdict(Counter)
        seen = set()
        for i in range(len(Ni)):
            if i in seen:
                continue
            orb, y = [], i
            while y not in seen:
                seen.add(y)
                orb.append(y)
                y = Ainf[y]
            t = Ni[i]
            if ctype(mul(t[2], t[3])) != Tinf or not transitive((t[0], t[1]), d):
                continue
            k = forms.get(form((t[0], t[1])))
            if k is None:
                continue
            per[k][ctyp[comp[i]] + (len(orb),)] += 1
        result[str(T4)] = {k: sorted(v.items()) for k, v in per.items()}
        if verbose:
            print("   C4=%s |Ni|=%d components=%s" % (T4, len(Ni), sorted(Counter(ctyp.values()).items())), flush=True)
    return result


def passport(name, verbose=False):
    t0 = time.time()
    dessins = passport_triples(name)
    d = len(dessins[0][0])
    sig = [[] for _ in dessins]
    done, skipped = [], []
    for sp in ("oo", "0", "1"):
        for parts in SPLITS:
            if sum(parts) > d:
                continue
            c3 = tuple(sorted(parts, reverse=True)) + (1,) * (d - sum(parts))
            r = run_config(dessins, d, sp, c3, verbose)
            if r is None:
                skipped.append((sp, parts))
                continue
            done.append((sp, parts))
            for T4, per in r.items():
                for k in range(len(dessins)):
                    sig[k].append((sp, parts, T4, tuple(per.get(k, []))))
            nd = len({json.dumps(s, sort_keys=True, default=str) for s in sig})
            if verbose:
                print(" split %s c3 %s: distinct values %d" % (sp, parts, nd), flush=True)
            if nd == len(dessins):
                break
        else:
            continue
        break
    vals = [json.dumps(s, sort_keys=True, default=str) for s in sig]
    return dict(name=name, size=len(dessins), hurwitz_classes=len(set(vals)), done=done, skipped=skipped,
                seconds=round(time.time() - t0, 1), dessin_sig=vals)


def candidates():
    d = json.load(open(os.path.join(DATA, "scan_uncomputed.json")))
    c = [x for x in d if x["size"] >= 2 and x["lower_bound"] < x["size"]]
    c.sort(key=lambda x: (x["degree"], x["size"]))
    return c


def main():
    if sys.argv[1] == "test":
        r = passport(sys.argv[2], verbose=True)
        print({k: v for k, v in r.items() if k != "dessin_sig"})
        return
    if sys.argv[1] == "merge":
        n = int(sys.argv[2])
        scan = {x["name"]: x for x in json.load(open(os.path.join(DATA, "scan_uncomputed.json")))}
        out, raised = [], 0
        for s in range(n):
            f = os.path.join(DATA, "hurwitz_lb", "shard_%d.json" % s)
            if not os.path.exists(f):
                print("missing shard", s)
                continue
            for r in json.load(open(f)):
                old = scan[r["name"]]
                comb = {json.dumps([o, h]) for o, h in zip(old["signatures"], r["dessin_sig"])}
                r["lower_bound_old"] = old["lower_bound"]
                r["lower_bound_new"] = len(comb)
                raised += r["lower_bound_new"] > old["lower_bound"]
                out.append({k: v for k, v in r.items() if k != "dessin_sig"})
        json.dump(out, open(os.path.join(DATA, "hurwitz_lowerbound.json"), "w"), indent=1)
        print("passports:", len(out), "bound raised:", raised,
              "now >= 2:", sum(1 for r in out if r["lower_bound_new"] >= 2),
              "previously >= 2:", sum(1 for r in out if r["lower_bound_old"] >= 2))
        return
    shard, n = int(sys.argv[1]), int(sys.argv[2])
    cand = candidates()
    mine = cand[shard::n]
    os.makedirs(os.path.join(DATA, "hurwitz_lb"), exist_ok=True)
    res = []
    for x in mine:
        r = passport(x["name"])
        res.append(r)
        print(r["name"], r["size"], "classes", r["hurwitz_classes"], "done", len(r["done"]), "skipped", len(r["skipped"]),
              r["seconds"], "s", flush=True)
        json.dump(res, open(os.path.join(DATA, "hurwitz_lb", "shard_%d.json" % shard), "w"))


if __name__ == "__main__":
    main()
