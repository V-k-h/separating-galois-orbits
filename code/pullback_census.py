"""Driver for Theorem thm:enumeration(a)-(b) (sage -python pullback_census.py).

Runs pullback_candidates.candidates on every hyperbolic genus-0 passport of degree 5..9 in BelyiDB, classifies the
monodromy group (non-solvable and not A_5, where Lemma lem:deficit applies), and lists the passports with a
non-Moebius candidate.  A candidate is only a numerical possibility (ramification data of psi and E).  For each
non-Moebius candidate we test the map psi itself:
  * realisable: some tuple of permutations of degree k with the cycle types of the candidate's ramification
    profile has product 1 and is transitive (Riemann existence);
  * Galois: every such tuple generates a regular group (order k).  Then psi is Galois, its deck group preserves
    the branch set {0, 1, oo} of any D = psi^* E, and the pullback is a Moebius symmetry.
Writes data/pullback_census.json (and data/pullback_candidates_all_genus0.json, the summary per passport).
"""
import json
import os
import sys
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import libgap  # noqa: E402

from belyidb import load  # noqa: E402
from perm import canonical, cycle_type, from_cycles, inv, is_transitive, mul  # noqa: E402
from pullback_candidates import candidates, lams_of  # noqa: E402

DATA = os.path.join(HERE, "..", "data")
_BYT = {}


def of_type(k, t):
    if k not in _BYT:
        b = {}
        for p in permutations(range(k)):
            b.setdefault(tuple(cycle_type(p)), []).append(p)
        _BYT[k] = b
    return _BYT[k].get(tuple(sorted(t, reverse=True)), [])


def rep_of_type(k, t):
    cyc, s = [], 1
    for part in sorted(t, reverse=True):
        cyc.append(list(range(s, s + part)))
        s += part
    return from_cycles(cyc, k)


def realisations(k, profile):
    """All transitive tuples (up to conjugacy) with the given cycle types and product 1."""
    r = len(profile)
    g0 = rep_of_type(k, profile[0])
    out = set()
    if r == 3:
        for g1 in of_type(k, profile[1]):
            g2 = inv(mul(g0, g1))
            if tuple(cycle_type(g2)) == tuple(sorted(profile[2], reverse=True)) and is_transitive((g0, g1)):
                out.add(canonical((g0, g1))[0])
    else:
        assert r == 4
        for g1 in of_type(k, profile[1]):
            h = mul(g0, g1)
            for g2 in of_type(k, profile[2]):
                g3 = inv(mul(h, g2))
                if tuple(cycle_type(g3)) == tuple(sorted(profile[3], reverse=True)) and is_transitive((g0, g1, g2)):
                    out.add(canonical((g0, g1, g2))[0])
    return sorted(out)


def group_order(gens):
    return int(libgap.Group([libgap.PermList([v + 1 for v in g]) for g in gens]).Size())


def classify_group(name):
    d, k = name.split("-")[0].split("T")
    G = libgap.TransitiveGroup(int(d), int(k))
    nonsolv = not bool(G.IsSolvable())
    isA5 = int(G.Size()) == 60 and bool(G.IsSimple())
    return nonsolv, isA5


def main():
    recs = load()
    names = sorted({r["name"] for r in recs if r["genus"] == 0 and 5 <= r["degree"] <= 9})
    summary, rows = {}, []
    n_hyp = n_app = 0
    for name in names:
        lams = lams_of(name)
        from pullback_candidates import lcm_list
        m = [lcm_list(l) for l in lams]
        if sum(1 / x for x in m) >= 1:
            continue                                   # not hyperbolic
        n_hyp += 1
        nonsolv, isA5 = classify_group(name)
        applies = nonsolv and not isA5
        n_app += applies
        d = int(name.split("T")[0])
        cands, _ = candidates(d, lams, 0)
        nm = [c for c in cands if not c["mobius_type"]]
        summary[name] = dict(n_candidates=len(cands),
                             non_mobius=[[list(c["n"]), c["k"], [list(x) for x in c["psi_ramification"]], c["deficit"]]
                                         for c in nm])
        if not nm:
            continue
        tests = []
        for c in nm:
            R = realisations(c["k"], c["psi_ramification"])
            orders = sorted({group_order(t) for t in R})
            tests.append(dict(n=list(c["n"]), k=c["k"], profile=[list(x) for x in c["psi_ramification"]],
                              deficit=c["deficit"], realisations=len(R), group_orders=orders,
                              realisable=bool(R), galois=bool(R) and orders == [c["k"]]))
        live = [t for t in tests if t["realisable"] and not t["galois"]]
        rows.append(dict(passport=name, lemma_applies=applies, candidates=tests, open_candidates=len(live)))
        print(name, "applies" if applies else "excluded", [(t["k"], t["profile"], t["realisations"], t["group_orders"]) for t in tests],
              "-> live" if live else "-> none live", flush=True)
    app = [r for r in rows if r["lemma_applies"]]
    res = dict(hyperbolic=n_hyp, lemma_applies=n_app,
               with_non_mobius_candidate=len(app), with_live_candidate=sum(1 for r in app if r["open_candidates"]),
               other_with_candidate=len(rows) - len(app),
               other_with_live_candidate=sum(1 for r in rows if not r["lemma_applies"] and r["open_candidates"]),
               passports=rows)
    json.dump(res, open(os.path.join(DATA, "pullback_census.json"), "w"), indent=1)
    json.dump(summary, open(os.path.join(DATA, "pullback_candidates_all_genus0.json"), "w"), indent=1)
    print({k: v for k, v in res.items() if k != "passports"})


if __name__ == "__main__":
    main()
