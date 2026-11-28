"""Analyse the self-twist samples (sage -python selftwist_analysis.py).

Reports sample sizes, distinct hits (canonical forms across shards), and tests the LOCAL
necessary condition for a self-twist by chi_{01} mod p: the characteristic polynomials of
rho(g0) and rho(g1) mod p are invariant under x -> -x.  Writes data/selftwist_summary.json.
"""
import glob
import json
import os
from collections import Counter, defaultdict

from invariants import form
from middle_convolution import canonical_cells
from symmetric_sampler import rho_mats

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def neg_symmetric(M):
    from sage.all import PolynomialRing
    f = M.charpoly()
    x = f.parent().gen()
    return f(-x) == (-1) ** f.degree() * f


def main():
    from sage.all import GF
    rows = []
    for fn in sorted(glob.glob(os.path.join(DATA, "selftwist_sample_*.json"))):
        rows += json.load(open(fn))
    uniq = {}
    for r in rows:
        D = (tuple(r["triple"][0]), tuple(r["triple"][1]))
        uniq.setdefault(form(D), (r, D))
    print(len(rows), "samples,", len(uniq), "distinct dessins")
    by = Counter((r["d"], r["symmetric"]) for r, _ in uniq.values())
    print("distinct by (degree, theta-symmetric):", sorted(by.items()))
    hits = defaultdict(list)
    for f, (r, D) in uniq.items():
        for p, tw in r["twists"].items():
            for name, v in tw.items():
                if v:
                    hits[(p, name)].append((r["d"], tuple(map(tuple, r["types"])), r["symmetric"]))
    for k, v in sorted(hits.items()):
        print("self-twist", k, ":", len(v), "distinct dessins;", Counter(x[1] for x in v))
    # local criterion on a subset: all symmetric distinct dessins of degree <= 10
    stats = Counter()
    examples = []
    for f, (r, D) in uniq.items():
        if not r["symmetric"] or r["d"] > 10:
            continue
        cells = sorted(canonical_cells(*D), key=lambda x: x[0])
        for p in (3, 5, 7):
            mats = rho_mats(D, cells[0][1], GF(p))
            loc = neg_symmetric(mats[0]) and neg_symmetric(mats[1])
            tw = r["twists"][str(p)]["01"]
            stats[(p, "local", loc, "twist", tw)] += 1
    for k, v in sorted(stats.items(), key=str):
        print(k, v)
    json.dump(dict(n_samples=len(rows), n_distinct=len(uniq), by_degree=sorted(map(list, by.items())),
                   hits={f"{p}:{n}": v for (p, n), v in hits.items()},
                   local_vs_twist={str(k): v for k, v in stats.items()}),
              open(os.path.join(DATA, "selftwist_summary.json"), "w"), indent=1, default=str)


if __name__ == "__main__":
    main()
