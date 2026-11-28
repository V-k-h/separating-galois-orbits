"""Test Corollary cor:minsigma on the reduction census (python3 minsigma_test.py).

For a passport with p dividing |G| exactly once and no cycle length, and d < 2p (so a generator of a
p-Sylow subgroup I is a single p-cycle), the invariant of the primitive tail at x satisfies
    (p - 1) sigma_x >= b + q - 1,
where O is a union of cycles of sigma_x with |O| >= p (it contains supp(I)), b is the number of those
cycles and q >= 1 if |O| > p (the letters of O outside supp(I) form at least one J-orbit), q = 0 if
|O| = p.  If the three minima sum to more than 1, no bad reduction is possible, so every dessin of the
passport has potentially good reduction at every prime above p.  We check this against the census.
"""
import itertools
import json
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def min_sigma(parts, p):
    best = None
    idx = range(len(parts))
    for r in range(1, len(parts) + 1):
        for sub in itertools.combinations(idx, r):
            n = sum(parts[i] for i in sub)
            if n < p:
                continue
            q = 0 if n == p else 1
            val = Fraction(len(sub) + q - 1, p - 1)
            if best is None or val < best:
                best = val
    return best


def main():
    data = json.load(open(os.path.join(HERE, "..", "data", "reduction_census.json")))
    pairs = allgood = predicted = violations = 0
    for e in data:
        d = int(e["name"].split("T")[0])
        parts = [[int(c) for c in part] for part in e["name"].split("-")[2:5]]
        maps = [m for m in e["maps"] if "primes" in m and "error" not in m]
        if not maps:
            continue
        for p in e["tame_primes"]:
            if vp(e["group_order"], p) != 1 or d >= 2 * p:
                continue
            pairs += 1
            ag = all(P["good"] for m in maps for P in m["primes"][str(p)])
            allgood += ag
            if sum(min_sigma(pt, p) for pt in parts) > 1:
                predicted += 1
                if not ag:
                    violations += 1
                    print("VIOLATION", e["name"], p)
    print("pairs (passport with computed orbits, tame p || |G|, d < 2p):", pairs)
    print("pairs in which every dessin has good reduction:", allgood)
    print("pairs where cor:minsigma predicts good reduction everywhere:", predicted, "| violations:", violations)


if __name__ == "__main__":
    main()
