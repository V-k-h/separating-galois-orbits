"""Finite enumeration of possible pullback structures D = psi^* E (sage -python).

Setting.  D is a genus-0 dessin of degree d with local orders m_b = ord(sigma_b),
b in B = {0, 1, oo}.  Suppose D = psi^* E with psi : P^1 -> P^1 of degree k >= 2 and E a
degree-d cover with r branch points z_j of local orders n_j.  Orbifold Riemann-Hurwitz
gives the exact identity
    chi(O_D) - k chi(O_E) = - sum_{s over Br E} delta_s - sum_{s not over Br E} (e_s - 1),
with delta_s >= 0 and delta_s = 0 iff psi is "honest" at s.  For killed points s (not in
B) delta_s = e_s/n_j - 1 is a non-negative INTEGER; for s in B,
delta_s = (e_s - gcd(e_s, n_j))/n_j.  Since |chi(O_D)| < 1, every killed point is honest,
psi is unramified outside psi^-1(Br E), E has r in {3, 4} branch points, and
k |chi(O_E)| <= |chi(O_D)|.  So the possible (r, n, k, psi-ramification) are FINITE.

For each candidate we also require: n_j is the order of an element of S_d; there are
cycle types tau_j in S_d of order n_j with tau_j^{e_b} of the cycle type of sigma_b for
the B-points over z_j; and E has genus 0 (it is dominated by X = P^1).
Candidates with psi Galois of degree 2 (or cyclic of degree 3 totally ramified at two
points) are Mobius symmetries; they are reported separately.
"""
import json
import os
import sys
from fractions import Fraction
from itertools import product
from math import gcd, lcm

HERE = os.path.dirname(os.path.abspath(__file__))


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def power_type(lam, e):
    out = []
    for l in lam:
        g = gcd(l, e)
        out += [l // g] * g
    return tuple(sorted(out, reverse=True))


def lcm_list(xs):
    r = 1
    for x in xs:
        r = lcm(r, x)
    return r


def candidates(d, lams, gD=0):
    """lams = (lambda_0, lambda_1, lambda_oo) cycle types of D; gD = genus of D.

    The deficit identity is an identity between the BASE orbifolds (both P^1), so it
    holds for any gD.  The genus enters only through Riemann-Hurwitz for the degree-k
    map X_D -> X_E of covering curves: 2 gD - 2 >= k (2 gE - 2)  (gE = 0 if gD = 0)."""
    m = [lcm_list(l) for l in lams]
    chiD = Fraction(1, m[0]) + Fraction(1, m[1]) + Fraction(1, m[2]) - 1
    assert chiD < 0
    parts_d = list(partitions(d))
    orders = sorted({lcm_list(p) for p in parts_d if lcm_list(p) >= 2})
    by_order = {n: [p for p in parts_d if lcm_list(p) == n] for n in orders}
    found = []
    for r in (3, 4):
        for n in product(orders, repeat=r):
            if list(n) != sorted(n):
                continue                      # E's branch points unordered
            chiE = 2 - sum(1 - Fraction(1, x) for x in n)
            if chiE >= 0:
                continue
            kmax = int(-chiD / -chiE)
            for k in range(2, kmax + 1):
                # assign each b in B to a branch point index j and a ramification e_b
                for assign in product(range(r), repeat=3):
                    for es in product(range(1, k + 1), repeat=3):
                        ok = True
                        for b in range(3):
                            nj = n[assign[b]]
                            if nj // gcd(nj, es[b]) != m[b]:
                                ok = False
                                break
                        if not ok:
                            continue
                        npts = 0
                        ram = []
                        for j in range(r):
                            eB = [es[b] for b in range(3) if assign[b] == j]
                            rest = k - sum(eB)
                            if rest < 0 or rest % n[j]:
                                ok = False
                                break
                            a = rest // n[j]
                            npts += a + len(eB)
                            ram.append(tuple(sorted(eB + [n[j]] * a, reverse=True)))
                        if not ok or npts != (r - 2) * k + 2:
                            continue
                        # deficit identity (sanity)
                        deficit = sum(Fraction(es[b] - gcd(es[b], n[assign[b]]), n[assign[b]]) for b in range(3))
                        if deficit != -chiD + k * chiE:
                            continue
                        # E cycle types: tau_j of order n_j with tau_j^{e_b} ~ lambda_b, genus(E) = 0
                        choices = []
                        for j in range(r):
                            opts = [p for p in by_order[n[j]]
                                    if all(power_type(p, es[b]) == tuple(sorted(lams[b], reverse=True))
                                           for b in range(3) if assign[b] == j)]
                            choices.append(opts)
                        if any(not c for c in choices):
                            continue
                        Etypes, gEs = [], set()
                        for ts in product(*choices):
                            excess = sum(d - len(t) for t in ts) - (2 * d - 2)
                            if excess < 0 or excess % 2:
                                continue
                            gE = excess // 2
                            if 2 * gD - 2 < k * (2 * gE - 2):
                                continue
                            Etypes.append(ts)
                            gEs.add(gE)
                        if not Etypes:
                            continue
                        mobius = (k == 2) or (k == 3 and sorted(ram)[-2:] == [(3,), (3,)] and r == 3)
                        found.append(dict(r=r, n=n, k=k, assign=assign, e=es, psi_ramification=ram,
                                          deficit=str(deficit), E_types=[list(map(list, t)) for t in Etypes[:6]],
                                          n_E_types=len(Etypes), E_genera=sorted(gEs), mobius_type=mobius))
    # deduplicate
    seen, out = set(), []
    for c in found:
        key = (c["r"], c["n"], c["k"], tuple(sorted(zip(c["assign"], c["e"]))), tuple(sorted(c["psi_ramification"])))
        if key not in seen:
            seen.add(key)
            out.append(c)
    return out, chiD


GENUS1_TARGETS = ["7T6-[7,4,4]-7-421-421-g1", "7T6-[7,4,5]-7-421-511-g1", "7T6-[7,4,6]-7-421-322-g1",
                  "7T6-[7,5,3]-7-511-331-g1", "7T6-[7,5,5]-7-511-511-g1", "7T6-[7,5,6]-7-511-322-g1",
                  "7T7-[10,10,3]-52-52-331-g1", "7T7-[12,12,3]-43-43-331-g1", "7T7-[5,12,12]-511-43-43-g1",
                  "7T7-[6,6,5]-61-61-511-g1", "7T7-[7,4,10]-7-4111-52-g1", "8T49-[6,6,3]-62-62-3311-g1",
                  "8T50-[8,4,4]-8-41111-44-g1", "8T50-[8,4,6]-8-41111-62-g1",
                  "7T6-[7,7,3]-7-7-331-g2", "7T6-[7,7,6]-7-7-322-g2", "7T7-[7,12,12]-7-43-43-g2",
                  # explained ones, as controls
                  "7T7-[10,10,5]-52-52-511-g1", "8T48-[7,7,3]-71-71-3311-g1"]

TARGETS = ["7T6-[5,4,6]-511-421-322-g0", "8T50-[10,10,3]-521-521-3311-g0", "8T50-[12,12,3]-431-431-3311-g0",
           "9T33-[10,10,4]-522-522-42111-g0", "9T34-[10,12,6]-5211-432-3222-g0", "9T34-[14,12,2]-72-432-222111-g0",
           "9T34-[14,3,6]-72-33111-3222-g0", "9T34-[15,20,2]-531-54-222111-g0", "9T34-[20,4,6]-54-42111-3222-g0",
           "9T34-[7,14,4]-711-72-411111-g0", "9T34-[8,3,6]-81-3111111-63-g0",
           # controls: passports where W5 pullbacks were found
           "9T34-[7,14,2]-711-72-222111-g0", "9T34-[20,10,2]-54-522-222111-g0", "9T33-[15,15,2]-531-531-22221-g0"]


def lams_of(name):
    _, _, a, b, c, _ = name.split("-")
    return [tuple(int(x) for x in a), tuple(int(x) for x in b), tuple(int(x) for x in c)]


if __name__ == "__main__":
    higher = sys.argv[1:2] == ["higher"]
    names = GENUS1_TARGETS if higher else (sys.argv[1:] or TARGETS)
    res = {}
    for name in names:
        d = int(name.split("T")[0])
        gD = int(name.rsplit("-g", 1)[1])
        cands, chiD = candidates(d, lams_of(name), gD)
        res[name] = dict(chi_D=str(chiD), genus=gD, candidates=cands)
        nm = [c for c in cands if not c["mobius_type"]]
        print(f"{name:38s} |chi_D| = {float(-chiD):.4f}: {len(cands)} candidates "
              f"({len(cands) - len(nm)} Mobius-type, {len(nm)} non-Mobius)")
        for c in nm[:6]:
            print(f"     r={c['r']} n={c['n']} k={c['k']} B->z{c['assign']} e={c['e']} psi ram {c['psi_ramification']}"
                  f" deficit {c['deficit']} E types e.g. {c['E_types'][:2]}")
    out = "pullback_candidates_higher_genus.json" if higher else "pullback_candidates.json"
    json.dump(res, open(os.path.join(HERE, "..", "data", out), "w"), indent=1)
