"""Isogeny factorisations of genus-one dessins (sage -python genus_one.py).

For every genus-one BelyiDB passport with Galois orbit data (bad passports excluded)
and every dessin D in it, list the block systems of Mon(D) whose intermediate cover
X -> Y is unramified (Proposition "cycle-count criterion": c(s_i) = m c(sbar_i) for
i = 0, 1, oo); then g(Y) = 1 and X -> Y is an isogeny of degree m after choosing
origins.  Each factorisation is labelled by the Galois orbit of the quotient dessin
(Y, gamma) in BelyiDB.  Output: data/genus_one.json and a printed summary.

Galois equivariance: tau(D)/tau(B) = tau(D/B), so the multiset
{(m, Galois orbit of D/B)} over unramified block systems B is a Galois invariant of D,
and the number N_D(m, O) of factorisations of degree m with quotient in orbit O is
constant on Galois orbits.  If the quotient orbit O has size not dividing |orbit(D)|,
the factorisations of D with quotient in O are permuted nontrivially by the
stabiliser of D (their fields of moduli strictly contain that of D).
"""
import json
import os
from collections import Counter, defaultdict

from belyidb import load
from census import convert, quotient_index
from invariants import block_systems, form
from perm import cycles, s_inf

HERE = os.path.dirname(os.path.abspath(__file__))


def unramified(D, size, Q):
    trip = (D[0], D[1], s_inf(*D))
    qtrip = (Q[0], Q[1], s_inf(*Q))
    return all(len(cycles(a)) == size * len(cycles(b)) for a, b in zip(trip, qtrip))


def main():
    recs = load()
    qidx = quotient_index(recs)
    orbit_size = {(r["name"], i): len(o) for r in recs if r["orbits"] for i, o in enumerate(r["orbits"])}
    rows = []
    for r in recs:
        if r["genus"] != 1 or not r["orbits"] or r["bad"]:
            continue
        for oi, orb in enumerate(r["orbits"]):
            sigs = []
            for t in orb:
                D = convert(t)
                facs = []
                for size, Q in block_systems(D):
                    if unramified(D, size, Q):
                        lab = qidx.get(form(Q))
                        facs.append((size, lab[0] if lab else "no-orbit-data:" + str(len(Q[0])),
                                     lab[1] if lab else None))
                sigs.append(tuple(sorted(facs, key=str)))
            constant = len(set(sigs)) == 1
            if sigs[0]:
                cnt = Counter(sigs[0])
                rows.append(dict(passport=r["name"], orbit=oi, orbit_size=len(orb), constant=constant,
                                 factorisations=[dict(m=m, quotient=q, quotient_orbit=qo, count=c,
                                                      quotient_orbit_size=orbit_size.get((q, qo)),
                                                      permuted=(orbit_size.get((q, qo)) is not None
                                                                and len(orb) % orbit_size[(q, qo)] != 0))
                                                 for (m, q, qo), c in sorted(cnt.items(), key=str)]))
    json.dump(rows, open(os.path.join(HERE, "..", "data", "genus_one.json"), "w"), indent=1)
    return rows


if __name__ == "__main__":
    rows = main()
    print(len(rows), "genus-one Galois orbits with at least one isogeny factorisation")
    print("non-constant on an orbit (would falsify equivariance):", sum(not r["constant"] for r in rows))
    degs = Counter(f["m"] for r in rows for f in r["factorisations"])
    print("isogeny degrees:", dict(degs))
    multi = [r for r in rows if sum(f["count"] for f in r["factorisations"]) > 1]
    print(len(multi), "orbits whose dessins have >= 2 isogeny factorisations")
    for r in rows:
        tag = " PERMUTED" if any(f["permuted"] for f in r["factorisations"]) else ""
        fs = "; ".join(f"m={f['m']} x{f['count']} -> {f['quotient']}[{f['quotient_orbit']}] (|O|={f['quotient_orbit_size']})"
                       for f in r["factorisations"])
        print(f"{r['passport']:38s} orbit {r['orbit']} |O|={r['orbit_size']:<3d} {fs}{tag}")
