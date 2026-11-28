"""Ellenberg's symplectic invariant on every genus-0 split passport, exactly, via middle
convolution computed over GF(p) (no lattice choice), i.e. the monodromy of H^1(C_t, F_p)
for the family y^2 = Q(x)(beta(x) - t), (sage -python mc_census.py [maxdeg]).  Writes data/mc_census.json.

For every dessin (all members of every orbit) and every canonical point: the mod-3 image
order.  For one representative per orbit additionally p = 5, 7 when 2g <= 6.  Reports
the partition of orbits induced by these invariants, constancy on orbits (a Galois
invariant must be constant), and refinements of the census battery.
"""
import json
import os
import sys
import time

from belyidb import load
from census import convert
from middle_convolution import canonical_cells, mc_image_field
from braid_invariant import sp_order
from sweep import refine

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def main(maxdeg=9, shard=0, nshards=1):
    db = {r["name"]: r for r in load()}
    census = {r["name"]: r for r in json.load(open(os.path.join(DATA, "census.json")))}
    names = sorted((n for n, r in census.items() if r["genus"] == 0 and r["degree"] <= maxdeg),
                   key=lambda n: (census[n]["degree"], n))[shard::nshards]
    results = []
    t0 = time.time()
    for name in names:
        orbits = [[convert(t) for t in o] for o in db[name]["orbits"]]
        per_orbit, constant = [], True
        for oi, orb in enumerate(orbits):
            sigs = []
            for di, D in enumerate(orb):
                sig = []
                for pi, (lab, P0) in enumerate(sorted(canonical_cells(*D), key=lambda x: x[0])):
                    primes = [3]
                    if di == 0 and pi == 0 and len(D[0]) <= 8:
                        primes += [5, 7]
                    dim, ords = None, {}
                    for p in primes:
                        dim, o, _ = mc_image_field(D[0], D[1], P0, p)
                        ords[p] = o
                    sig.append((lab, dim, ords))
                sigs.append(sig)
            # constancy on the orbit, on the mod-3 data available for every member
            m3 = [tuple((lab, ords[3]) for lab, _, ords in s) for s in sigs]
            constant &= len(set(m3)) == 1
            per_orbit.append(sigs[0])
        common = set.intersection(*[{(lab, p) for lab, _, ords in s for p in ords} for s in per_orbit])
        key = [repr(sorted(((lab, p), ords[p]) for lab, _, ords in s for p in ords if (lab, p) in common))
               for s in per_orbit]
        part_mc = refine([list(range(len(orbits)))], key)
        base = census[name]["combos"]["all"]["partition"]
        comb = refine(base, key)
        rec = dict(name=name, orbit_sizes=[len(o) for o in orbits], constant_on_orbits=constant,
                   partition_battery=base, partition_mc=part_mc, partition_combined=comb,
                   newly_separated=len(comb) > len(base),
                   per_orbit=[[dict(point=lab, dim=dim, orders={str(k): v for k, v in ords.items()})
                               for lab, dim, ords in s] for s in per_orbit])
        results.append(rec)
        nonfull = any(any(o != sp_order(dim // 2, p) for p, o in ords.items())
                      for s in per_orbit for _, dim, ords in s)
        print(f"[{time.time()-t0:6.0f}s] {name:40s} battery {base} mc {part_mc} combined {comb}"
              f"{' NEW' if rec['newly_separated'] else ''}{'' if constant else ' NONCONSTANT'}"
              f"{' (non-full image)' if nonfull else ''}", flush=True)
    json.dump(results, open(os.path.join(DATA, f"mc_census_{shard}.json"), "w"), indent=1)


if __name__ == "__main__":
    a = [int(x) for x in sys.argv[1:]] + [9, 0, 1][len(sys.argv) - 1:]
    main(*a[:3])
