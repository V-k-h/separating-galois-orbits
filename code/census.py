"""Census: which invariants separate the Galois orbits of every split BelyiDB passport?
Run with `sage -python census.py`.  Writes data/census.json.

For each passport with >= 2 Galois orbits (excluding the 17 flagged by the database
authors as having bad orbit data) and each invariant family we record
  * whether the invariant is constant on every database orbit (falsification test:
    a genuine Galois invariant must be), and
  * how many classes of orbits it separates.
A passport is "explained" by a family if the family's values are pairwise distinct
across its orbits.
"""
import json
import os
import sys
import time
from collections import Counter

from belyidb import load
from invariants import (WOOD_MAPS, aut, block_systems, form, is_real, mobius_stab,
                        refined_factory, wood)
from belyi_extending import MOBIUS
from perm import inv

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "data", "census.json")


def convert(t):
    """BelyiDB triple (1-based, s_inf s1 s0 = 1 in Magma's right action) -> our pair."""
    a, b, _ = (tuple(v - 1 for v in p) for p in t)
    return (inv(a), inv(b))


def quotient_index(recs):
    idx = {}
    for r in recs:
        if not r["orbits"]:
            continue
        for oi, orb in enumerate(r["orbits"]):
            for t in orb:
                idx[form(convert(t))] = (r["name"], oi, r["bad"])
    return idx


FAMILIES = {
    "R": ["refined"],
    "A": ["aut"],
    "M": ["mobius"],
    "C": ["cart"],
    "W": ["wood"],
    "B": ["blocks"],
}
COMBOS = {
    "R": "R", "A": "A", "M": "M", "C": "C", "W": "W", "B": "B",
    "RAM": "RAM", "RAMC": "RAMC", "RAMCB": "RAMCB", "all": "RAMCWB",
}


def main(limit=None):
    recs = load()
    qidx = quotient_index(recs)
    split = [r for r in recs if r["orbits"] and len(r["orbits"]) >= 2 and not r["bad"]]
    split.sort(key=lambda r: (r["degree"], r["name"]))
    results = []
    t0 = time.time()
    for r in split[:limit]:
        orbits = [[convert(t) for t in orb] for orb in r["orbits"]]
        dessins = [D for orb in orbits for D in orb]
        refined = refined_factory(dessins, r["group_order"])
        per_orbit = []
        for orb in orbits:
            vals = []
            for D in orb:
                W = wood(D)
                blocks = []
                for size, Q in block_systems(D):
                    lab = qidx.get(form(Q))
                    blocks.append((size, lab[0], lab[1]) if lab else (size, "no-orbit-data", len(Q[0])))
                v = dict(refined=refined(D), aut=aut(D), mobius=mobius_stab(D),
                         cart=tuple(W[("4z(1-z)", h)] for h in MOBIUS),
                         wood=tuple(sorted((k, val) for k, val in W.items())),
                         blocks=tuple(sorted(blocks, key=str)), real=is_real(D))
                vals.append(v)
            per_orbit.append(vals)
        fam = {}
        for key in ["refined", "aut", "mobius", "cart", "wood", "blocks"]:
            constant = all(len({repr(v[key]) for v in vals}) == 1 for vals in per_orbit)
            fam[key] = dict(constant=constant)
        # orbit-level value tuples for each combination of families
        letter = dict(R="refined", A="aut", M="mobius", C="cart", W="wood", B="blocks")
        combos = {}
        for name, letters in COMBOS.items():
            keys = [letter[c] for c in letters]
            sigs = [repr(tuple(vals[0][k] for k in keys)) for vals in per_orbit]
            combos[name] = dict(classes=len(set(sigs)), explained=len(set(sigs)) == len(orbits),
                                partition=[sorted(i for i, s in enumerate(sigs) if s == u) for u in dict.fromkeys(sigs)])
        res = dict(name=r["name"], degree=r["degree"], genus=r["genus"], group_order=r["group_order"],
                   orbit_sizes=[len(o) for o in orbits],
                   real_counts=[sum(v["real"] for v in vals) for vals in per_orbit],
                   aut=[vals[0]["aut"] for vals in per_orbit],
                   mobius=[list(vals[0]["mobius"]) for vals in per_orbit],
                   refined=[repr(vals[0]["refined"]) for vals in per_orbit],
                   cart_orders=[[c[0] for c in vals[0]["cart"]] for vals in per_orbit],
                   blocks=[repr(vals[0]["blocks"]) for vals in per_orbit],
                   wood_separating=sorted({f"{k[0]}o{k[1]}" for k in dict(per_orbit[0][0]["wood"])
                                           if len({repr(dict(vals[0]["wood"])[k]) for vals in per_orbit}) > 1}),
                   constant=fam, combos=combos)
        results.append(res)
        status = "explained" if combos["all"]["explained"] else f"UNEXPLAINED ({combos['all']['classes']}/{len(orbits)} classes)"
        nonconst = [k for k, v in fam.items() if not v["constant"]]
        print(f"[{time.time()-t0:6.1f}s] {r['name']:42s} g={r['genus']} |G|={r['group_order']:<7} orbits={res['orbit_sizes']} "
              f"{status}{'  NONCONSTANT:' + ','.join(nonconst) if nonconst else ''}", flush=True)
    json.dump(results, open(OUT, "w"), indent=1, default=str)
    return results


if __name__ == "__main__":
    lim = int(sys.argv[1]) if len(sys.argv) > 1 else None
    main(lim)
