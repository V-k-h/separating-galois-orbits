"""Evaluate the Belyi-extending map library on the unexplained passports (sage -python).

usage: sage -python sweep.py SHARD NSHARDS     -> data/sweep_SHARD.json
       sage -python sweep.py merge NSHARDS     -> data/sweep.json + summary

For every unexplained passport (census.json) and every library map phi, compute the
fingerprint (|Mon(phi o beta)|, number of blocks containing a point) for one dessin per
Galois orbit.  Maps whose fingerprints separate orbits that the census battery did not
separate are re-checked on a second dessin of each orbit (constancy) and, for A_d/S_d
monodromy, the pullback E predicted by the pullback theorem is extracted.
"""
import json
import os
import sys
from math import factorial

from belyidb import load
from census import convert, quotient_index
from invariants import form
from monodromy import compose
from perm import cycle_type, s_inf

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def fingerprint(gens):
    from sage.all import libgap
    G = libgap.Group([libgap.PermList([v + 1 for v in g]) for g in gens])
    return (int(G.Size()), int(len(G.AllBlocks())))


def refine(partition, sigs):
    """Common refinement of a partition of orbit indices and a signature list."""
    out = []
    for cls in partition:
        groups = {}
        for i in cls:
            groups.setdefault(repr(sigs[i]), []).append(i)
        out.extend(sorted(groups.values()))
    return sorted(out)


def shard(k, n):
    lib = json.load(open(os.path.join(DATA, "map_library.json")))
    recs_lib = [[(tuple(p), [list(w) for w in ws]) for p, ws in m["recursion"]] for m in lib]
    census = json.load(open(os.path.join(DATA, "census.json")))
    targets = [r for r in census if not r["combos"]["all"]["explained"]][k::n]
    db = {r["name"]: r for r in load()}
    out = []
    for r in targets:
        orbits = db[r["name"]]["orbits"]
        reps = [convert(o[0]) for o in orbits]
        part0 = r["combos"]["all"]["partition"]
        separating = []
        part = part0
        for mi, rec in enumerate(recs_lib):
            fps = [fingerprint(compose(rec, *D)) for D in reps]
            new = refine(part0, fps)
            if len(new) > len(part0):
                # constancy check on a second member of each orbit
                ok = True
                for oi, o in enumerate(orbits):
                    if len(o) > 1:
                        ok &= fingerprint(compose(rec, *convert(o[1]))) == fps[oi]
                separating.append(dict(map=mi, source=lib[mi]["source"], points=lib[mi]["points"],
                                       phi=lib[mi]["phi"], degree=lib[mi]["degree"], partition=new,
                                       fingerprints=fps, constant_on_orbits=ok))
                part = refine(part, fps)
        out.append(dict(name=r["name"], orbit_sizes=r["orbit_sizes"], partition_before=part0,
                        partition_after=part, explained_after=len(part) == len(orbits),
                        separating=separating))
        print(f"{r['name']:40s} {part0} -> {part}  ({len(separating)} separating maps)", flush=True)
    json.dump(out, open(os.path.join(DATA, f"sweep_{k}.json"), "w"), indent=1, default=int)


def merge(n):
    out = []
    for k in range(n):
        out.extend(json.load(open(os.path.join(DATA, f"sweep_{k}.json"))))
    out.sort(key=lambda r: r["name"])
    json.dump(out, open(os.path.join(DATA, "sweep.json"), "w"), indent=1, default=int)
    newly = [r for r in out if len(r["partition_after"]) > len(r["partition_before"])]
    print(len(out), "unexplained passports swept;", len(newly), "refined;",
          sum(r["explained_after"] for r in out), "now fully explained")
    for r in newly:
        print(" ", r["name"], r["partition_before"], "->", r["partition_after"],
              "constant:", all(s["constant_on_orbits"] for s in r["separating"]))


if __name__ == "__main__":
    if sys.argv[1] == "merge":
        merge(int(sys.argv[2]))
    else:
        shard(int(sys.argv[1]), int(sys.argv[2]))
