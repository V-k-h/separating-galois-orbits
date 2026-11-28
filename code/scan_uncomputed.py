"""Lower bounds on Galois orbits for BelyiDB passports WITHOUT orbit data
(sage -python scan_uncomputed.py SHARD NSHARDS  /  merge NSHARDS).

For every passport whose Belyi maps were not computed, take all its dessins (the
BelyiDBPassport block: one permutation triple per dessin) and compute Galois invariants
that need only the permutation triple:
  * Mobius stabiliser (Prop. 2.6), |Aut|, rational refined passport (Prop. 2.7);
  * genus 0 only: Ellenberg's symplectic invariant mod 3 via middle convolution
    (Prop. 7.4) at one canonical point (and mod 5 when 2g <= 6).
The number of distinct invariant values is a lower bound for the number of Galois
orbits in the passport (distinct values cannot be Galois conjugate).
"""
import json
import os
import sys
import time

from belyidb import DB, _block, _triples, load
from census import convert
from invariants import aut, form, mobius_stab, refined_factory
from perm import cycle_type

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def passport_triples(name):
    d = name.split("T")[0]
    text = open(os.path.join(DB, d, name + ".m")).read()
    blk = _block(text, "BelyiDBPassport")
    parts = blk.split("[ PermutationGroup<")[1:]
    out = []
    for p in parts:
        out.extend(_triples(p))
    # deduplicate up to conjugacy
    seen, res = set(), []
    for t in out:
        D = convert(t)
        f = form(D)
        if f not in seen:
            seen.add(f)
            res.append(D)
    return res


def mc_signature(D, p_extra=True):
    from middle_convolution import canonical_cells, mc_image_field
    cells = sorted(canonical_cells(*D), key=lambda x: x[0])
    if not cells:
        return None
    lab, P0 = cells[0]
    dim, o3, _ = mc_image_field(D[0], D[1], P0, 3)
    sig = [lab, dim, o3]
    if p_extra and dim <= 6:
        sig.append(mc_image_field(D[0], D[1], P0, 5)[1])
    return tuple(sig)


def shard(k, n):
    recs = [r for r in load() if not r["orbits"]]
    recs.sort(key=lambda r: (r["genus"], r["degree"], r["name"]))
    out = []
    t0 = time.time()
    for r in recs[k::n]:
        try:
            dessins = passport_triples(r["name"])
        except Exception as err:
            out.append(dict(name=r["name"], error=str(err)))
            continue
        if not dessins:
            continue
        refined = refined_factory(dessins, r["group_order"]) if r["group_order"] else (lambda D: None)
        sigs = []
        for D in dessins:
            sig = dict(stab=mobius_stab(D), aut=aut(D), refined=repr(refined(D)))
            if r["genus"] == 0:
                sig["mc"] = mc_signature(D)
            sigs.append(sig)
        keys = {repr(sorted(s.items())) for s in sigs}
        classes_cls = {repr((s["stab"], s["aut"], s["refined"])) for s in sigs}
        rec = dict(name=r["name"], degree=r["degree"], genus=r["genus"], size=len(dessins),
                   group_order=r["group_order"], lower_bound=len(keys),
                   lower_bound_classical=len(classes_cls),
                   mc_nonfull=[s["mc"] for s in sigs if s.get("mc") and s["mc"][2] not in (9170703360, 131569513308979200, 51840)],
                   signatures=[repr(sorted(s.items())) for s in sigs])
        out.append(rec)
        print(f"[{time.time()-t0:6.0f}s] {r['name']:42s} size {len(dessins):3d} lower bound {rec['lower_bound']}"
              f" (classical {rec['lower_bound_classical']}){' MC-nonfull' if rec['mc_nonfull'] else ''}", flush=True)
    json.dump(out, open(os.path.join(DATA, f"scan_{k}.json"), "w"), indent=1, default=str)


def merge(n):
    out = []
    for k in range(n):
        out += json.load(open(os.path.join(DATA, f"scan_{k}.json")))
    out.sort(key=lambda r: r["name"])
    json.dump(out, open(os.path.join(DATA, "scan_uncomputed.json"), "w"), indent=1, default=str)
    ok = [r for r in out if "error" not in r]
    print(len(out), "passports;", len(out) - len(ok), "errors")
    print("passports with lower bound >= 2:", sum(r["lower_bound"] >= 2 for r in ok),
          "(classical only:", sum(r["lower_bound_classical"] >= 2 for r in ok), ")")
    print("lower bound raised by the MC invariant:",
          [r["name"] for r in ok if r["lower_bound"] > r["lower_bound_classical"]])
    print("passports with a non-full MC image:", [r["name"] for r in ok if r["mc_nonfull"]])


if __name__ == "__main__":
    if sys.argv[1] == "merge":
        merge(int(sys.argv[2]))
    else:
        shard(int(sys.argv[1]), int(sys.argv[2]))
