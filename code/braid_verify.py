"""Verification of the small mod-3 braid image in 8T50-4.3.1_4.3.1_3.3.1.1 (sage -python).

For EVERY complex embedding of EVERY stored map in the passport (hence every dessin of
every orbit), recompute the symplectic image mod p at one canonical point, with two
different projection directions; report order, structure and irreducibility mod 3.
"""
import json
import os
import sys

import numpy as np

import braid_invariant as bi
from belyidb import load
from belyidb_maps import embedded, numeric
from census import quotient_index
from invariants import form

HERE = os.path.dirname(os.path.abspath(__file__))


def image_group(mats, p):
    from sage.all import libgap
    one = libgap.GF(p).One()
    gens = [libgap([[int(x) % p for x in row] for row in M.tolist()]) * one for M in mats]
    return libgap.Group(gens)


def run(name, point_label, thetas=(0.3183098861837907, 1.1)):
    db = {r["name"]: r for r in load()}
    qidx = quotient_index(list(db.values()))
    out = []
    seen = set()
    for e in embedded(name, qidx):
        lab = e["orbit"]
        if not lab or lab[0] != name:
            continue
        key = form((e["s0"], e["s1"]))
        if key in seen:
            continue
        seen.add(key)
        pts = dict(bi.canonical_points(e["f"]))
        a = pts[point_label]
        fn = bi.normalise(e["f"], a)
        num, den = numeric(fn, e["emb"])
        r = bi.fibre(num, den, bi.B)
        s = float(np.median(np.abs(r)))
        num = np.array([c * s ** (len(num) - 1 - i) for i, c in enumerate(num)])
        den = np.array([c * s ** (len(den) - 1 - i) for i, c in enumerate(den)])
        sc = max(np.abs(num).max(), np.abs(den).max())
        num, den = num / sc, den / sc
        rec = dict(orbit=lab[1], dessin=len(seen), results={})
        for th in thetas:
            bi.THETA = th
            base, br = bi.braids(num, den)
            n = len(base)
            T = bi.transvections(n)
            mats = [bi.word_matrix(w, T) for (w, _) in br]
            G3 = image_group(mats, 3)
            res = dict(order3=int(G3.Size()),
                       order5=int(image_group(mats, 5).Size()))
            if th == thetas[0]:
                res["structure3"] = str(G3.StructureDescription()) if res["order3"] < 10 ** 6 else "Sp6(3)"
                from sage.all import libgap
                mtx = libgap.eval("function(G, F) local M; M := GModuleByMats(GeneratorsOfGroup(G), F); "
                                  "return [MTX.IsIrreducible(M), MTX.IsAbsolutelyIrreducible(M), "
                                  "List(MTX.CompositionFactors(M), MTX.Dimension)]; end")
                irr, absirr, dims = mtx(G3, libgap.GF(3))
                res["irreducible3"] = bool(irr)
                res["abs_irreducible3"] = bool(absirr)
                res["composition_dims3"] = [int(x) for x in dims]
            rec["results"][str(th)] = res
        out.append(rec)
        print(json.dumps(rec), flush=True)
    return out


if __name__ == "__main__":
    name = sys.argv[1] if len(sys.argv) > 1 else "8T50-[12,12,3]-431-431-3311-g0"
    pt = sys.argv[2] if len(sys.argv) > 2 else "0:e4"
    res = run(name, pt)
    json.dump(res, open(os.path.join(HERE, "..", "data", "braid_verify.json"), "w"), indent=1)
