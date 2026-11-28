"""Validation of the numerical/combinatorial machinery on the benchmark (sage -python).

1. For each complex embedding of each exact Belyi map, compute its monodromy by
   path lifting and identify it with one of the enumerated permutation triples.
2. For several Belyi-extending phi, compute the monodromy of phi o beta directly by
   two-level path lifting (no words involved) and compare with the wreath-recursion
   prediction compose(rec_phi, s0, s1).
"""
import json
import os

import numpy as np

from belyi_extending import MAPS, num_den, recursion
from enumerate_passport import enumerate_passport
from monodromy import B, fibre, gen_path, match, monodromy, track
from perm import canonical, cycle_type, inv, s_inf

HERE = os.path.dirname(os.path.abspath(__file__))


def beta_coeffs(emb):
    """numpy coefficient arrays (num, den) of beta = c x^6 N / D for one embedding."""
    C = lambda v: complex(v) if not isinstance(v, str) else complex(v.replace(" ", ""))
    N = np.array([C(v) for v in emb["N"]]) * C(emb["c"])
    num = np.concatenate([N, np.zeros(6)])
    den = np.array([C(v) for v in emb["D"]])
    return num, den


def direct_composite(phi_num, phi_den, b_num, b_den):
    """Monodromy of phi o beta by two-level lifting.  Points of the fibre over b are
    labelled (j, k): y_j = j-th root of phi = b, x_k = k-th root of beta = y_j."""
    ys = fibre(phi_num, phi_den, B)
    xs = [fibre(b_num, b_den, y) for y in ys]
    m, d = len(ys), len(xs[0])
    perms = []
    for i in (0, 1):
        tr = track(phi_num, phi_den, gen_path(i), start=ys)
        jperm = match(tr[:, -1], ys)
        img = [None] * (m * d)
        for j in range(m):
            pts = tr[j]
            seg = np.concatenate([[0.0], np.cumsum(np.abs(np.diff(pts)))])
            seg = seg / seg[-1]
            path = lambda s, pts=pts, seg=seg: np.interp(s, seg, pts.real) + 1j * np.interp(s, seg, pts.imag)
            trx = track(b_num, b_den, path, start=xs[j])
            kperm = match(trx[:, -1], xs[jperm[j]])
            for k in range(d):
                img[j * d + k] = int(jperm[j]) * d + int(kperm[k])
        perms.append(tuple(img))
    return tuple(perms)


def main():
    ex = json.load(open(os.path.join(HERE, "..", "data", "benchmark_exact.json")))
    P = enumerate_passport(9, (6, 1, 1, 1), (5, 2, 2), (6, 1, 1, 1))
    forms = {canonical((p["s0"], p["s1"]))[0]: i for i, p in enumerate(P)}
    report = dict(identification=[], composite_checks=[])
    numeric = []
    for ci, comp in enumerate(ex["components"]):
        for ei, emb in enumerate(comp["embeddings"]):
            num, den = beta_coeffs(emb)
            (s0, s1), _ = monodromy(num, den)
            types = [cycle_type(s0), cycle_type(s1), cycle_type(s_inf(s0, s1))]
            idx = forms.get(canonical((s0, s1))[0])
            idx_mirror = forms.get(canonical((inv(s0), inv(s1)))[0])
            rec = dict(field=comp["field_poly"], disc=comp["disc"], embedding=ei,
                       q=str(emb["q"]), r=str(emb["r"]), cycle_types=types,
                       enumerated_index=idx, mirror_index=idx_mirror)
            report["identification"].append(rec)
            numeric.append((num, den, s0, s1, idx))
            print(f"disc {comp['disc']:4d} emb {ei}: q={emb['q']} -> triple #{idx} (mirror #{idx_mirror})  types {types}")
    # composite validation
    for name in ["1/z", "z^2", "4z(1-z)", "B21", "W4", "xi"]:
        pn, pd = (np.array(a) for a in num_den(MAPS[name]))
        rec = recursion(name)
        from monodromy import compose
        for (num, den, s0, s1, idx) in numeric[:2] + numeric[2:3]:
            pred = compose(rec, s0, s1)
            direct = direct_composite(pn, pd, num, den)
            ok = canonical(pred)[0] == canonical(direct)[0]
            report["composite_checks"].append(dict(phi=name, triple=idx, agree=ok))
            print(f"phi={name:8s} dessin #{idx}: recursion vs direct lifting agree: {ok}")
    json.dump(report, open(os.path.join(HERE, "..", "data", "benchmark_validation.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
