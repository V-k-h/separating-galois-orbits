"""Proper mod-p images at every odd prime p from Lemma lem:torsion (sage -python torsion_family.py).

beta = c x^(p-1) (x - 1), with c chosen so that the critical point (p-1)/p maps to 1, has
passport ((p-1).1, 2.1^(p-2), p) and monodromy S_p (a p-cycle and a transposition).  In the
coordinate X = 1/(x - 1), which moves the simple zero x = 1 to infinity,
    y^2 = Q (beta - t) = c (X + 1)^(p-1) - t X^p = A^2 - t B^p,  A = sqrt(c) (X+1)^((p-1)/2), B = X,
with N = p deg B = p odd and N > 2 deg A = p - 1, so Lemma lem:torsion gives a nonzero vector
fixed mod p by the monodromy of H^1.  We check this on the middle convolution of
Proposition prop:mc at the canonical point '0:e1' (the simple zero): B0, B1 have a common
fixed vector.  For p <= 7 we also compute the order of the image and compare it with
|Sp_{p-1}(F_p)|, and the order of the image at the pole (the canonical point over infinity,
which gives Ellenberg's family y^2 = beta(x) - t): there it is all of Sp_{p-1}(F_p).
Writes data/torsion_family.json.
"""
import json
import os

from perm import s_inf, cycles
from middle_convolution import canonical_cells
from symmetric_sampler import rho_mats

HERE = os.path.dirname(os.path.abspath(__file__))


def sp_order(n2, p):
    n = n2 // 2
    o = p ** (n * n)
    for i in range(1, n + 1):
        o *= p ** (2 * i) - 1
    return o


def main():
    from sage.all import GF, identity_matrix, libgap
    out = []
    for p in (3, 5, 7, 11, 13):
        # black vertex of valency p-1 (darts 0..p-2), black vertex of valency 1 (dart p-1),
        # white vertex of valency 2 joining darts p-2 and p-1
        s0 = tuple(list(range(1, p - 1)) + [0] + [p - 1])
        s1 = list(range(p))
        s1[p - 2], s1[p - 1] = p - 1, p - 2
        s1 = tuple(s1)
        assert sorted(map(len, cycles(s_inf(s0, s1)))) == [p]
        cells = dict(canonical_cells(s0, s1))
        P0 = cells["0:e1"]
        B = rho_mats((s0, s1), P0, GF(p))
        I = identity_matrix(GF(p), B[0].nrows())
        fixed = (B[0] - I).right_kernel().intersection((B[1] - I).right_kernel()).dimension()
        rec = dict(p=p, dim=int(B[0].nrows()), common_fixed_dim=int(fixed))
        if p <= 7:
            rec["image_order"] = int(libgap.Group([libgap(b) for b in B]).Size())
            rec["Sp_order"] = sp_order(B[0].nrows(), p)
            Binf = rho_mats((s0, s1), cells["oo:e%d" % p], GF(p))
            rec["pole_image_order"] = int(libgap.Group([libgap(b) for b in Binf]).Size())
        print(rec, flush=True)
        out.append(rec)
    json.dump(out, open(os.path.join(HERE, "..", "data", "torsion_family.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
