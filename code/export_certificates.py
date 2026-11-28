"""Explicit matrices behind Propositions prop:psu-structure and prop:selftwist (sage -python export_certificates.py).

For the two dessins of the orbit of size 2 of 8T50-4.3.1_4.3.1_3.3.1.1 (canonical point 0:e4) and the
Q-rational dessin of 6T16-5.1_3.2.1_3.2.1 (canonical point 0:e5), writes to data/certificates.json:
  * the generator matrices rho(g0), rho(g1) of MC_{-1}(K) mod 3 (Proposition prop:mc), entries in {0,1,2};
  * an intertwiner A over F_9 = F_3[a]/(a^2 + 2a + 2) with A rho(g) A^-1 = chi(g) rho(g) for the self-twist chi
    (chi_01 for 8T50, chi_1oo for 6T16), entries written as pairs (c0, c1) meaning c0 + c1*a;
  * for 8T50, a matrix J over F_3 commuting with the derived subgroup G' and with J^2 = -1 (the F_9-structure of
    prop:psu-structure (b)), and the orders of G and G'.
Every relation is checked before it is written, so the file can be verified with any linear algebra system.
"""
import json
import os

from sage.all import GF, identity_matrix, libgap, matrix

from belyidb import load
from census import convert
from middle_convolution import canonical_cells, mc_image_field

HERE = os.path.dirname(os.path.abspath(__file__))
F3 = GF(3)
F9 = GF(9, "a", modulus=[2, 2, 1])          # a^2 + 2a + 2 = 0
a9 = F9.gen()


def f9pair(x):
    v = x.polynomial().list() + [0, 0]
    return [int(v[0]), int(v[1])]


def intertwiner(mats, chi):
    M = [libgap(m.change_ring(F9)) for m in mats]
    T = [libgap(m.change_ring(F9) * F9(c)) for m, c in zip(mats, chi)]
    hom = libgap.eval("MTX.IsomorphismModules")(libgap.GModuleByMats(M, libgap.GF(9)), libgap.GModuleByMats(T, libgap.GF(9)))
    if hom == libgap.fail:
        return None
    A = matrix(F9, [[F9(x) for x in row] for row in hom])
    # GAP's module isomorphisms act on row vectors: M_i * A = A * T_i, i.e. A^-1 M_i A = chi_i M_i
    A = A.inverse()
    for m, c in zip(mats, chi):
        m9 = m.change_ring(F9)
        assert A * m9 * A.inverse() == F9(c) * m9
    return A


def f9_structure(mats):
    G = libgap.Group([libgap(m) for m in mats])
    D = libgap.DerivedSubgroup(G)
    gens = list(libgap.GeneratorsOfGroup(D))
    E = libgap.eval("MTX.BasisModuleEndomorphisms")(libgap.GModuleByMats(gens, libgap.GF(3)))
    basis = [matrix(F3, [[F3(x) for x in row] for row in e]) for e in E]
    n = mats[0].nrows()
    for c0 in range(3):
        for c1 in range(3):
            if len(basis) < 2:
                break
            J = c0 * basis[0] + c1 * basis[1] if len(basis) == 2 else None
            if J is not None and J * J == -identity_matrix(F3, n):
                Gd = [matrix(F3, [[F3(x) for x in row] for row in g]) for g in gens]
                assert all(J * g == g * J for g in Gd)
                return J, int(G.Size()), int(D.Size()), len(basis)
    return None, int(G.Size()), int(D.Size()), len(basis)


def main():
    db = {r["name"]: r for r in load()}
    out = {"F9_modulus": "a^2 + 2a + 2", "cases": []}
    cases = [("8T50-[12,12,3]-431-431-3311-g0", 2, "0:e4", (F9(-1), F9(-1)), "chi_01"),
             ("6T16-[5,6,6]-51-321-321-g0", 0, "0:e5", (F9(1), F9(-1)), "chi_1oo")]
    for name, oi, lab, chi, chiname in cases:
        for ti, t in enumerate(db[name]["orbits"][oi]):
            D = convert(t)
            P0 = dict(canonical_cells(*D))[lab]
            dim, order, mats = mc_image_field(D[0], D[1], P0, 3)
            A = intertwiner(mats, chi)
            assert A is not None, (name, ti)
            rec = dict(passport=name, orbit=oi, triple=ti, canonical_point=lab, s0=list(D[0]), s1=list(D[1]),
                       dim=dim, image_order=order, character=chiname,
                       rho_g0=[[int(x) for x in row] for row in mats[0]],
                       rho_g1=[[int(x) for x in row] for row in mats[1]],
                       intertwiner=[[f9pair(x) for x in row] for row in A])
            if name.startswith("8T50"):
                J, oG, oD, dimEnd = f9_structure(mats)
                assert J is not None and oD == 6048 and dimEnd == 2
                rec.update(J=[[int(x) for x in row] for row in J], order_G=oG, order_derived=oD, dim_End_derived=dimEnd)
            out["cases"].append(rec)
            print(name, "orbit", oi, "dessin", ti, "|image| =", order, "intertwiner for", chiname, "checked", flush=True)
    json.dump(out, open(os.path.join(HERE, "..", "data", "certificates.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
