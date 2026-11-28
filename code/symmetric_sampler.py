"""How common are mod-p self-twists?  (sage -python symmetric_sampler.py SEED N [dmin dmax])

theta-symmetric dessins (theta: z -> 1 - z) are exactly the pullbacks along the quotient
map 4z(1-z): in our convention they are the pairs (s0, s1) = (t1 t0 t1, t0) with t1 an
involution.  We sample such pairs at random, keep transitive genus-0 ones with
monodromy A_d or S_d, and for each compute Ellenberg's local system rho = MC_{-1}(K) over
F_p (p = 3, 5, 7) at a canonical point, and test whether rho is isomorphic to its twist
by the quadratic character chi_{01} (chi(g0) = chi(g1) = -1), the self-twist found for
the PSU(3,3) orbit.  Controls: random genus-0 dessins with no Mobius symmetry,
tested against all three quadratic characters.
"""
import json
import os
import random
import sys
from math import factorial

from invariants import form, mobius_stab
from middle_convolution import canonical_cells, middle_convolution_field, sign_cocycle, signed_matrices
from perm import cycles, genus, inv, is_transitive, mul, s_inf

HERE = os.path.dirname(os.path.abspath(__file__))


def random_involution(d, rng):
    k = rng.randint(1, d // 2)
    pts = list(range(d))
    rng.shuffle(pts)
    p = list(range(d))
    for i in range(k):
        a, b = pts[2 * i], pts[2 * i + 1]
        p[a], p[b] = b, a
    return tuple(p)


def random_perm(d, rng):
    p = list(range(d))
    rng.shuffle(p)
    return tuple(p)


def is_AS(gens):
    from sage.all import libgap
    d = len(gens[0])
    G = libgap.Group([libgap.PermList([v + 1 for v in g]) for g in gens])
    return int(G.Size()) in (factorial(d), factorial(d) // 2)


def rho_mats(D, P0, F, with_input=False):
    s0, s1 = D
    d = len(s0)
    fib, cyc = P0
    e = len(cyc)
    degQ = d - e if fib == "oo" else d
    faces = cycles(s_inf(s0, s1))
    S_faces = [c[0] for c in faces if len(c) % 2 == 1 and not (fib == "oo" and set(c) == set(cyc))]
    S_black, S_white = [], []
    if degQ % 2:
        {"0": S_black, "1": S_white, "oo": S_faces}[fib].append(cyc[0])
    a0, a1 = sign_cocycle(s0, s1, S_black, S_white, S_faces)
    M0, M1 = signed_matrices(s0, s1, a0, a1)
    As = [M0.inverse().transpose(), M1.inverse().transpose()]
    mats = middle_convolution_field(As, -1, F)
    return (mats, [A.change_ring(F) for A in As]) if with_input else mats


ISO = None


def self_twist(mats, signs, F):
    """Is rho isomorphic to rho twisted by (signs[0], signs[1]) on (g0, g1)?  Only for
    absolutely irreducible rho (else returns None)."""
    global ISO
    from sage.all import libgap
    if ISO is None:
        ISO = libgap.eval("function(g, h, F) local A, B; A := GModuleByMats(g, F); B := GModuleByMats(h, F);"
                          " if not MTX.IsAbsolutelyIrreducible(A) then return fail; fi;"
                          " return MTX.IsomorphismModules(A, B) <> fail; end")
    g = [libgap(m) for m in mats]
    h = [libgap(mats[0] * signs[0]), libgap(mats[1] * signs[1])]
    r = ISO(g, h, libgap.GF(F.characteristic()))
    return None if r == libgap.eval("fail") else bool(r)


def main(seed, n, dmin=7, dmax=12):
    from sage.all import GF
    rng = random.Random(seed)
    seen = set()
    rows = []
    tries = 0
    while len(rows) < n and tries < 400 * n:
        tries += 1
        d = rng.randint(dmin, dmax)
        symmetric = rng.random() < 0.7
        if symmetric:
            t0, t1 = random_perm(d, rng), random_involution(d, rng)
            D = (mul(mul(t1, t0), t1), t0)
        else:
            D = (random_perm(d, rng), random_perm(d, rng))
        if not is_transitive(D) or genus(*D) != 0:
            continue
        f = form(D)
        if f in seen:
            continue
        seen.add(f)
        if not is_AS(D):
            continue
        cells = sorted(canonical_cells(*D), key=lambda x: x[0])
        if not cells:
            continue
        stab = mobius_stab(D)
        if not symmetric and len(stab) > 1:
            continue
        res = dict(d=d, symmetric=symmetric, stab=list(stab),
                   types=[sorted((len(c) for c in cycles(t)), reverse=True) for t in (D[0], D[1], s_inf(*D))],
                   triple=[list(D[0]), list(D[1])], twists={})
        for p in (3, 5, 7):
            F = GF(p)
            mats = rho_mats(D, cells[0][1], F)
            tw = {}
            for name, sg in (("01", (-1, -1)), ("0oo", (-1, 1)), ("1oo", (1, -1))):
                tw[name] = self_twist(mats, sg, F)
            res["twists"][p] = tw
        rows.append(res)
        hits = {p: [k for k, v in t.items() if v] for p, t in res["twists"].items()}
        if any(hits.values()):
            print(f"HIT d={d} sym={symmetric} stab={stab} types={res['types']} twists={hits}", flush=True)
    json.dump(rows, open(os.path.join(HERE, "..", "data", f"selftwist_sample_{seed}.json"), "w"))
    print(f"seed {seed}: {len(rows)} dessins sampled", flush=True)


if __name__ == "__main__":
    a = sys.argv[1:]
    main(int(a[0]), int(a[1]), *(int(x) for x in a[2:4]))
