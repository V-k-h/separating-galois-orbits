"""Ellenberg's braid-monodromy invariant, symplectic version (sage -python).

For a genus-0 dessin with Belyi map f over K, choose a CANONICAL point P: a point of a
fibre over 0, 1 or oo whose ramification index occurs exactly once in that fibre.
Such a point is defined over the field of moduli and is carried to the corresponding
point of every Galois conjugate.  Put P at infinity (x -> P + 1/y).  The d roots of
num(y) - t den(y) then move in A^1 as t runs over the loops g0, g1, giving braids
B0, B1 in the Artin braid group B_d, well defined up to simultaneous conjugation.
The hyperelliptic family y^2 = F(x) over the configuration space of d points of A^1
is defined over Q, so the image of <B0, B1> under the symplectic representation
h: B_d -> Sp_2g(Z) -> Sp_2g(Z/p) is a Galois invariant up to GSp_2g(F_p)-conjugacy
(Ellenberg, "Galois invariants of dessins d'enfants", Prop. 4.1 and 5.4; the affine
version with a canonical point is equivariant by the same argument).  We record
its order.

h sends the Artin generator s_k (swap of the k-th and (k+1)-th points in real-part
order) to the transvection T_{c_k}(v) = v + <v, c_k> c_k, where c_1,...,c_{d-1} is a
chain of lifted arcs: <c_k, c_{k+1}> = 1.  For d = 2g+1 the c_1..c_2g form a basis; for
d = 2g+2, c_{2g+1} = -(c_1 + c_3 + ... + c_{2g-1}).
"""
import json
import os
import sys
from math import prod

import numpy as np

from monodromy import B, fibre, gen_path, match, track
from perm import cycles, mul

HERE = os.path.dirname(os.path.abspath(__file__))
THETA = 0.3183098861837907  # generic projection direction (radians)


# ---------------------------------------------------------------- canonical points

def canonical_points(f):
    """[(label, a)] with a in K or 'oo': points whose ramification index is unique in its fibre."""
    n, d = f.numerator(), f.denominator()
    deg = max(n.degree(), d.degree())
    fibres = {"0": n, "1": n - d, "oo": d}
    out = []
    for lab, poly in fibres.items():
        pts = []  # (multiplicity, location)
        for g, e in poly.factor():
            if g.degree() == 1:
                pts.append((e, -g[0] / g[1]))
            else:
                pts.extend([(e, None)] * g.degree())
        missing = deg - poly.degree()
        if missing > 0:
            pts.append((missing, "oo"))
        mults = [e for e, _ in pts]
        for e, a in pts:
            if a is not None and mults.count(e) == 1:
                out.append((f"{lab}:e{e}", a))
    return out


def normalise(f, a):
    """f(a + 1/y) (or f itself if a = oo) as a rational function in y."""
    if isinstance(a, str):
        return f
    F = f.parent()
    y = F.gen()
    return F(f(a + 1 / y))


# ---------------------------------------------------------------- braids

def braid_word(traj):
    """Artin word (list of +-k, k >= 1) of the motion traj (shape npoints x nsteps)."""
    rot = np.exp(-1j * THETA)
    Z = traj * rot
    n = Z.shape[0]
    order = list(np.argsort(Z[:, 0].real))
    word = []
    for s in range(Z.shape[1] - 1):
        A, Bc = Z[:, s], Z[:, s + 1]
        events = []
        for i in range(n):
            for j in range(i + 1, n):
                da, db = A[i].real - A[j].real, Bc[i].real - Bc[j].real
                if (da < 0) != (db < 0):
                    tau = da / (da - db)
                    events.append((tau, i, j))
        events.sort()
        for tau, i, j in events:
            pi, pj = order.index(i), order.index(j)
            assert abs(pi - pj) == 1, "non-adjacent crossing; refine steps"
            k = min(pi, pj)
            left = order[k]
            zi = A[left] + tau * (Bc[left] - A[left])
            other = order[k + 1]
            zo = A[other] + tau * (Bc[other] - A[other])
            word.append((k + 1) if zi.imag > zo.imag else -(k + 1))
            order[k], order[k + 1] = order[k + 1], order[k]
    return word, order


def braids(num, den):
    base = fibre(num, den, B)
    out = []
    for i in (0, 1):
        tr = track(num, den, gen_path(i), start=base, h0=1 / 2048)
        w, final_order = braid_word(tr)
        perm = match(tr[:, -1], base)
        out.append((w, perm))
    return base, out


def braid_perm(word, n):
    """Permutation of POSITIONS induced by an Artin word (right action)."""
    p = list(range(n))  # p[pos] = strand at pos
    for a in word:
        k = abs(a) - 1
        p[k], p[k + 1] = p[k + 1], p[k]
    return p


# ---------------------------------------------------------------- symplectic

def chain(n):
    g = (n - 1) // 2
    dim = 2 * g
    J = np.zeros((dim, dim), dtype=np.int64)
    for k in range(dim - 1):
        J[k, k + 1], J[k + 1, k] = 1, -1
    cs = [np.eye(dim, dtype=np.int64)[k] for k in range(dim)]
    if n % 2 == 0:
        cs.append(-sum(cs[k] for k in range(0, dim, 2)))
    return J, cs


def transvections(n):
    J, cs = chain(n)
    T = []
    for c in cs:
        T.append(np.eye(len(c), dtype=np.int64) + np.outer(c, J @ c))
    for t in T:
        assert (t.T @ J @ t == J).all()
    for k in range(len(T) - 1):
        assert (T[k] @ T[k + 1] @ T[k] == T[k + 1] @ T[k] @ T[k + 1]).all()
    return T


def word_matrix(word, T):
    M = np.eye(T[0].shape[0], dtype=object)
    for a in word:
        t = T[abs(a) - 1].astype(object)
        if a < 0:
            # inverse of a transvection T_c is v -> v - <v,c>c
            t = 2 * np.eye(t.shape[0], dtype=object) - t
        M = M @ t
    return M


def sp_order(g, p):
    return p ** (g * g) * prod(p ** (2 * i) - 1 for i in range(1, g + 1))


def image_order(mats, p):
    from sage.all import libgap
    F = libgap.GF(p)
    one = F.One()
    gens = [libgap([[int(x) % p for x in row] for row in M.tolist()]) * one for M in mats]
    G = libgap.Group(gens)
    return int(G.Size())


def invariants_for(f, emb, primes=(3, 5, 7)):
    """Prime policy: Sp_6: p = 3, 5, 7.  Sp_8 (d = 9): p = 3 at every canonical point and
    p = 5 at the first one only (an Sp_8(F_5) order computation takes ~2 min in GAP)."""
    from belyidb_maps import numeric
    res = []
    for pi, (lab, a) in enumerate(canonical_points(f)):
        fn = normalise(f, a)
        num, den = numeric(fn, emb)
        # rescale y so that the base fibre has modulus ~ 1
        r = np.roots(np.polysub(num, B * np.concatenate([np.zeros(len(num) - len(den)), den])
                                if len(num) >= len(den) else
                                np.concatenate([np.zeros(len(den) - len(num)), num]) - B * den))
        s = float(np.median(np.abs(r)))
        num = num * s ** np.arange(len(num) - 1, -1, -1) if False else np.array([c * s ** (len(num) - 1 - i) for i, c in enumerate(num)])
        den = np.array([c * s ** (len(den) - 1 - i) for i, c in enumerate(den)])
        sc = max(np.abs(num).max(), np.abs(den).max())
        num, den = num / sc, den / sc
        try:
            base, br = braids(num, den)
        except RuntimeError as err:
            # path tracking failed at this canonical point (near-collision of roots);
            # record it and use the remaining canonical points of the orbit
            res.append(dict(point=lab, error=str(err)))
            print(f"    tracking failed at point {lab}: {err}", flush=True)
            continue
        n = len(base)
        T = transvections(n)
        checks = []
        mats = []
        fib, e_P = lab.split(":")[0], int(lab.split(":e")[1])
        for i, (w, perm) in enumerate(br):
            # sanity check on the braid of the loop around x in {0, 1}: it is conjugate to a
            # product of positive twines, one per cycle of s_x, except that when the
            # canonical point P lies over x the e_P strands near infinity turn clockwise
            # once around the whole configuration.  Expected exponent sum:
            #   sum over cycles (l - 1)                          if P is not over x,
            #   sum over cycles != P (l - 1) - (e-1) - 2(d-e)    if P is over x.
            cyc = [len(c) for c in cycles(tuple(int(v) for v in perm))]
            x = "0" if i == 0 else "1"
            if fib == x:
                cyc.remove(e_P)
                expected = sum(l - 1 for l in cyc) - (e_P - 1) - 2 * (n - e_P)
            else:
                expected = sum(l - 1 for l in cyc)
            checks.append(dict(loop=x, length=len(w), exponent_sum=sum(1 if a > 0 else -1 for a in w),
                               expected=expected))
            mats.append(word_matrix(w, T))
        sgn = 1 if checks[0]["exponent_sum"] * checks[0]["expected"] >= 0 else -1
        for c in checks:
            c["ok"] = (c["exponent_sum"] == sgn * c["expected"])
        use = list(primes)
        if (n - 1) // 2 > 3:
            use = [3, 5] if pi == 0 else [3]
        orders = {p: image_order(mats, p) for p in use}
        g = (n - 1) // 2
        res.append(dict(point=lab, n=n, genus_hyperelliptic=g, checks=checks,
                        orders={str(p): o for p, o in orders.items()},
                        full={str(p): orders[p] == sp_order(g, p) for p in use}))
    return res


def main(names, out_name="braid_invariants.json"):
    from belyidb import load
    from belyidb_maps import embedded
    from census import quotient_index
    recs = {r["name"]: r for r in load()}
    qidx = quotient_index(list(recs.values()))
    out = {}
    for name in names:
        reps = {}
        for e in embedded(name, qidx):
            lab = e["orbit"]
            if lab and lab[0] == name and lab[1] not in reps:
                reps[lab[1]] = e
        out[name] = {}
        for oi in sorted(reps):
            e = reps[oi]
            inv = invariants_for(e["f"], e["emb"])
            out[name][oi] = inv
            for r in inv:
                if "error" in r:
                    continue
                ok = all(c["ok"] for c in r["checks"])
                print(f"{name} orbit {oi} (size {len(recs[name]['orbits'][oi])}) point {r['point']}: "
                      f"Sp_{2*r['genus_hyperelliptic']} image orders {r['orders']} full={r['full']} checks_ok={ok}", flush=True)
    json.dump(out, open(os.path.join(HERE, "..", "data", out_name), "w"), indent=1, default=str)


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0].startswith("--out="):
        main(args[1:], args[0][6:])
    else:
        main(args)
