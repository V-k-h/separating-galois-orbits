"""Exact proof, without path tracking, of the Galois-orbit partition of the two genus-1 passports whose stored data
Guillemot-Voight flag (sage -python genus1_partition_exact.py).

For a Belyi pair (E, beta) over a field K, the field of moduli M of its dessin satisfies Q(inv) <= M <= K for every
invariant inv of the isomorphism class of (E, beta), so [Q(inv):Q] <= |Galois orbit| <= [K:Q].
  * j(E) is such an invariant.
  * 7T6-[7,5,5]: the fibre over 0 is a single point of ramification 7.  On the stored short Weierstrass models it is
    the origin O, and beta = A(x) y + B(x) with A ~ alpha x^-5, B ~ delta x^-4 at x = oo.  An isomorphism of Belyi
    pairs fixes O, so between short Weierstrass models it is (x, y) -> (u^2 x, u^3 y), which multiplies alpha by
    u^-7 and delta by u^-8; hence I = delta^7 / alpha^8 is an invariant.
Each stored map is a Belyi map (census_belyi_check.py) whose ramification over 0, 1, oo is the passport's (computed
here exactly from the x-pencil), and every transitive triple with these cycle types has the passport's group, so its
conjugates are dessins of the passport.  Completeness (census_completeness.py) gives the number of dessins.
The orbits are then matched with classes of a Galois invariant computed from the triples (the joint lifting
invariant for 7T6, the Moebius stabiliser for 7T7) by counting; for 7T7 also by parity: an orbit of odd size
contains a dessin fixed by complex conjugation, i.e. isomorphic to its mirror image.
Writes data/genus1_partition_exact.log.
"""
import itertools as it
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, EllipticCurve, PermutationGroup, PolynomialRing, gcd  # noqa: E402

from census_belyi_check import _nu, curve_data, curve_maps, normal_form, reduce_y  # noqa: E402
from perm import cycles, mul  # noqa: E402

DATA = os.path.join(HERE, "..", "data")


def deg(K, v):
    return 1 if K is QQ else v.minpoly().degree()


def ainvs(K, h, f, x):
    a1, a3 = (h.coefficient({x: 1}).constant_coefficient(), h.constant_coefficient()) if h != 0 else (K(0), K(0))
    a2, a4, a6 = (f.coefficient({x: e}).constant_coefficient() for e in (2, 1, 0))
    assert f.coefficient({x: 3}).constant_coefficient() == 1
    return [a1, a2, a3, a4, a6]


def pencil(K, R, gens, h, f, N, D):
    """F_t(x) (in K[t][X], base-point factor removed), A_t, B_t, for the fibres of N/D."""
    x, y, t = gens
    F = reduce_y(N - t * D, h, f, y)
    A, Bc = F.coefficient({y: 1}), F.coefficient({y: 0})
    Res = Bc ** 2 - h * A * Bc - f * A ** 2
    T = PolynomialRing(K, "t")
    Xr = PolynomialRing(T, "X")

    def TX(p):
        out = Xr(0)
        for (ex, ey, et), c in p.dict().items():
            out += c * T.gen() ** et * Xr.gen() ** ex
        return out
    Fn = TX(Res)
    S = PolynomialRing(K, "X")
    deg_t = max(c.degree() for c in Fn.list() if c != 0)
    coeffs_t = [S([c[j] for c in Fn.list()]) for j in range(deg_t + 1)]
    G = gcd([c for c in coeffs_t if c != 0])
    P = [c // G for c in coeffs_t]
    return S, P, TX(A), TX(Bc)


def profile(K, R, gens, h, f, N, D, t0, d):
    """Ramification profile of the fibre over t0 in {0, 1} (or oo, by swapping N and D): one point over each root of
    F_t0 (checked: F_t0 is coprime to A_t0), with multiplicity the ramification index, plus O if F_t0 has degree < d."""
    S, P, A, Bc = pencil(K, R, gens, h, f, N, D)
    F0 = sum(t0 ** j * p for j, p in enumerate(P))
    A0 = S([c(t0) for c in A.list()])
    B0 = S([c(t0) for c in Bc.list()])
    x = gens[0]
    hx = S([h.coefficient({x: e}).constant_coefficient() for e in range(h.degree(x) + 1)]) if h != 0 else S(0)
    fx = S([f.coefficient({x: e}).constant_coefficient() for e in range(f.degree(x) + 1)])
    prof = []
    for q, e in F0.factor():
        if gcd(q, A0).degree() == 0 or gcd(q, hx ** 2 + 4 * fx).degree() > 0:
            prof += [e] * q.degree()            # one point of the fibre above each root
        else:
            # A = B = 0 there (and Q != 0, by the normal form): both points above each root lie in the
            # fibre, with e_P + e_P' = e
            assert B0 % q == 0
            assert e == 2, "two points share x with total multiplicity %d" % e
            prof += [1] * (2 * q.degree())
    if F0.degree() < d:
        prof.append(d - F0.degree())
    return tuple(sorted(prof, reverse=True))


def invariant_I(K, R, gens, h, f, N, D):
    """I = delta^7 / alpha^8 for beta = A(x) y + B(x) on a short Weierstrass model."""
    x, y, t = gens
    assert h == 0 and f.coefficient({x: 2}) == 0, "not a short Weierstrass model"
    Dc = D.subs({y: -y})
    num = reduce_y(N * Dc, h, f, y)
    den = reduce_y(D * Dc, h, f, y)
    assert den.degree(y) <= 0
    S = PolynomialRing(K, "X")

    def SX(p):
        return S([p.coefficient({x: e}).constant_coefficient() for e in range(p.degree(x) + 1)]) if p != 0 else S(0)
    P1, P0, Q = SX(num.coefficient({y: 1})), SX(num.coefficient({y: 0})), SX(den)
    assert (P1.degree() - Q.degree(), P0.degree() - Q.degree()) == (-5, -4), "orders at O"
    alpha, delta = P1.leading_coefficient() / Q.leading_coefficient(), P0.leading_coefficient() / Q.leading_coefficient()
    return delta ** 7 / alpha ** 8


def transitive_pairs(types):
    """Number of transitive pairs (p, q), up to simultaneous conjugation, with p, q, pq of the given cycle types,
    and the set of orders of the groups they generate."""
    from biset_certificate import passport_pairs
    t0, t1, ti = types
    n = sum(t0)
    p, k = [], 0
    for c in t0:
        p += [k + (i + 1) % c for i in range(c)]
        k += c
    p = tuple(p)
    reps = passport_pairs(p, tuple(sorted(t1)), tuple(sorted(ti)))
    orders = {PermutationGroup([[v + 1 for v in p], [v + 1 for v in q]]).order() for q in reps}
    return len(reps), orders


def types_of(name):
    parts = name.split("-")[2:5]
    return [tuple(int(c) for c in s) for s in parts]


def models(name):
    """Distinct stored (curve, map) pairs, with the indices of the stored maps that share them."""
    out = {}
    for k, fc, cv, ex in curve_maps(name, 1):
        key = (tuple(fc) if fc else None, cv[0], _nu(cv[1], k).replace(" ", ""), _nu(ex, k).replace(" ", ""))
        out.setdefault(key, []).append((k, fc, cv, ex))
    return list(out.values())


def main():
    cen = {r["name"]: r for r in json.load(open(os.path.join(DATA, "census.json")))}
    lift = {r["name"]: r for r in json.load(open(os.path.join(DATA, "lifting_joint.json")))}
    lines = []

    def say(s):
        print(s, flush=True)
        lines.append(s)
    results = {}
    for name, group_order in (("7T6-[7,5,5]-7-511-511-g1", 2520), ("7T7-[6,6,6]-61-61-322-g1", 5040)):
        r = cen[name]
        d, types = r["degree"], types_of(name)
        n_trip, orders = transitive_pairs(types)
        say("%s: %d transitive triples with cycle types %s, group orders %s; census %d dessins in orbits %s"
            % (name, n_trip, types, sorted(orders), sum(r["orbit_sizes"]), r["orbit_sizes"]))
        assert orders == {group_order} and n_trip == sum(r["orbit_sizes"])
        fam = []
        for grp in models(name):
            k, fc, cv, ex = grp[0]
            data = normal_form(*curve_data(k, fc, cv, ex))
            K, R, gens, h, f, N, D = data
            dK = 1 if K is QQ else K.degree()
            inverse = normal_form(K, R, gens, h, f, D, N)          # 1/phi, for the fibre over oo
            prof = tuple(profile(*data, t0, d) for t0 in (0, 1)) + (profile(*inverse, 0, d),)
            assert sorted(prof) == sorted(tuple(sorted(c, reverse=True)) for c in types) and prof == tuple(
                tuple(sorted(c, reverse=True)) for c in types), (prof, types)
            j = EllipticCurve(K, ainvs(K, h, f, gens[0])).j_invariant()
            inv = {"j": (deg(K, j), j.minpoly() if K is not QQ else j)}
            if name.startswith("7T6") and inv["j"][0] < dK:    # j alone does not give the orbit size
                I = invariant_I(*data)
                inv["I"] = (deg(K, I), None)
            lo = max(v[0] for v in inv.values())
            fam.append(dict(maps=[g[0] for g in grp], K=dK, lo=lo, j=inv["j"][1], inv={a: b[0] for a, b in inv.items()}))
            say("  stored maps %s: [K:Q] = %d, ramification %s, invariant degrees %s -> orbit size in [%d, %d]"
                % ([g[0] for g in grp], dK, prof, {a: b[0] for a, b in inv.items()}, lo, dK))
        jpolys = [str(m["j"]) for m in fam]
        assert len(set(jpolys)) == len(jpolys), "two families share j"
        if name.startswith("7T6"):
            # every family has lo = [K:Q]: orbit sizes are exact; distinct j: the orbits are disjoint
            assert all(m["lo"] == m["K"] for m in fam)
            sizes = sorted(m["K"] for m in fam)
            # classes of the joint lifting invariant (computed from the triples): one value per database orbit
            L = lift[name]
            vals = [tuple(map(tuple, v)) for v in L["joint"]]
            assert L["constant_on_orbits"] and len(set(vals)) == len(vals)
            classes = sorted(r["orbit_sizes"])
            assert sizes == classes == sorted(r["orbit_sizes"]) and sum(sizes) == n_trip
            # each Galois orbit lies in one class; class sizes 2, 2, 8 and orbit sizes 2, 2, 8 force equality
            ok = True
            say("  orbit sizes %s, disjoint (distinct j); lifting-invariant classes %s; all %d dessins covered; "
                "so the classes are the Galois orbits" % (sizes, classes, n_trip))
        else:
            # Moebius classes: orbit 0 (size 10, stabiliser {id}, no real dessin), orbit 1 (size 3, {id, 1-z})
            mob = [tuple(m) for m in r["mobius"]]
            assert len(set(mob)) == len(mob)
            cls = dict(zip(mob, zip(r["orbit_sizes"], r["real_counts"])))
            big = [m for m in fam if m["K"] == 10][0]
            small = [m for m in fam if m["K"] == 3][0]
            assert small["lo"] == 3 and big["lo"] == 5
            # the big family's orbit has size 5 or 10, lies in one class; size >= 5 excludes the class of size 3
            ten = [c for c in cls.values() if c[0] == 10][0]
            assert ten[1] == 0, "the size-10 class has a real dessin"
            # size 5 is odd, so the orbit would contain a real dessin: impossible; hence size 10 = the whole class
            ok = sorted(r["orbit_sizes"]) == [3, 10] and n_trip == 13
            say("  family of [K:Q] = 10: orbit size 5 or 10 (j has degree 5); it lies in the Moebius class of size 10, "
                "which has no real dessin, so its size is even: 10. The family of [K:Q] = 3 has orbit size 3 "
                "(j has degree 3) and fills the other class. So the Moebius classes are the Galois orbits.")
        results[name] = ok
        say("  %s: orbit partition proved without path tracking: %s" % (name, ok))
    open(os.path.join(DATA, "genus1_partition_exact.log"), "w").write("\n".join(lines) + "\n")
    _ = (it, cycles, mul)
    return results


if __name__ == "__main__":
    main()
