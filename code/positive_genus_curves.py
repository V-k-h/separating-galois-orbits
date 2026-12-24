"""Reduction of the curves of the positive-genus rows of Table tab:fourteen (sage -python positive_genus_curves.py).

For every Belyi map stored in BelyiDB for rows 9-14 we read the curve X and its field of definition K, and for
p in {5, 7} and every prime P of K above p we decide whether X has potentially good reduction at P:
  genus 1: v_P(j) >= 0;
  genus 2 (y^2 = f(x), deg f = 6, P odd): two independent tests,
    (a) Igusa: v_P(J_{2i}^5 / J_10^i) >= 0 for i = 1..4 (Liu's criterion), J from the Igusa-Clebsch invariants;
    (b) root differences: the 6 branch points reduce to distinct points after a Moebius map (no proper cluster of
        size 2..4); read off from the valuations of the 15 root differences (Newton polygon of a resultant).
    For genus 2 we also print the factorisation of f modulo P, after dividing by a power of a uniformiser so that f is
    P-primitive: it shows which roots form the clusters (Prop. 9.13(c): (x^2 + 4x + 5)^3 for the quadratic orbits).
Potentially bad reduction of X at P implies that the dessin has bad reduction at P.
The orbit of each map is printed with its field, so the two orbits of each row can be compared.
"""
import re
import sys
from itertools import combinations

sys.path.insert(0, ".")
from sage.all import (QQ, NumberField, PolynomialRing, EllipticCurve, Integer, RealNumber, HyperellipticCurve,
                      Infinity)
from sage.repl.preparse import preparse
from belyidb_maps import path_of

ROWS = {
    9: "7T7-[5,12,12]-511-43-43-g1",
    10: "7T7-[6,6,5]-61-61-511-g1",
    11: "7T7-[7,4,10]-7-4111-52-g1",
    12: "8T50-[8,4,4]-8-41111-44-g1",
    13: "8T50-[8,4,6]-8-41111-62-g1",
    14: "7T6-[7,7,6]-7-7-322-g2",
}
R = PolynomialRing(QQ, "t")


def fields_of(text):
    fields = {}
    for m in re.finditer(r"K(\d+)<nu\d+> := NumberField\(Polynomial\(\[RationalField\(\) \| ([^\]]*)\]\)\)"
                         r"|K(\d+)<nu\d+> := RationalsAsNumberField\(\)", text):
        if m.group(1):
            fields[int(m.group(1))] = R([QQ(c) for c in m.group(2).split(",")])
        else:
            fields[int(m.group(3))] = None
    return fields


def make_field(pol):
    if pol is None:
        return NumberField(R.gen() - 1, "nu")
    return NumberField(pol, "nu")


def ev(expr, k, K, var=None):
    env = {"nu": K.gen(), "Integer": Integer, "RealNumber": RealNumber}
    if var is not None:
        env["t"] = var
    return eval(preparse(expr.replace("nu%d" % k, "nu").replace("K.1", "nu")), env)


def igusa_test(f, P):
    """Liu's criterion with J_2..J_10 computed from Igusa-Clebsch invariants (valid in residue char != 2,3)."""
    C = HyperellipticCurve(f)
    I2, I4, I6, I10 = C.igusa_clebsch_invariants()
    J2 = I2 / 8
    J4 = (4 * J2 ** 2 - I4) / 96
    J6 = (8 * J2 ** 3 - 160 * J2 * J4 - I6) / 576
    J8 = (J2 * J6 - J4 ** 2) / 4
    J10 = I10 / 4096
    vals = []
    for i, J in ((1, J2), (2, J4), (3, J6), (4, J8)):
        if J == 0:
            vals.append(Infinity)
        else:
            vals.append(5 * J.valuation(P) - i * J10.valuation(P))
    return all(v >= 0 for v in vals), vals


def newton_root_valuations(h, P):
    """Multiset of P-adic valuations of the roots of h (Newton polygon over K at P)."""
    pts = [(i, c.valuation(P)) for i, c in enumerate(h.list()) if c != 0]
    hull = []
    for q in pts:
        while len(hull) >= 2 and (hull[-1][1] - hull[-2][1]) * (q[0] - hull[-2][0]) >= (q[1] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]):
            hull.pop()
        hull.append(q)
    vals = []
    for (x0, y0), (x1, y1) in zip(hull, hull[1:]):
        vals += [-(QQ(y1 - y0) / (x1 - x0))] * (x1 - x0)
    return sorted(vals)


def reduction(f, P):
    """Factorisation over the residue field of f / pi^v, with v the minimal P-valuation of the coefficients."""
    K = f.base_ring()
    v = min(c.valuation(P) for c in f.list() if c != 0)
    g = f / K.uniformizer(P) ** v
    F = K.residue_field(P)
    return str(PolynomialRing(F, "x")([F(c) for c in g.list()]).factor())


def cluster_test(f, P):
    """Valuations of the 15 root differences from the Newton polygon of Res_x(f(x), f(x+y))/y^6.
    Potentially good iff the differences are all equal, or split 10/5 (a cluster of five roots, which a Moebius
    map turns into six equidistant points); any other pattern means a proper cluster of size 2, 3 or 4."""
    S = f.parent()
    K = S.base_ring()
    T = PolynomialRing(K, "x,y")
    x, y = T.gens()
    F = T(f(x))
    G = T(f(x + y))
    res = F.resultant(G, x)
    Ry = PolynomialRing(K, "yy")
    h = Ry([K(res.coefficient({x: 0, y: i})) for i in range(res.degree(y) + 1)])
    h = h // Ry.gen() ** 6
    vals = newton_root_valuations(h, P)          # 30 values, each unordered pair twice
    pairs = vals[::2]
    levels = sorted(set(pairs))
    counts = [pairs.count(v) for v in levels]
    good = len(levels) == 1 or (len(levels) == 2 and counts[-1] == 10)
    return good, list(zip([str(v) for v in levels], counts)), None


def main():
    for row, name in ROWS.items():
        text = open(path_of(name)).read()
        fields = fields_of(text)
        g = int(name[-1])
        print("row %d %s genus %d" % (row, name, g), flush=True)
        seen = set()
        if g == 1:
            items = [(int(m.group(1)), m.group(2)) for m in re.finditer(r"aInvs(\d+) := \[([^\]]*)\];", text)]
        else:
            items = [(int(m.group(1)), m.group(2)) for m in
                     re.finditer(r"X(\d+) := HyperellipticCurve\((.*), 0\);", text)]
        for k, data in items:
            key = (str(fields.get(k)), data.replace("nu%d" % k, "nu"))
            if key in seen:
                continue
            seen.add(key)
            K = make_field(fields[k])
            fstr = "Q" if fields[k] is None else str(fields[k])
            out = {}
            if g == 1:
                ainv = [K(ev(a, k, K)) for a in data.split(",")]
                j = EllipticCurve(K, ainv).j_invariant()
                for p in (5, 7):
                    out[p] = [(int(P.ramification_index()), int(P.residue_class_degree()), int(j.valuation(P)),
                               "good" if j.valuation(P) >= 0 else "BAD") for P in K.primes_above(p)]
            else:
                S = PolynomialRing(K, "t")
                f = S(ev(data, k, K, S.gen()))
                for p in (5, 7):
                    res = []
                    for P in K.primes_above(p):
                        gi, vi = igusa_test(f, P)
                        gc, sizes, _ = cluster_test(f, P)
                        res.append((int(P.ramification_index()), int(P.residue_class_degree()),
                                    "good" if gi else "BAD", [str(v) for v in vi],
                                    "diffs:" + ("good" if gc else "BAD") + str(sizes), "mod P: " + reduction(f, P)))
                    out[p] = res
            print("  map %d over %s: at 5 %s | at 7 %s" % (k, fstr, out[5], out[7]), flush=True)


if __name__ == "__main__":
    main()
