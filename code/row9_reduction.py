"""Row 9 (7T7-5.1.1_4.3_4.3, genus 1) at p = 7: good or bad reduction of each dessin (sage -python row9_reduction.py).

The Belyi map is phi = (A(x) y + B(x)) / C(x) on E: y^2 = x^3 + a4 x + a6, with deg A = 3, deg B = 2, deg C = 7.
Its cells: over 0 the origin O (order 5, since phi has pole order 14 - 9 = -5 there) and two simple zeros of A y + B;
over infinity the points (a, eta) and (b, eta') where C = (x-a)^4 (x-b)^3 and A y + B does not vanish; over 1 the
two zeros of A y + B - C of orders 4 and 3.  As 7 divides no cycle length, the dessin has potentially good reduction
at a prime P above 7 if and only if E has potentially good reduction at P and the 7 cells reduce to 7 distinct points
of the reduction of a good model (Remark rem:highergenus and Lemma lem:redcritg).  When the field is
unramified at P and E has good reduction over K_P we test this on the local minimal model.
"""
import re
import sys

sys.path.insert(0, ".")
from sage.all import QQ, ZZ, NumberField, PolynomialRing, EllipticCurve, Integer, RealNumber
from sage.repl.preparse import preparse
from belyidb_maps import path_of

NAME = "7T7-[5,12,12]-511-43-43-g1"
text = open(path_of(NAME)).read()
R = PolynomialRing(QQ, "t")


def field(k):
    m = re.search(r"K%d<nu%d> := NumberField\(Polynomial\(\[RationalField\(\) \| ([^\]]*)\]\)\)" % (k, k), text)
    return NumberField(R([QQ(c) for c in m.group(1).split(",")]), "nu")


def ev(s, k, env):
    return eval(preparse(s.replace("nu%d" % k, "nu")), env)


def analyse(k):
    K = field(k)
    nu = K.gen()
    ainv = re.search(r"aInvs%d := \[([^\]]*)\];" % k, text).group(1).split(",")
    a = [K(ev(c, k, {"nu": nu, "Integer": Integer, "RealNumber": RealNumber})) for c in ainv]
    assert a[0] == a[1] == a[2] == 0
    E = EllipticCurve(K, a)
    Kxy = PolynomialRing(K, "x,y")
    x, y = Kxy.gens()
    phis = re.search(r"phi%d := KX%d!\((.*)\);" % (k, k), text).group(1)
    phi = ev(phis, k, {"nu": nu, "x": x, "y": y, "Integer": Integer, "RealNumber": RealNumber})
    num, den = phi.numerator(), phi.denominator()
    Rx = PolynomialRing(K, "X")
    X = Rx.gen()
    # num = A(x) y + B(x), den = C(x)
    A = Rx([num.coefficient({x: i, y: 1}) for i in range(num.degree(x) + 1)])
    B = Rx([num.coefficient({x: i, y: 0}) for i in range(num.degree(x) + 1)])
    C = Rx([den.coefficient({x: i, y: 0}) for i in range(den.degree(x) + 1)])
    assert den.degree(y) == 0 and num.degree(y) == 1
    f = X ** 3 + a[3] * X + a[4]
    print("map %d over %s: deg A, B, C = %d, %d, %d" % (k, K.defining_polynomial(), A.degree(), B.degree(), C.degree()))
    Cf = C.factor()
    N0 = (B ** 2 - A ** 2 * f)
    N1 = ((B - C) ** 2 - A ** 2 * f)
    print("  C =", [(g.degree(), e) for g, e in Cf])
    print("  N0 =", [(g.degree(), e) for g, e in N0.factor()])
    print("  N1 =", [(g.degree(), e) for g, e in N1.factor()])
    # collect cells as (label, mult, minimal polynomial of x, rule for y)
    cells = [("0", 5, None, None)]                   # the origin
    for g, e in N0.factor():
        if C % g == 0:
            continue                                  # cancellation with the poles
        cells.append(("0", e, g, "zero"))
    for g, e in N1.factor():
        if C % g == 0:
            # x is also a root of C: the cell over 1 is the reflection (x, -eta) of the pole, where A y + B and C
            # vanish to the same order (e - order in C)
            ordC = dict(Cf)[g]
            if e > ordC:
                cells.append(("1", e - ordC, g, "one_reflect"))
            continue
        cells.append(("1", e, g, "one"))
    for g, e in Cf:
        cells.append(("inf", e, g, "pole"))
    print("  cells (label, multiplicity, degree of x):", [(c[0], c[1], c[2].degree() if c[2] is not None else 0) for c in cells])
    # local analysis at primes above 7
    for P in K.primes_above(7):
        e_P = P.ramification_index()
        out = {"e": int(e_P), "f": int(P.residue_class_degree()), "v(j)": int(E.j_invariant().valuation(P))}
        if e_P > 1:
            out["result"] = "field ramified: bad (rem:highergenus)"
            print("  P above 7:", out)
            continue
        Emin = E.local_minimal_model(P)
        dmin = Emin.discriminant().valuation(P)
        out["v(Delta_min)"] = int(dmin)
        if dmin != 0:
            out["result"] = "curve not of good reduction over K_P (needs an extension)"
            print("  P above 7:", out)
            continue
        iso = E.isomorphism_to(Emin)
        # build the cell points over extension fields of K, then reduce
        pts = []
        for lab, mult, g, rule in cells:
            if g is None:
                pts.append((lab, mult, None))
                continue
            roots = []
            for h, _ in g.factor():
                if h.degree() == 1:
                    roots.append((K, -h[0] / h[1]))
                else:
                    L = K.extension(h, "w")
                    rs = [r for r, _ in h.change_ring(L).roots()]
                    assert len(rs) == h.degree(), "factor does not split in its stem field"
                    roots += [(L, r) for r in rs]
            for L, xi in roots:
                    AL, BL, CL = [pol.change_ring(L) if L is not K else pol for pol in (A, B, C)]
                    if rule == "zero":
                        eta = -BL(xi) / AL(xi)
                    elif rule == "one":
                        eta = (CL(xi) - BL(xi)) / AL(xi)
                    elif rule == "one_reflect":
                        eta = -BL(xi) / AL(xi)
                    else:
                        # pole: of the two points over xi, the one where A y + B does not vanish
                        fx = (xi ** 3 + a[3] * xi + a[4])
                        cand = None
                        if fx.is_square():
                            r = fx.sqrt()
                            for s in (r, -r):
                                if AL(xi) * s + BL(xi) != 0:
                                    cand = s
                                    break
                        if cand is None:
                            raise RuntimeError("pole y not in field")
                        eta = cand
                    pts.append((lab, mult, (L, xi, eta)))
        # reduction: map to the minimal model; distinctness via valuations of x of differences
        red = []
        for lab, mult, data in pts:
            if data is None:
                red.append((lab, mult, None))
                continue
            L, xi, eta = data
            if L is K:
                EL, isoL, PL = Emin, iso, P
                Q = E(xi, eta)
            else:
                EL_src = E.base_extend(L)
                EL = Emin.base_extend(L)
                isoL = EL_src.isomorphism_to(EL)
                PL = L.primes_above(P)[0]
                Q = EL_src(xi, eta)
            Qm = isoL(Q) if L is not K else iso(Q)
            red.append((lab, mult, (L, Qm, PL)))
        # pairwise: two points have the same reduction iff their difference reduces to O
        # (work in a common field when needed: compare only K-rational ones directly; others via their own field)
        clashes = []
        for i in range(len(red)):
            for j in range(i + 1, len(red)):
                li, mi, di = red[i]
                lj, mj, dj = red[j]
                def to_O(d):
                    if d is None:
                        return True
                    L, Qm, PL = d
                    return Qm.is_zero() or Qm[0].valuation(PL) < 0
                if di is None or dj is None:
                    other = dj if di is None else di
                    if to_O(other):
                        clashes.append((li, mi, lj, mj))
                    continue
                Li, Qi, Pi = di
                Lj, Qj, Pj = dj
                if Li is K and Lj is K:
                    D = Qi - Qj
                    if D.is_zero() or D[0].valuation(P) < 0:
                        clashes.append((li, mi, lj, mj))
                elif Li is Lj:
                    D = Qi - Qj
                    if D.is_zero() or D[0].valuation(Pi) < 0:
                        clashes.append((li, mi, lj, mj))
                else:
                    # one point over K, the other over an extension L: move the K-point into L
                    Lx, Qx, Px, Qk = (Li, Qi, Pi, Qj) if Li is not K else (Lj, Qj, Pj, Qi)
                    ELx = Qx.curve()
                    Qk_L = ELx([Lx(c) for c in Qk.xy()])
                    D = Qx - Qk_L
                    if D.is_zero() or D[0].valuation(Px) < 0:
                        clashes.append((li, mi, lj, mj))
        out["clashes"] = clashes
        out["result"] = "GOOD reduction" if not clashes else "bad (cells collide)"
        print("  P above 7:", out, flush=True)


for k in (5, 7, 8):
    analyse(k)
