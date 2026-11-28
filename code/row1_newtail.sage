# Row 1 (8T50-5.2.1_5.2.1_3.3.1.1) at p = 7: detect a new tail over t = 4 (mod 7).
# For each orbit (one Belyi map over its field of moduli K) and each prime P of K above 7, compute the
# multiset of valuations v_P(x_i - x_j) (normalised v(7) = 1) of the 28 differences of the 8 roots of
# N(x) - t D(x), for t = 2, ..., 6. A new tail attached over t = 4 shows up as a change of this
# multiset at t = 4 only (for the Q-rational bad dessin: all 28 differences become 9/8).
# Run: sage row1_newtail.sage  (output in data/row1_newtail.log)
import sys
sys.path.insert(0, ".")
from belyidb_maps import raw_maps, sage_map
from fractions import Fraction

NAME = "8T50-[10,10,3]-521-521-3311-g0"


def newton(coeffs, val):
    pts = [(i, val(c)) for i, c in enumerate(coeffs) if c != 0]
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    out = {}
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        s = Fraction(y1 - y2) / (x2 - x1)
        out[s] = out.get(s, 0) + (x2 - x1)
    return out


seen = set()
for rec in raw_maps(NAME):
    key = (str(rec["field"]), rec["expr"].replace("nu%d" % rec["index"], "nu"))
    if key in seen:
        continue
    seen.add(key)
    K, f = sage_map(rec)
    N, D = f.numerator(), f.denominator()
    primes = [None] if K is QQ else K.primes_above(7)
    for P in primes:
        if P is None:
            e = 1
            val = lambda c: Fraction(int(QQ(c).valuation(7)))
            lab = "Q"
        else:
            e = int(P.ramification_index())
            val = lambda c, P=P, e=e: Fraction(int(K(c).valuation(P)), e)
            lab = "deg %d, e=%d f=%d" % (K.degree(), e, P.residue_class_degree())
        row = []
        for tv in [2, 3, 4, 5, 6]:
            F = N - tv * D
            Rw = PolynomialRing(K, "w")
            w = Rw.gen()
            Rxw = PolynomialRing(Rw, "x")
            X = Rxw.gen()
            A = Rxw([Rw(c) for c in F.list()])
            B = sum(Rw(c) * (X + w) ** k for k, c in enumerate(F.list()))
            r = A.resultant(B)
            r = Rw(r)
            k0 = F.degree()
            cl = r.list()[k0:]               # divide by w^8 (the diagonal pairs)
            sl = newton(cl, val)
            pairs = {str(s): m // 2 for s, m in sorted(sl.items())}
            row.append("t=%d %s" % (tv, pairs))
        print("map %d (%s):" % (rec["index"], lab), " | ".join(row), flush=True)
