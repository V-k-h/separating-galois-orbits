"""Certified wreath recursions of Belyi-extending maps (sage -python certified_words.py [census|library|singerman|all]).

monodromy.wreath_recursion computes, for a Belyi-extending map phi = N/D of degree m, the permutations p_i and
the words w_{i,j} in pi_1(P^1 - {0,1,oo}, 1/2) by floating-point path tracking.  Here we recompute them with
interval (ball) arithmetic, so that every step is a proof:

  * Tracking.  For a parameter interval S = [s_a, s_b] on the loop g_i (monodromy.gen_path), W = g_i(S) is
    enclosed in a complex ball.  For each root j we choose a box X_j and apply Krawczyk's test to
    f_w(z) = N(z) - w D(z): with Y ~ 1/f'(c), if  K = c - Y f(c; W) + (1 - Y f'(X; W))(X - c)  lies in the
    interior of X and |1 - Y f'(X; W)| < 1, then for every w in W the box X contains exactly one zero, which is
    simple (the map x -> x - Y f_w(x) sends X into K and is a contraction).  The m boxes are disjoint, avoid 0
    and 1, and the leading coefficient of f_w does not vanish on W, so they carry all m roots.  Small certified
    boxes for the roots at s_a and s_b lie in X_j, so the root path over S stays in X_j and joins them.
  * Words.  X_j is convex and avoids 0 and 1, so the root path over S is homotopic, in C - {0,1} and rel
    endpoints, to the straight segment between its endpoints.  A segment crosses the line Re z = a (a = 0, 1)
    iff its endpoints lie on different sides (decided by the small boxes), and then it crosses inside
    X_j, whose intersection with that line lies on one side of a (X_j avoids a); only crossings with Im z < 0
    are letters, as in monodromy._crossings.  The connecting paths pi_j = [b, b + 0.3i] + [b + 0.3i, y_j] are
    treated the same way, with the crossing height enclosed by ball arithmetic.

The output is compared with the stored numerical recursions, after labelling the fibre over b = 1/2 in the
order of monodromy.fibre.  Writes data/certified_words.json.
"""
import json
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, ComplexBallField, PolynomialRing, RealBallField  # noqa: E402

from monodromy import B, LIFT, fibre, reduce_word  # noqa: E402

PREC = 128
CB = ComplexBallField(PREC)
RB = RealBallField(PREC)
PI = RB.pi()
I = CB.gen(0)


# ------------------------------------------------------------------ balls

def qf(x):
    """The exact rational value of a float.  (Sage's QQ(float) returns a nearby rational of small height, which is
    not the value of the float.)"""
    n, d = float(x).as_integer_ratio()
    return QQ(n) / QQ(d)


def box(c, r):
    """A ball enclosure of the complex box [Re c +- r] x [Im c +- r] (c a Python complex, r a float); a float is
    exact in RB, and add_error rounds the radius up."""
    return CB(RB(float(c.real)).add_error(float(r)), RB(float(c.imag)).add_error(float(r)))


def path_ball(i, sa, sb):
    """Enclosure of g_i([sa, sb]); the parameter interval is enclosed by the hull of the exact balls RB(sa), RB(sb)."""
    s = RB(float(sa)).union(RB(float(sb)))
    if i == 0:
        return CB(0.5) * (2 * PI * I * s).exp()
    return 1 + CB(0.5) * (I * (PI + 2 * PI * s)).exp()


def path_point(i, s):
    s = float(s)
    if i == 0:
        return 0.5 * np.exp(2j * np.pi * s)
    return 1 + 0.5 * np.exp(1j * (np.pi + 2 * np.pi * s))


def horner(coeffs, z):
    """coeffs lowest degree first (balls), z a ball."""
    acc = CB(0)
    for c in reversed(coeffs):
        acc = acc * z + c
    return acc


def taylor_shift(coeffs, c):
    """Coefficients (lowest first) of p(c + d) in d, for p with ball coefficients (an enclosure of the exact ones)."""
    a = list(coeffs)
    n = len(a)
    for i in range(n - 1):
        for j in range(n - 2, i - 1, -1):
            a[j] = a[j] + c * a[j + 1]
    return a


def centred(coeffs, z):
    """An enclosure of {p(x) : x in z}: Horner's scheme for p(c + d) in d = z - c, c the centre of z.  This avoids
    most of the overestimation of Horner's scheme on a box."""
    if z.rad() == 0 or len(coeffs) < 3:
        return horner(coeffs, z)
    c = CB(z.mid())
    return horner(taylor_shift(coeffs, c), z - c)


class Map:
    def __init__(self, num, den):
        """num, den: coefficient lists, lowest degree first, entries convertible to CB (QQ, QQbar, number field
        elements under a chosen embedding given as CB balls)."""
        self.exact = (list(num), list(den))
        self.N = [CB(c) for c in num]
        self.D = [CB(c) for c in den]
        self.n = max(len(self.N), len(self.D)) - 1
        self.Nd = [k * self.N[k] for k in range(1, len(self.N))]
        self.Dd = [k * self.D[k] for k in range(1, len(self.D))]
        self.Nc = [complex(c.mid()) for c in self.N]
        self.Dc = [complex(c.mid()) for c in self.D]

    def f(self, z, w):
        return horner(self.N, z) - w * horner(self.D, z)

    def df(self, z, w):
        return centred(self.Nd, z) - w * centred(self.Dd, z)

    def lead(self, w):
        a = self.N[self.n] if len(self.N) > self.n else CB(0)
        b = self.D[self.n] if len(self.D) > self.n else CB(0)
        return a - w * b

    # floating point helpers
    def fc(self, z, w):
        return np.polyval(self.Nc[::-1], z) - w * np.polyval(self.Dc[::-1], z)

    def dfc(self, z, w):
        dn = [k * self.Nc[k] for k in range(1, len(self.Nc))][::-1] or [0]
        dd = [k * self.Dc[k] for k in range(1, len(self.Dc))][::-1] or [0]
        return np.polyval(dn, z) - w * np.polyval(dd, z)

    def newton(self, z, w, it=60):
        for _ in range(it):
            dz = self.fc(z, w) / self.dfc(z, w)
            z = z - dz
            if abs(dz) < 1e-15 * max(1.0, abs(z)):
                break
        return z


def krawczyk(F, c, r, W):
    """True if box(c, r) contains exactly one (simple) zero of f_w for every w in W."""
    X = box(c, r)
    Cb = CB(c)
    y = 1 / complex(F.dfc(c, complex(W.mid())))
    Y = CB(y)
    M = 1 - Y * F.df(X, W)
    if not (M.abs() < 1):
        return False
    K = Cb - Y * F.f(Cb, W) + M * (X - Cb)
    re, im = K.real(), K.imag()
    cr, ci, rr = qf(c.real), qf(c.imag), qf(r)
    return bool(QQ(re.lower()) > cr - rr and QQ(re.upper()) < cr + rr and
                QQ(im.lower()) > ci - rr and QQ(im.upper()) < ci + rr)


def refine(F, z, w_ball, it=6):
    """Newton's method in ball arithmetic (midpoints only) at the centre of w_ball.  Near clustered roots the
    floating-point evaluation of f loses most of its digits, and so does floating-point Newton; this gives the
    root to about the precision of a float."""
    Z = CB(complex(z))
    Wc = CB(w_ball.mid())
    for _ in range(it):
        dfz = (horner(F.Nd, Z) - Wc * horner(F.Dd, Z)) if hasattr(F, "Nd") else F.df(Z, Wc)   # Map / pencil
        dz = F.f(Z, Wc) / dfz
        Z = CB(Z.mid() - dz.mid())
    return complex(Z.mid())


def point_box(F, z, w_ball, wc):
    """A small certified box around the zero near z of f_w, for w in the (tiny) ball w_ball.  The centre is the
    floating-point Newton approximation, or, if no radius works with it, the ball-arithmetic refinement."""
    z = F.newton(z, wc)
    for zc in (z, None):
        if zc is None:
            zc = refine(F, z, w_ball)
        for r in (1e-15, 1e-13, 1e-10):
            rr = max(r, 1e-30) * max(1.0, abs(zc)) + 4.0 ** (-PREC // 2)
            if krawczyk(F, zc, rr, w_ball):
                return zc, rr
    return None


def inside(c1, r1, c2, r2):
    """box(c1, r1) inside box(c2, r2) (exact rational comparison)."""
    a = [Fraction(v) for v in (c1.real, c1.imag, r1, c2.real, c2.imag, r2)]
    return (a[3] - a[5] < a[0] - a[2] and a[0] + a[2] < a[3] + a[5] and
            a[4] - a[5] < a[1] - a[2] and a[1] + a[2] < a[4] + a[5])


def disjoint(boxes):
    for i in range(len(boxes)):
        for j in range(i + 1, len(boxes)):
            (c1, r1), (c2, r2) = boxes[i], boxes[j]
            if not (abs(Fraction(c1.real) - Fraction(c2.real)) > Fraction(r1) + Fraction(r2) or
                    abs(Fraction(c1.imag) - Fraction(c2.imag)) > Fraction(r1) + Fraction(r2)):
                return False
    return True


def avoids(c, r, a):
    return abs(Fraction(c.real) - a) > Fraction(r) or abs(Fraction(c.imag)) > Fraction(r)


def side(c, r, a, over=None):
    """-1 / +1 if box(c, r) lies left / right of Re z = a, else 0.  `over` = {a: +1} for a fibre point proved to
    lie ON the line Re z = a; it is then counted on the right, i.e. the cut is deformed slightly to its left near
    that point (away from b and from the crossing point of g0 or g1 with the cut, so the identification of
    pi_1 with F_2 is unchanged)."""
    if over and a in over:
        return over[a]
    x = Fraction(c.real) - a
    if x > Fraction(r):
        return 1
    if x < -Fraction(r):
        return -1
    return 0


def letters_segment(Xc, Xr, pa, pb, oa=None, ob=None):
    """Cut letters of the root path inside box (Xc, Xr) from the root in box pa to the root in box pb, in the order
    of the crossings along the segment: a segment that crosses both lines Re z = 0 and Re z = 1 runs from the left
    of 0 to the right of 1 (crossing 0 first) or from the right of 1 to the left of 0 (crossing 1 first)."""
    out = []
    order = ((0, 1), (1, 2))
    if side(*pa, 1, oa) > 0:
        order = ((1, 2), (0, 1))
    for a, letter in order:
        if not (abs(Fraction(Xc.real) - a) <= Fraction(Xr)):
            continue                              # X does not meet Re z = a
        sa, sb = side(*pa, a, oa), side(*pb, a, ob)
        if sa == 0 or sb == 0:
            raise ArithmeticError("endpoint side undecided")
        if sa == sb:
            continue
        if oa and a in oa or ob and a in ob:
            # an endpoint is a fibre point on the line: the crossing is at that point (or inside X), on its side
            pt = pa if (oa and a in oa) else pb
            below = Fraction(pt[0].imag) < -Fraction(pt[1])
            assert below or Fraction(pt[0].imag) > Fraction(pt[1])
            if abs(Fraction(Xc.imag)) > Fraction(Xr):
                assert (Xc.imag < 0) == below
            if below:
                out.append(letter if sa < 0 else -letter)
            continue
        assert abs(Fraction(Xc.imag)) > Fraction(Xr)   # X avoids a, so X meets the line on one side of a
        if Xc.imag < 0:
            out.append(letter if sa < 0 else -letter)
    return out


def letters_connector(y_box, over=None):
    """Letters of the segment [b + 0.3i, y] (y in a small box), in that direction."""
    q = complex(B + LIFT)
    yc, yr = y_box
    Y = box(yc, yr)
    out = []
    for a, letter in ((0, 1), (1, 2)):
        sq = 1 if q.real > a else -1
        sy = side(yc, yr, a, over)
        if sy == 0:
            raise ArithmeticError("connector endpoint side undecided")
        if sy == sq:
            continue
        lam = (RB(a) - RB(q.real)) / (Y.real() - RB(q.real))
        h = RB(q.imag) + lam * (Y.imag() - RB(q.imag))
        if h < 0:
            out.append(letter if sq < 0 else -letter)
        elif not (h > 0):
            raise ArithmeticError("connector passes too close to a cut point")
    return out


def track_loop(F, i, start, h0=1 / 64, hmin=1e-7, overrides=None, fib=None, letters=True):
    """Certified continuation of the fibre (list of small boxes at s = 0) along g_i.
    Returns (end boxes in the order of `start`, list of letter lists per root).  With letters=False only the
    permutation is certified: the boxes need not avoid 0 and 1 and no cut letters are recorded (for Belyi maps,
    whose source points 0 and 1 are not special)."""
    m = len(start)
    overrides = overrides or [None] * m
    cur = list(start)
    cur_over = list(overrides)
    words = [[] for _ in range(m)]
    s, h = 0.0, h0
    while s < 1.0:
        h = min(h, 1.0 - s)
        sb = s + h
        ok = False
        if h >= hmin:
            W = path_ball(i, s, sb)
            wmid = path_point(i, (s + sb) / 2)
            wend = path_point(i, sb)
            if F.lead(W).contains_zero():
                raise ArithmeticError("leading coefficient vanishes on the path")
            cand = []
            for (c0, r0) in cur:
                zm = F.newton(c0, wmid)
                ze = F.newton(zm, wend)
                r = 1.5 * max(abs(zm - c0), abs(ze - zm)) + 2 * r0 + 1e-12
                cand.append((zm, r, ze))
            boxes = [(zm, r) for zm, r, _ in cand]
            if (all(r < 0.2 * max(1.0, abs(c)) for c, r in boxes) and disjoint(boxes) and
                    (not letters or all(avoids(c, r, 0) and avoids(c, r, 1) for c, r in boxes)) and
                    all(krawczyk(F, c, r, W) for c, r in boxes)):
                endb = []
                Wend = path_ball(i, sb, sb)
                for (zm, r, ze) in cand:
                    pb = point_box(F, ze, Wend, wend)
                    if pb is None:
                        break
                    endb.append(pb)
                if len(endb) == m and all(inside(cur[j][0], cur[j][1], *boxes[j]) and inside(endb[j][0], endb[j][1], *boxes[j])
                                          for j in range(m)):
                    end_over = [None] * m
                    if not letters:
                        segs, ok = [[] for _ in range(m)], True
                    elif sb >= 1.0:
                        for j in range(m):
                            hits = [k for k in range(m) if not disjoint([endb[j], fib[k]])]
                            if len(hits) == 1:
                                end_over[j] = overrides[hits[0]]
                    if letters:
                        try:
                            segs = [letters_segment(boxes[j][0], boxes[j][1], cur[j], endb[j], cur_over[j],
                                                    end_over[j]) for j in range(m)]
                            ok = True
                        except ArithmeticError:
                            ok = False
        if not ok:
            if DEBUG and h < 1e-5 and h >= hmin:
                _debug_step(F, i, s, sb, cur, cand, boxes)
            h /= 2
            if h < hmin:
                raise ArithmeticError("step size underflow at s = %g on g%d" % (s, i))
            continue
        for j in range(m):
            words[j].extend(segs[j])
        cur = endb
        cur_over = end_over
        s = sb
        h *= 1.5
    return cur, words


DEBUG = bool(os.environ.get("CW_DEBUG"))


def _debug_step(F, i, s, sb, cur, cand, boxes):
    W = path_ball(i, s, sb)
    print("step [%.9f, %.9f] on g%d fails:" % (s, sb, i), flush=True)
    print("  caps", [k for k, (c, r) in enumerate(boxes) if not r < 0.2 * max(1.0, abs(c))],
          "disjoint", disjoint(boxes), "krawczyk fails", [k for k, (c, r) in enumerate(boxes) if not krawczyk(F, c, r, W)])
    for k, ((c0, r0), (zm, r, ze)) in enumerate(zip(cur, cand)):
        print("  root %d: c0 %.6g%+.6gj r0 %.2e  zm %.6g%+.6gj r %.2e |ze-zm| %.2e" % (
            k, c0.real, c0.imag, r0, zm.real, zm.imag, r, abs(ze - zm)), flush=True)


def certified_perms(F, order_points):
    """Certified monodromy (perm_0, perm_1) of a Belyi map along g_0, g_1, with the fibre over b labelled like
    `order_points` (floats); no cut letters.  An end box contains exactly one root, the fibre boxes are disjoint and
    each contains exactly one root, so an end box meeting exactly one fibre box contains that box's root."""
    wb = path_ball(0, 0.0, 0.0)
    fib = []
    for z in order_points:
        pb = point_box(F, complex(z), wb, B)
        assert pb is not None, "fibre point not certified"
        fib.append(pb)
    assert len(fib) == F.n and disjoint(fib), "fibre not separated"
    perms = []
    for i in (0, 1):
        end, _ = track_loop(F, i, fib, letters=False)
        perm = []
        for (c, r) in end:
            hits = [k for k, (c2, r2) in enumerate(fib) if not disjoint([(c, r), (c2, r2)])]
            assert len(hits) == 1, "end point matches %d fibre points" % len(hits)
            perm.append(hits[0])
        assert sorted(perm) == list(range(F.n)), "not a permutation"
        perms.append(tuple(perm))
    return perms


def certified_recursion(F, order_points):
    """Certified (perm_i, words_i) for i = 0, 1, with the fibre labelled like `order_points` (floats)."""
    wb = path_ball(0, 0.0, 0.0)            # = b = 1/2
    fib = []
    for z in order_points:
        pb = point_box(F, complex(z), wb, B)
        assert pb is not None, "fibre point not certified"
        fib.append(pb)
    assert len(fib) == F.n and disjoint(fib), "fibre not separated"
    overrides = [on_lines(F, p) for p in fib]
    conn = [letters_connector(p, o) for p, o in zip(fib, overrides)]
    rec = []
    for i in (0, 1):
        end, lifted = track_loop(F, i, fib, overrides=overrides, fib=fib)
        perm = []
        for j, (c, r) in enumerate(end):
            hits = [k for k, (c2, r2) in enumerate(fib) if not disjoint([(c, r), (c2, r2)])]
            assert len(hits) == 1, "end point matches %d fibre points" % len(hits)
            perm.append(hits[0])
        words = []
        for j in range(len(fib)):
            w = conn[j] + lifted[j] + [-a for a in reversed(conn[perm[j]])]
            words.append(reduce_word(w))
        rec.append((tuple(perm), words))
    return rec


def on_lines(F, pb):
    """{a: +1} for a in {0, 1} such that the fibre point in box pb lies exactly on Re z = a (proved in QQbar);
    raises if its side is undecided but it is not on the line.  The fibre point is the unique root of
    num - den/2 in the open rational square of pb (Krawczyk), and it is selected by exact comparisons."""
    out = {}
    for a in (0, 1):
        if side(*pb, a) != 0:
            continue
        from sage.all import QQbar, PolynomialRing as PR
        R = PR(QQbar, "x")
        num, den = F.exact
        P = R([QQbar(c) for c in num]) - QQbar(1) / 2 * R([QQbar(c) for c in den])
        roots = [r for r, _ in P.roots(QQbar)]
        c, rad = pb
        cr, ci, rr = qf(c.real), qf(c.imag), qf(rad)
        inside = [t for t in roots if cr - rr < t.real() < cr + rr and ci - rr < t.imag() < ci + rr]
        if len(inside) != 1:
            raise ArithmeticError("%d roots in the certified box of a fibre point" % len(inside))
        r = inside[0]
        if r.real() == a:
            out[a] = 1
        else:
            raise ArithmeticError("fibre point side undecided but not on the line")
    return out


def from_rational(phi):
    """Map and float coefficients (highest first, as used by the numerical code) of phi in QQ(z)."""
    N, D = phi.numerator(), phi.denominator()
    return Map(N.list(), D.list()), np.array([complex(c) for c in reversed(N.list())]), \
        np.array([complex(c) for c in reversed(D.list())])


def relabelling(mine, st):
    """A permutation s of the fibre with st = mine relabelled by s (point j of `mine` is point s[j] of `st`), or
    None.  Relabelling the fibre conjugates the pulled-back monodromy by a permutation, so it does not change the
    pulled-back dessins."""
    from itertools import permutations
    m = len(mine[0][0])
    for s in permutations(range(m)):
        ok = True
        for (p, ws), (q, vs) in zip(mine, st):
            if any(q[s[j]] != s[p[j]] or vs[s[j]] != ws[j] for j in range(m)):
                ok = False
                break
        if ok:
            return list(s)
    return None


def compare(name, phi_or_map, num, den, stored, normalise=True, up_to_relabelling=False):
    F = phi_or_map
    if normalise:
        s = max(np.abs(num).max(), np.abs(den).max())
        num, den = num / s, den / s
    ys = fibre(num, den, B)
    rec = certified_recursion(F, ys)
    st = [(tuple(int(x) for x in p), [list(w) for w in ws]) for p, ws in stored]
    mine = [(tuple(p), [list(w) for w in ws]) for p, ws in rec]
    out = dict(name=name, degree=F.n, agree=mine == st, certified=[[list(p), w] for p, w in rec],
               stored=[[list(p), w] for p, w in st])
    if up_to_relabelling and not out["agree"]:
        s = relabelling(mine, st)
        out["agree"] = s is not None
        out["relabelling"] = s
    return out


# ------------------------------------------------------------------ the three families of maps

def census_maps():
    import sympy as sp
    from belyi_extending import MAPS
    stored = json.load(open(os.path.join(HERE, "..", "data", "wreath_recursions.json")))
    R = PolynomialRing(QQ, "z")
    out = []
    for name, expr in MAPS.items():
        n, d = sp.fraction(sp.together(expr))
        z = sp.Symbol("z")
        cn = [QQ(str(c)) for c in sp.Poly(n, z).all_coeffs()][::-1]
        cd = [QQ(str(c)) for c in sp.Poly(d, z).all_coeffs()][::-1]
        F = Map(cn, cd)
        num = np.array([complex(c) for c in sp.Poly(n, z).all_coeffs()])
        den = np.array([complex(c) for c in sp.Poly(d, z).all_coeffs()])
        # belyi_extending.recursion does not normalise
        r = compare(name, F, num, den, stored[name], normalise=False)
        print("census", name, "degree", r["degree"], "agree" if r["agree"] else "DISAGREE", flush=True)
        out.append(r)
    _ = R
    return out


class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


def library_maps(shard=0, nshards=1, limit=None):
    """The library maps k = shard mod nshards; `limit` (seconds, env CW_LIMIT) caps the time per map.  The library
    recursions were stored with the fibre over b in an order that is not always the one of monodromy.fibre, so they
    are compared up to relabelling of the fibre (which does not change the pulled-back dessins)."""
    import signal
    import time
    limit = limit or int(os.environ.get("CW_LIMIT", "0"))
    lib = json.load(open(os.path.join(HERE, "..", "data", "map_library.json")))
    R = PolynomialRing(QQ, "z")
    Fz = R.fraction_field()
    out = []
    signal.signal(signal.SIGALRM, _alarm)
    for k, m in enumerate(lib):
        if k % nshards != shard:
            continue
        phi = Fz(m["phi"])
        F, num, den = from_rational(phi)
        t0 = time.time()
        if limit:
            signal.alarm(limit)
        try:
            r = compare("lib%d" % k, F, num, den, m["recursion"], normalise=True, up_to_relabelling=True)
        except (ArithmeticError, AssertionError) as e:
            r = dict(name="lib%d" % k, degree=F.n, agree=False, error=str(e))
        except Timeout:
            r = dict(name="lib%d" % k, degree=F.n, agree=False, error="timeout %ds" % limit)
        finally:
            signal.alarm(0)
        r.update(source=m["source"], points=m["points"], phi=m["phi"], seconds=round(time.time() - t0, 1))
        out.append(r)
        print("library", k, m["source"], m["points"], "%.0fs" % r["seconds"],
              ("agree" + (" up to relabelling" if r.get("relabelling") else "")) if r["agree"]
              else "DISAGREE %s" % r.get("error", ""), flush=True)
    return out


def singerman_maps():
    """All realisations of Singerman's inclusions used in singerman.py, with exact (algebraic) Moebius maps."""
    import signal
    import time
    from sage.all import QQbar, Infinity, number_field_elements_from_algebraics
    import singerman as S
    from monodromy import wreath_recursion
    limit = int(os.environ.get("CW_LIMIT", "0"))
    signal.signal(signal.SIGALRM, _alarm)
    out = []
    for fam in S.FAMILIES:
        src, cone = S.FAMILIES[fam]
        for f in S.exact_maps(src):
            n, d = f.numerator(), f.denominator()
            deg = max(n.degree(), d.degree())
            pts = {}
            for lab, poly in (("0", n), ("1", n - d), ("oo", d)):
                for g, e in poly.factor():
                    for rt, _ in g.roots(QQbar):
                        pts.setdefault((lab, e), []).append(rt)
                if deg - poly.degree() > 0:
                    pts.setdefault((lab, deg - poly.degree()), []).append(Infinity)
            avail = []
            for t in set(cone):
                assert len(pts[t]) == cone.count(t)
                avail += [(t, p) for p in pts[t]]
            from itertools import permutations
            fin = [c for _, c in avail if c is not Infinity]
            Lf, elts, hom = number_field_elements_from_algebraics(fin, minimal=True)
            tolf = dict(zip([id(c) for c in fin], elts))
            for (t0, c0), (t1, c1), (ti, ci) in permutations(avail, 3):
                # exact composite f((a z + b)/(c z + d)) over a number field containing the cone points
                M = S.mobius_inv(*(None if c is Infinity else Lf(tolf[id(c)]) for c in (c0, c1, ci)))
                M = [Lf(x) for x in M]
                Rq = PolynomialRing(Lf, "z")
                zq = Rq.gen()
                a, b, c, dd = M
                num_q = sum(Lf(co) * (a * zq + b) ** k * (c * zq + dd) ** (deg - k) for k, co in enumerate(n.list()))
                den_q = sum(Lf(co) * (a * zq + b) ** k * (c * zq + dd) ** (deg - k) for k, co in enumerate(d.list()))
                F = Map([hom(x) for x in num_q.list()], [hom(x) for x in den_q.list()])
                Mc = [complex(hom(x)) for x in M]
                numf, denf = S.compose_numeric(f, tuple(Mc))
                _, rec_num = wreath_recursion(numf, denf)
                name = "%s %s" % (fam.split(":")[0], (t0, t1, ti))
                t_start = time.time()
                if limit:
                    signal.alarm(limit)
                try:
                    ys = fibre(numf, denf, B)
                    rec = certified_recursion(F, ys)
                    st = [(tuple(int(x) for x in p), [list(w) for w in ws]) for p, ws in rec_num]
                    mine = [(tuple(p), [list(w) for w in ws]) for p, ws in rec]
                    r = dict(name=name, source=src, degree=F.n, agree=mine == st,
                             certified=[[list(p), w] for p, w in rec], stored=[[list(p), w] for p, w in st])
                except (ArithmeticError, AssertionError) as e:
                    r = dict(name=name, source=src, degree=F.n, agree=False, error=str(e))
                except Timeout:
                    r = dict(name=name, source=src, degree=F.n, agree=False, error="timeout %ds" % limit)
                finally:
                    signal.alarm(0)
                r["seconds"] = round(time.time() - t_start, 1)
                print("singerman", name, src, "%.0fs" % r["seconds"],
                      "agree" if r["agree"] else "DISAGREE %s" % r.get("error", ""), flush=True)
                out.append(r)
    _ = number_field_elements_from_algebraics
    return out


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    tag = which if which != "library" or len(sys.argv) < 4 else "library_%s" % sys.argv[2]
    path = os.path.join(HERE, "..", "data", "certified_words.json" if which == "all" else "certified_words_%s.json" % tag)
    res = {}
    if which in ("census", "all"):
        res["census"] = census_maps()
    if which in ("singerman", "all"):
        res["singerman"] = singerman_maps()
    if which in ("library", "all"):
        res["library"] = library_maps(*(int(a) for a in sys.argv[2:4])) if len(sys.argv) > 3 else library_maps()
    json.dump(res, open(path, "w"), indent=0)
    for k, v in res.items():
        print(k, ":", sum(r["agree"] for r in v), "of", len(v), "certified and equal to the stored recursion")


if __name__ == "__main__":
    main()
