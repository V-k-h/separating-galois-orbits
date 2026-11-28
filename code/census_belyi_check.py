"""Exact check that every stored map of the 88 census passports is a Belyi map (sage -python census_belyi_check.py).

Guillemot-Voight certify the monodromy of the stored LMFDB maps along loops around 0 and 1, but do not check that the
maps are unramified outside {0, 1, oo}.  We check this exactly.

* Genus 0, phi = N/D in K(x) of degree d.  By Riemann-Hurwitz phi is a Belyi map iff the fibres over 0, 1, oo contain
  d + 2 distinct points in all.  The fibre over 0 has deg(N / gcd(N, N')) affine points, plus x = oo if deg N < d;
  likewise for N - D and D.
* Genus 1 and 2, X: y^2 + h(x) y = f(x) (Weierstrass, resp. hyperelliptic model).  Reduce N - t D modulo the equation
  to A_t(x) y + B_t(x); its norm B^2 - h A B - f A^2, divided by the factor G(x) common to all t, is a polynomial
  F_t(x) of degree d whose roots are the x-coordinates of the fibre over t, each with multiplicity the sum of the
  multiplicities of the points above it.  For t outside {0, 1} with disc(t) lead(t) != 0 the fibre has d distinct
  points.  For each root t0 of disc * lead outside {0, 1} we check over K(t0): lead(t0) != 0, and every multiple root
  x0 of F_t0 is double with A_t0(x0) = B_t0(x0) = 0 and h(x0)^2 + 4 f(x0) != 0, so that it comes from two distinct
  points of the fibre, each simple (x is a local coordinate there).  Then phi is unramified outside {0, 1, oo}.
  (This is code/genus1_belyi_check.py for a general model y^2 + h y = f.)

Writes data/census_belyi_check.json and .log.
"""
import json
import os
import re
import signal
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, Integer, NumberField, PolynomialRing, RealNumber, gcd  # noqa: E402
from sage.repl.preparse import preparse  # noqa: E402

from belyidb_maps import path_of, raw_maps, sage_map  # noqa: E402
from genus1_monodromy import split_top  # noqa: E402

DATA = os.path.join(HERE, "..", "data")


class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


# ------------------------------------------------------------------ genus 0

def genus0(K, f, d):
    N, D = f.numerator(), f.denominator()
    assert max(N.degree(), D.degree()) == d, "degree"

    def points(P):
        sq = P // gcd(P, P.derivative())
        return sq.degree() + (1 if P.degree() < d else 0)
    n = points(N) + points(N - D) + points(D)
    return n == d + 2, "fibres over 0, 1, oo have %d points (Belyi iff %d)" % (n, d + 2)


# ------------------------------------------------------------------ genus 1 and 2

def curve_maps(name, genus):
    """[(index, K, h, f, expr)] with h, f as strings in x (field generator nu)."""
    lines = open(path_of(name)).read().splitlines()
    fields, curves, maps = {}, {}, {}
    i = 0
    while i < len(lines):
        ln = lines[i].strip()
        m = re.match(r"^K(\d+)<nu\d+> := NumberField\(Polynomial\(\[RationalField\(\) \| ([^\]]*)\]\)\);$", ln)
        if m:
            fields[int(m.group(1))] = [c.strip() for c in m.group(2).split(",")]
        m = re.match(r"^K(\d+)<nu\d+> := RationalsAsNumberField\(\);$", ln)
        if m:
            fields[int(m.group(1))] = None
        if genus == 1:
            m = re.match(r"^aInvs(\d+) := \[(.*)$", ln)
            if m:
                buf = ln
                while not buf.rstrip().endswith("];"):
                    i += 1
                    buf += lines[i].strip()
                curves[int(m.group(1))] = ("ainvs", buf[buf.index("[") + 1:buf.rindex("]")])
        else:
            m = re.match(r"^X(\d+) := HyperellipticCurve\((.*)$", ln)
            if m:
                buf = ln
                while not buf.rstrip().endswith(");"):
                    i += 1
                    buf += lines[i].strip()
                curves[int(m.group(1))] = ("hyp", buf[buf.index("(") + 1:buf.rindex(")")])
        m = re.match(r"^phi(\d+) := KX\d+!\(", ln)
        if m:
            buf = ln
            while not buf.rstrip().endswith(");"):
                i += 1
                buf += lines[i].strip()
            maps[int(m.group(1))] = buf[buf.index("!(") + 1:].rstrip()[:-1]
        i += 1
    return [(k, fields[k], curves[k], maps[k]) for k in sorted(maps) if k in curves]


def field(coeffs):
    if coeffs is None:
        return QQ, QQ(1)
    poly = PolynomialRing(QQ, "s")([QQ(c) for c in coeffs])
    if poly.degree() == 1:
        return QQ, -poly[0] / poly[1]
    K = NumberField(poly, "nu")
    return K, K.gen()


def _nu(s, k):
    """BelyiDB writes the field generator as nu<k> or, in Magma style, as K.1 or K<k>.1."""
    return re.sub(r"\bK\d*\.1\b", "nu", s).replace("nu%d" % k, "nu")


def curve_data(k, fcoeffs, curve, expr):
    K, nu = field(fcoeffs)
    env = {"nu": nu, "Integer": Integer, "RealNumber": RealNumber}
    R = PolynomialRing(K, "x,y,t")
    x, y, t = R.gens()
    kind, body = curve
    if kind == "ainvs":
        a = [K(eval(preparse(_nu(c.strip(), k)), env)) for c in split_top(body)]
        h = a[0] * x + a[2]
        f = x ** 3 + a[1] * x ** 2 + a[3] * x + a[4]
    else:
        parts = split_top(body)
        assert len(parts) == 2, body
        Rt = PolynomialRing(K, "tt")
        envt = dict(env, t=Rt.gen(), x=Rt.gen())      # BelyiDB writes the curve in t or in x
        fp = Rt(eval(preparse(_nu(parts[0].strip(), k)), envt))
        hp = Rt(eval(preparse(_nu(parts[1].strip(), k)), envt))
        f = sum(c * x ** e for e, c in enumerate(fp.list()))
        h = sum(c * x ** e for e, c in enumerate(hp.list())) if hp != 0 else R(0)
    envm = dict(env, x=x, y=y)
    phi = eval(preparse(_nu(expr, k)), envm)
    return K, R, (x, y, t), h, f, R(phi.numerator()), R(phi.denominator())


def reduce_y(F, h, f, y):
    """Reduce F modulo y^2 = -h y + f to degree <= 1 in y."""
    while F.degree(y) >= 2:
        out = 0
        for (ex, ey, et), c in F.dict().items():
            mono = c * F.parent().gens()[0] ** ex * F.parent().gens()[2] ** et
            if ey >= 2:
                out += mono * y ** (ey - 2) * (-h * y + f)
            else:
                out += mono * y ** ey
        F = out
    return F


def normal_form(K, R, gens, h, f, N, D):
    """phi = N/D rewritten as (A(x) y + B(x)) / Q(x) with gcd(A, B, Q) = 1 (multiply by the conjugate of D).  Then
    over a root of Q the numerator does not vanish at both points with that x, so a double root of the fibre
    polynomial with A = B = 0 comes from two points of the fibre (and not from a base point of the pencil)."""
    x, y, t = gens
    Dc = D.subs({y: -y - h})
    num = reduce_y(N * Dc, h, f, y)
    den = reduce_y(D * Dc, h, f, y)
    assert den.degree(y) <= 0 and den != 0
    A, Bc = num.coefficient({y: 1}), num.coefficient({y: 0})
    g = gcd([c for c in (A, Bc, den) if c != 0])
    A, Bc, den = A // g, Bc // g, den // g
    return K, R, gens, h, f, A * y + Bc, den


def at_infinity(K, R, gens, h, f, N, D, genus):
    """The same curve and map in the chart X = 1/x, Y = y / x^(g+1): Y^2 + h~(X) Y = f~(X) with
    h~(X) = X^(g+1) h(1/X), f~(X) = X^(2g+2) f(1/X).  The points with x = oo become the points with X = 0."""
    x, y, t = gens
    S = PolynomialRing(K, "s")
    hs = S([h.coefficient({x: e}).constant_coefficient() for e in range(h.degree(x) + 1)]) if h != 0 else S(0)
    fs = S([f.coefficient({x: e}).constant_coefficient() for e in range(f.degree(x) + 1)])
    assert hs.degree() <= genus + 1 and fs.degree() <= 2 * genus + 2
    h2 = sum(c * x ** (genus + 1 - e) for e, c in enumerate(hs.list())) if hs != 0 else R(0)
    f2 = sum(c * x ** (2 * genus + 2 - e) for e, c in enumerate(fs.list()))
    Fr = R.fraction_field()
    sub = {x: 1 / Fr(x), y: Fr(y) / Fr(x) ** (genus + 1)}
    phi2 = Fr(N).subs(sub) / Fr(D).subs(sub)
    return K, R, gens, R(h2), R(f2), R(phi2.numerator()), R(phi2.denominator())


def model_check(K, R, gens, h, f, N, D, d):
    """The collision check in one affine chart; a drop of the x-degree (a point at x = oo in the fibre) is allowed,
    since such points are affine in the other chart."""
    x, y, t = gens
    F = reduce_y(N - t * D, h, f, y)
    A, Bc = F.coefficient({y: 1}), F.coefficient({y: 0})
    Res = Bc ** 2 - h * A * Bc - f * A ** 2
    T = PolynomialRing(K, "t")
    Xr = PolynomialRing(T, "X")

    def TX(p):
        out = Xr(0)
        for (ex, ey, et), c in p.dict().items():
            assert ey == 0
            out += c * T.gen() ** et * Xr.gen() ** ex
        return out
    Fn = TX(Res)
    # G = the factor in x common to all t-coefficients (x-coordinates of base points of the pencil)
    S = PolynomialRing(K, "X")
    deg_t = max(c.degree() for c in Fn.list() if c != 0)
    coeffs_t = [S([c[j] for c in Fn.list()]) for j in range(deg_t + 1)]
    G = gcd([c for c in coeffs_t if c != 0])
    P = [c // G for c in coeffs_t]
    Ft = sum(T.gen() ** j * Xr([T(a) for a in p.list()]) for j, p in enumerate(P) if p != 0)
    if Ft.degree() != d:
        return False, "x-degree %d of the fibre polynomial is not d = %d" % (Ft.degree(), d), 0
    hx = S([h.coefficient({x: e}).constant_coefficient() for e in range(h.degree(x) + 1)]) if h != 0 else S(0)
    fx = S([f.coefficient({x: e}).constant_coefficient() for e in range(f.degree(x) + 1)])
    dyx = hx ** 2 + 4 * fx
    if gcd(dyx, dyx.derivative()).degree() > 0:
        return False, "the model is singular", 0
    disc, lead = T(Ft.discriminant()), T(Ft.leading_coefficient())
    Ax, Bx = TX(A), TX(Bc)
    bad = []
    nfac = 0
    for q, _ in (disc * lead).factor():
        if q.degree() == 1 and (q(0) == 0 or q(1) == 0):
            continue
        nfac += 1
        L = K.extension(q, "t0") if q.degree() > 1 else K
        t0 = L.gen() if q.degree() > 1 else -q[0] / q[1]
        XL = PolynomialRing(L, "x")
        F0 = XL([c(t0) for c in Ft.list()])
        if F0 == 0:
            bad.append("fibre polynomial vanishes over a root of %s" % q)
            continue
        g = gcd(F0, F0.derivative())
        if g.degree() == 0:
            continue
        if gcd(g, g.derivative()).degree() > 0:
            bad.append("root of multiplicity > 2 over a root of %s" % q)
            continue
        A0 = XL([c(t0) for c in Ax.list()])
        B0 = XL([c(t0) for c in Bx.list()])
        if A0 % g != 0 or B0 % g != 0:
            bad.append("multiple root not from an x-collision over a root of %s" % q)
            continue
        if gcd(XL(dyx.list()), g).degree() > 0:
            bad.append("collision at a branch point of x over a root of %s" % q)
    return not bad, "; ".join(bad), nfac


def curve_check(k, fcoeffs, curve, expr, d, genus):
    """Belyi check in the charts x and 1/x: every point of a fibre over t0 outside {0, 1, oo} is affine in one of
    them, and there it is shown to be unramified."""
    data = normal_form(*curve_data(k, fcoeffs, curve, expr))
    ok1, m1, n1 = model_check(*data, d)
    ok2, m2, n2 = model_check(*normal_form(*at_infinity(*data, genus)), d)
    msg = "charts x, 1/x: %d and %d factors of disc*lead outside {0,1} checked" % (n1, n2)
    if not (ok1 and ok2):
        msg = "chart x: %s; chart 1/x: %s" % (m1 or "ok", m2 or "ok")
    return ok1 and ok2, msg


def main():
    limit = int(os.environ.get("BC_LIMIT", "3600"))
    signal.signal(signal.SIGALRM, _alarm)
    cen = json.load(open(os.path.join(DATA, "census.json")))
    only = sys.argv[1:]
    out, lines = {}, []
    for r in cen:
        name, g, d = r["name"], r["genus"], r["degree"]
        if only and name not in only:
            continue
        res = []
        if g == 0:
            recs = [rec for rec in raw_maps(name) if rec["genus0"]]
            items = [(rec["index"], lambda rec=rec: genus0(*sage_map(rec), d)) for rec in recs]
        else:
            items = [(k, lambda a=(k, fc, cv, ex): curve_check(*a, d, g)) for k, fc, cv, ex in curve_maps(name, g)]
        for k, fn in items:
            t0 = time.time()
            signal.alarm(limit)
            try:
                ok, msg = fn()
            except Timeout:
                ok, msg = None, "timeout %ds" % limit
            except Exception as e:  # recorded as undecided, never as a pass
                ok, msg = None, "error: %r" % (e,)
            finally:
                signal.alarm(0)
            res.append(dict(map=k, belyi=ok, detail=msg, seconds=round(time.time() - t0, 1)))
            line = "%s genus %d map %d: %s (%s, %.0fs)" % (name, g, k, {True: "Belyi map", False: "NOT A BELYI MAP",
                                                                      None: "UNDECIDED"}[ok], msg, time.time() - t0)
            print(line, flush=True)
            lines.append(line)
        out[name] = dict(genus=g, maps=res, all_belyi=bool(res) and all(x["belyi"] is True for x in res))
    n_ok = sum(v["all_belyi"] for v in out.values())
    summary = "passports with every stored map certified a Belyi map: %d of %d" % (n_ok, len(out))
    print(summary)
    lines.append(summary)
    tag = "" if not only else "_partial"
    json.dump(out, open(os.path.join(DATA, "census_belyi_check%s.json" % tag), "w"), indent=1)
    open(os.path.join(DATA, "census_belyi_check%s.log" % tag), "w").write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
