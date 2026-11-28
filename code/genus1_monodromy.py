"""Monodromy of the stored genus-1 Belyi maps of BelyiDB (sage -python genus1_monodromy.py NAME ...).

A stored genus-1 map is phi = N(x, y)/D(x, y) on E: y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6.
Reducing N - t D modulo the Weierstrass equation gives A_t(x) y + B_t(x), with A_t, B_t linear in t, and
the x-coordinates of the affine points of E with phi = t are the roots of

    R_t(x) = B_t^2 - (a1 x + a3) A_t B_t - A_t^2 (x^3 + a2 x^2 + a4 x + a6),

after removing the factor G(x) common to all t (base points where N = D = 0).  Each root x determines its
point, y = -B_t(x)/A_t(x).  We track the roots of R_t/G along the loops g0, g1 at b = 1/2 of monodromy.py
and read off (s0, s1) as right actions, exactly as for genus 0.  The triple is identified with a BelyiDB
Galois orbit by its canonical form.  This checks, independently of Guillemot-Voight, which stored triples
the stored maps realise.
"""
import json
import os
import re
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sage.all import QQ, ComplexField, Integer, NumberField, PolynomialRing, RealNumber, gcd
from sage.repl.preparse import preparse

from belyidb_maps import path_of
from monodromy import B, gen_path, match

HERE = os.path.dirname(os.path.abspath(__file__))
CF = ComplexField(212)


def read_maps(name):
    lines = open(path_of(name)).read().splitlines()
    fields, ainvs, maps = {}, {}, {}
    i = 0
    while i < len(lines):
        ln = lines[i].strip()
        m = re.match(r"^K(\d+)<nu\d+> := NumberField\(Polynomial\(\[RationalField\(\) \| ([^\]]*)\]\)\);$", ln)
        if m:
            fields[int(m.group(1))] = [c.strip() for c in m.group(2).split(",")]
        m = re.match(r"^K(\d+)<nu\d+> := RationalsAsNumberField\(\);$", ln)
        if m:
            fields[int(m.group(1))] = None
        m = re.match(r"^aInvs(\d+) := \[(.*)$", ln)
        if m:
            buf = ln
            while not buf.rstrip().endswith("];"):
                i += 1
                buf += lines[i].strip()
            ainvs[int(m.group(1))] = buf[buf.index("[") + 1:buf.rindex("]")]
        m = re.match(r"^phi(\d+) := KX\d+!\(", ln)
        if m:
            buf = ln
            while not buf.rstrip().endswith(");"):
                i += 1
                buf += lines[i].strip()
            maps[int(m.group(1))] = buf[buf.index("!(") + 1:].rstrip()[:-1]
        i += 1
    return [dict(index=k, field=fields[k], ainvs=ainvs[k], expr=maps[k]) for k in sorted(maps) if k in ainvs]


def exact(rec):
    """Field K, a-invariants and the pencil R_t = t^2 P2 + t P1 + P0 divided by the base-point factor."""
    if rec["field"] is None:
        K, nu = QQ, QQ(1)
    else:
        poly = PolynomialRing(QQ, "s")([QQ(c) for c in rec["field"]])
        K = NumberField(poly, "nu")
        nu = K.gen()
    env = {"nu": nu, "Integer": Integer, "RealNumber": RealNumber}
    k = rec["index"]
    a = [K(eval(preparse(c.strip().replace("nu%d" % k, "nu")), env)) for c in split_top(rec["ainvs"])]
    R = PolynomialRing(K, "x,y,t")
    x, y, t = R.gens()
    env.update({"x": x, "y": y})
    phi = eval(preparse(rec["expr"].replace("nu%d" % k, "nu")), env)
    N, D = R(phi.numerator()), R(phi.denominator())
    W = y ** 2 + a[0] * x * y + a[2] * y - (x ** 3 + a[1] * x ** 2 + a[3] * x + a[4])
    F = N - t * D
    while F.degree(y) >= 2:
        F = _reduce_y(F, W, y)
    Ay = F.coefficient({y: 1})
    By = F.coefficient({y: 0})
    f3 = x ** 3 + a[1] * x ** 2 + a[3] * x + a[4]
    Res = By ** 2 - (a[0] * x + a[2]) * Ay * By - Ay ** 2 * f3
    S = PolynomialRing(K, "X")
    X = S.gen()
    assert Res.degree(y) <= 0 and Res.degree(t) <= 2
    coeffs = []
    for j in range(3):
        c = Res.coefficient({t: j})
        coeffs.append(sum((v * X ** e[0] for e, v in c.dict().items()), S(0)))
    G = gcd([c for c in coeffs if c != 0])
    P = [c // G for c in coeffs]
    return K, a, P, G


def _reduce_y(F, W, y):
    """Replace y^2 by -(a1 x + a3) y + f(x) once in the top-degree part of F."""
    d = F.degree(y)
    c = F.coefficient({y: d})
    return F - c * y ** d + c * y ** (d - 2) * (y ** 2 - W)


def split_top(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
            continue
        depth += ch in "(["
        depth -= ch in ")]"
        cur += ch
    out.append(cur)
    return out


def embeddings(K):
    if K is QQ:
        return [lambda c: CF(c)]
    return list(K.embeddings(CF))


def pencil_roots(P, t):
    deg = max(p.shape[0] for p in P) - 1
    a = np.zeros(deg + 1, dtype=complex)
    for j, p in enumerate(P):
        a[deg + 1 - len(p):] += (t ** j) * p
    k = 0
    while abs(a[k]) < 1e-300:
        k += 1
    return np.roots(a[k:])


def track(P, path, start, h0=1 / 512, hmin=1e-10):
    cur = np.array(start, dtype=complex)
    s, h, n = 0.0, h0, len(cur)
    while s < 1.0:
        h = min(h, 1.0 - s)
        new = pencil_roots(P, path(s + h))
        if len(new) != n:
            raise RuntimeError("degree drop on path")
        Dm = np.abs(cur[:, None] - new[None, :])
        idx = Dm.argmin(axis=1)
        sep = np.min(np.abs(new[:, None] - new[None, :]) + np.eye(n) * 1e300)
        moved = Dm[np.arange(n), idx].max()
        if len(set(idx.tolist())) == n and moved < 0.2 * sep:
            cur = new[idx]
            s += h
            if moved < 0.05 * sep:
                h *= 1.6
        else:
            h /= 2
            if h < hmin:
                raise RuntimeError("step size underflow")
    return cur


def monodromy_pencil(P):
    base = pencil_roots(P, B)
    out = []
    for i in (0, 1):
        end = track(P, gen_path(i), base)
        out.append(tuple(int(k) for k in match(end, base)))
    return tuple(out)


def run(name, qidx):
    from belyidb import load
    from census import convert
    from invariants import form
    rec0 = next(r for r in load() if r["name"] == name)
    tidx = {form(convert(t)): (oi, ti) for oi, orb in enumerate(rec0["orbits"]) for ti, t in enumerate(orb)}
    recs = read_maps(name)
    report = []
    for rec in recs:
        K, a, P, G = exact(rec)
        for e in embeddings(K):
            Pn = [np.array([complex(e(c)) for c in reversed(p.list())]) if p != 0 else np.zeros(1, dtype=complex) for p in P]
            s0, s1 = monodromy_pencil(Pn)
            lab = qidx.get(form((s0, s1)))
            ot = tidx.get(form((s0, s1)))
            report.append(dict(map=rec["index"], field=str(K.defining_polynomial()) if K is not QQ else "QQ",
                               embedding=str(e(K.gen()) if K is not QQ else 1)[:24],
                               degree=len(s0), orbit=None if lab is None else lab[1], passport=None if lab is None else lab[0],
                               triple=None if ot is None else list(ot)))
            print(name, "map", rec["index"], "->", report[-1]["passport"], "orbit/triple", ot, flush=True)
    stored = sorted(tidx.values())
    realised = sorted({tuple(r["triple"]) for r in report if r["triple"] is not None})
    print(name, "stored triples:", len(stored), "realised by the stored maps:", len(realised),
          "missing:", sorted(set(stored) - set(realised)), flush=True)
    return dict(maps=report, stored=stored, realised=[list(x) for x in realised])


if __name__ == "__main__":
    from belyidb import load
    from census import quotient_index
    qidx = quotient_index(load())
    names = sys.argv[1:] or ["7T6-[7,5,5]-7-511-511-g1", "7T7-[6,6,6]-61-61-322-g1"]
    out = {n: run(n, qidx) for n in names}
    json.dump(out, open(os.path.join(HERE, "..", "data", "genus1_monodromy.json"), "w"), indent=1)
