"""Certified monodromy of the stored genus-1 Belyi maps of two passports (sage -python certified_genus1.py).

genus1_monodromy.py reduces a stored map phi on E to the pencil R_t(x)/G(x) = P0 + t P1 + t^2 P2, whose roots are
the x-coordinates of the d affine points of phi^-1(t), and tracks them numerically.  Here the roots are tracked
with Krawczyk's test in ball arithmetic along g0 and g1 (as in certified_words.py, permutations only): for each
parameter interval, d disjoint boxes, each containing exactly one simple root for every t in the enclosure of the
path, carry all d roots (the leading coefficient does not vanish), and small certified boxes at the step endpoints
lie in them.  Distinct roots give distinct points, so the permutation of the roots is the monodromy of phi.
Every embedding of the field of definition is used, with coefficients converted exactly through QQbar.
The resulting triples are identified with the stored ones and compared with data/genus1_monodromy.json.
Writes data/certified_genus1.json.
"""
import json
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, QQbar  # noqa: E402

from certified_words import CB, RB, Map, disjoint, horner, inside, krawczyk, path_ball as _path_ball_exp, path_point, point_box  # noqa: E402
from monodromy import B  # noqa: E402


def path_ball(i, sa, sb):
    """Enclosure of g_i([sa, sb]): both loops have speed |g_i'| = pi, so g_i([sa, sb]) lies in the disk of radius
    pi (sb - sa) / 2 about g_i((sa + sb) / 2); the centre is enclosed by ball arithmetic."""
    if sa == sb:
        return _path_ball_exp(i, sa, sb)
    tm = (sa + sb) / 2
    m = _path_ball_exp(i, tm, tm)
    d = max(Fraction(tm) - Fraction(sa), Fraction(sb) - Fraction(tm))      # exact
    rad = (RB.pi() * RB(QQ(d.numerator) / QQ(d.denominator))).upper()
    return CB(m.real().add_error(rad), m.imag().add_error(rad))


def taylor_shift(coeffs, c):
    """Coefficients (lowest first) of p(c + d) in d, for p with ball coefficients."""
    a = list(coeffs)
    n = len(a)
    for i in range(n - 1):
        for j in range(n - 2, i - 1, -1):
            a[j] = a[j] + c * a[j + 1]
    return a


class Pencil(Map):
    def __init__(self, P):
        """P = [P0, P1, P2], coefficient lists lowest degree first; f_t(x) = sum t^k P_k(x)."""
        self.exact = None
        self.Pk = [[CB(c) for c in p] for p in P]
        self.n = max(len(p) for p in self.Pk) - 1
        self.Pkd = [[k * p[k] for k in range(1, len(p))] for p in self.Pk]
        self.Pc = [[complex(c.mid()) for c in p] for p in self.Pk]

    @staticmethod
    def _in_w(a, w):
        """sum a_k w^k, expanded about the centre of the ball w (centred form)."""
        if w.rad() == 0:
            return horner(a, w)
        wc = CB(w.mid())
        return horner(taylor_shift(a, wc), w - wc)

    def f(self, z, w):
        return self._in_w([horner(p, z) for p in self.Pk], w)

    def df(self, z, w):
        """f'(z; w); for a box z the derivative polynomials are first expanded about its centre (Taylor form),
        which avoids the overestimation of Horner's scheme on a box."""
        if z.rad() == 0:
            return self._in_w([horner(p, z) for p in self.Pkd], w)
        c = CB(z.mid())
        delta = z - c
        return self._in_w([horner(taylor_shift(p, c), delta) for p in self.Pkd], w)

    def lead(self, w):
        acc = CB(0)
        for k, p in enumerate(self.Pk):
            if len(p) > self.n:
                acc = acc + w ** k * p[self.n]
        return acc

    def fc(self, z, w):
        return sum(w ** k * np.polyval(p[::-1], z) for k, p in enumerate(self.Pc))

    def dfc(self, z, w):
        tot = 0
        for k, p in enumerate(self.Pc):
            dp = [j * p[j] for j in range(1, len(p))][::-1] or [0]
            tot = tot + w ** k * np.polyval(dp, z)
        return tot


def track_perm(F, i, start, h0=1 / 64, hmin=1e-8):
    m = len(start)
    cur = list(start)
    s, h = 0.0, h0
    while s < 1.0:
        h = min(h, 1.0 - s)
        sb = s + h
        ok = False
        if h >= hmin:
            W = path_ball(i, s, sb)
            wmid, wend = path_point(i, (s + sb) / 2), path_point(i, sb)
            if F.lead(W).contains_zero():
                raise ArithmeticError("leading coefficient vanishes on the path")
            cand = []
            for (c0, r0) in cur:
                zm = F.newton(c0, wmid)
                ze = F.newton(zm, wend)
                cand.append((zm, 3.0 * max(abs(zm - c0), abs(ze - zm)) + 2 * r0 + 1e-12 * max(1, abs(zm)), ze))
            boxes = [(zm, r) for zm, r, _ in cand]
            if disjoint(boxes) and all(krawczyk(F, c, r, W) for c, r in boxes):
                Wend = path_ball(i, sb, sb)
                endb = [point_box(F, ze, Wend, wend) for _, _, ze in cand]
                ok = all(e is not None for e in endb) and all(
                    inside(cur[j][0], cur[j][1], *boxes[j]) and inside(endb[j][0], endb[j][1], *boxes[j]) for j in range(m))
        if not ok:
            h /= 2
            if h < hmin:
                raise ArithmeticError("step size underflow at s = %g on g%d" % (s, i))
            continue
        cur, s, h = endb, sb, h * 1.5
    return cur


def certified_monodromy(F):
    roots = np.roots([complex(c) for c in reversed([sum(B ** k * (p[j] if j < len(p) else 0) for k, p in enumerate(F.Pc))
                                                       for j in range(F.n + 1)])])
    wb = path_ball(0, 0.0, 0.0)
    fib = [point_box(F, complex(z), wb, B) for z in roots]
    assert all(p is not None for p in fib) and len(fib) == F.n and disjoint(fib)
    perms = []
    for i in (0, 1):
        end = track_perm(F, i, fib)
        perm = []
        for c, r in end:
            hits = [k for k, q in enumerate(fib) if not disjoint([(c, r), q])]
            assert len(hits) == 1
            perm.append(hits[0])
        assert sorted(perm) == list(range(F.n))
        perms.append(tuple(perm))
    return tuple(perms)


def run(name, qidx):
    from belyidb import load
    from census import convert
    from genus1_monodromy import exact, read_maps
    from invariants import form
    rec0 = next(r for r in load() if r["name"] == name)
    tidx = {form(convert(t)): (oi, ti) for oi, orb in enumerate(rec0["orbits"]) for ti, t in enumerate(orb)}
    report = []
    for rec in read_maps(name):
        K, a, P, G = exact(rec)
        embs = [lambda c: QQbar(c)] if K is QQ else list(K.embeddings(QQbar))
        for e in embs:
            Pe = [[e(c) for c in p.list()] if p != 0 else [QQbar(0)] for p in P]
            # rescale by an exact power of 2 so that the largest coefficient is about 1 (roots unchanged)
            mx = max(abs(complex(c)) for p in Pe for c in p)
            sc = QQ(2) ** (-int(round(float(np.log2(mx)))))
            F = Pencil([[sc * c for c in p] for p in Pe])
            s0, s1 = certified_monodromy(F)
            ot = tidx.get(form((s0, s1)))
            report.append(dict(map=rec["index"], embedding=str(e(K.gen()) if K is not QQ else 1)[:30],
                               triple=None if ot is None else list(ot)))
            print(name, "map", rec["index"], "embedding", report[-1]["embedding"], "-> orbit/triple", ot, flush=True)
    stored = sorted(tidx.values())
    realised = sorted({tuple(r["triple"]) for r in report if r["triple"] is not None})
    per_map = {}
    for r in report:
        per_map.setdefault(r["map"], set()).add(None if r["triple"] is None else r["triple"][0])
    print(name, "stored", len(stored), "realised", len(realised), "missing", sorted(set(stored) - set(realised)),
          "orbits per map", {k: sorted(v, key=str) for k, v in per_map.items()}, flush=True)
    out = dict(maps=report, stored=[list(x) for x in stored], realised=[list(x) for x in realised],
               all_realised=realised == stored, each_map_one_orbit=all(len(v) == 1 and None not in v for v in per_map.values()))
    out["each_map_realises_its_orbit"] = whole_orbits(out)
    return out


def whole_orbits(res):
    """True if the embeddings of every stored map realise pairwise distinct triples forming one whole stored orbit."""
    orbit = {}
    for o, t in res["stored"]:
        orbit.setdefault(o, set()).add((o, t))
    per_map = {}
    for r in res["maps"]:
        per_map.setdefault(r["map"], []).append(None if r["triple"] is None else tuple(r["triple"]))
    for ts in per_map.values():
        if None in ts or len(set(ts)) != len(ts) or len({t[0] for t in ts}) != 1:
            return False
        if set(ts) != orbit[ts[0][0]]:
            return False
    return True


def main():
    from belyidb import load
    from census import quotient_index
    if sys.argv[1:] == ["--summary"]:
        # recompute the summary flags from data/certified_genus1.json without tracking again
        path = os.path.join(HERE, "..", "data", "certified_genus1.json")
        out = json.load(open(path))
        for n, v in out.items():
            v["each_map_realises_its_orbit"] = whole_orbits(v)
            print(n, {k: x for k, x in v.items() if isinstance(x, bool)})
        json.dump(out, open(path, "w"), indent=1)
        return
    qidx = quotient_index(load())
    names = sys.argv[1:] or ["7T6-[7,5,5]-7-511-511-g1", "7T7-[6,6,6]-61-61-322-g1"]
    out = {n: run(n, qidx) for n in names}
    num = json.load(open(os.path.join(HERE, "..", "data", "genus1_monodromy.json")))
    for n in names:
        a = sorted((r["map"], tuple(r["triple"]) if r["triple"] else None) for r in out[n]["maps"])
        b = sorted((r["map"], tuple(r["triple"]) if r["triple"] else None) for r in num[n]["maps"])
        out[n]["same_as_numerical"] = a == b
        print(n, "certified = numerical (as multisets of (map, triple)):", a == b)
    json.dump(out, open(os.path.join(HERE, "..", "data", "certified_genus1.json"), "w"), indent=1)
    _ = Fraction


if __name__ == "__main__":
    main()
