"""Certified orbit partition, from the stored BelyiDB maps alone, of the seven census passports that the exact
invariants of orbit_partition_exact.py leave open (sage -python certified_db_rest.py [passport ...]).

Guillemot--Voight certify the monodromy of the Belyi maps of the LMFDB, which need not coincide with the stored
maps (gv_crosswalk.py).  For these seven passports the partition is proved here without them, by the method and the
rules (A) and (B) of certified_genus0_db.py, applied to one stored map per orbit under every embedding of its field:
  * genus 0: certified_words.certified_perms on phi = N/D;
  * genus 1 and 2: the stored map, in the normal form (A(x) y + B(x)) / Q(x) of census_belyi_check.py on
    y^2 + h(x) y = f(x), has as fibre over t the points with x a root of R_t = (R0 + t R1 + t^2 R2) / G, where
    R0 = B^2 - h A B - f A^2, R1 = (h A - 2 B) Q, R2 = Q^2 and G = gcd(R0, R1, R2) removes the base points.  We
    check that deg_x R_t = d.  If two points of the fibre over 1/2 have the same x, 1/phi is used instead (pencil
    R2 + t R1 + t^2 R0), and the dessin of phi is recovered with the certified wreath recursion of z -> 1/z.  The roots are tracked with Krawczyk's test (certified_genus1.certified_monodromy):
    along each step d disjoint boxes each contain exactly one simple root for every t of the step.  Then the d
    fibre points have distinct x-coordinates along the loops, so the permutation of the roots is the monodromy.
census_belyi_check.py proves that the stored maps are Belyi maps, and census_completeness.py that the stored
dessins are all dessins of the passport.  Writes data/certified_db_rest.json and data/certified_db_rest.log;
per-embedding results are cached in data/certified_db_rest/.
"""
import fcntl
import json
import os
import signal
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, QQbar, RR  # noqa: E402

import certified_genus0_db as g0  # noqa: E402
from certified_genus1 import Pencil, certified_monodromy  # noqa: E402
from census_belyi_check import curve_data, curve_maps, normal_form  # noqa: E402
from certified_words import Timeout, _alarm  # noqa: E402
from invariants import apply_map, form  # noqa: E402
from orbit_partition_exact import univariate  # noqa: E402

OPEN = ["7T6-[7,7,6]-7-7-322-g2", "7T7-[6,6,5]-61-61-511-g1", "7T7-[7,4,10]-7-4111-52-g1",
        "8T48-[7,4,4]-71-4211-44-g1", "8T48-[7,7,3]-71-71-3311-g1", "8T50-[12,12,3]-431-431-3311-g0",
        "8T50-[8,4,6]-8-41111-62-g1"]
DATA = os.path.join(HERE, "..", "data")
g0.CACHE = os.path.join(DATA, "certified_db_rest")


class Passport(g0.Passport):
    def __init__(self, name, limit):
        self.genus = int(name.rsplit("-g", 1)[1])
        self.d = int(name.split("T", 1)[0])
        if self.genus == 0:
            super().__init__(name, limit)
            return
        self.name, self.limit = name, limit
        rec0 = next(r for r in g0.load() if r["name"] == name)
        self.orbits = [set((oi, ti) for ti in range(len(orb))) for oi, orb in enumerate(rec0["orbits"])]
        self.tidx = {form(g0.convert(t)): (oi, ti) for oi, orb in enumerate(rec0["orbits"])
                     for ti, t in enumerate(orb)}
        self.maps = {}
        for crec in curve_maps(name, self.genus):
            data = normal_form(*curve_data(*crec))
            _, h, f, A, B, Q = univariate(data)
            R0, R1, R2 = B * B - h * A * B - f * A * A, (h * A - 2 * B) * Q, Q * Q
            G = R0.gcd(R1).gcd(R2)
            self.maps[crec[0]] = (data[0], [R0 // G, R1 // G, R2 // G])
        self.cache = g0.load_cache(name)
        self.embs = {}

    def result(self, mi, ei):
        if self.genus == 0:
            return super().result(mi, ei)
        if (mi, ei) in self.cache and self.cache[(mi, ei)]["triple"] is not None:
            return tuple(self.cache[(mi, ei)]["triple"])
        K, P = self.maps[mi]
        e = self.embeddings(mi)[ei]
        t0 = time.time()
        signal.alarm(self.limit)
        trip, err, chart = None, None, None
        try:
            Pe = [[QQbar(e(c)) for c in p.list()] if p != 0 else [QQbar(0)] for p in P]
            mx = max(RR(abs(c)) for p in Pe for c in p)        # MPFR: no overflow for huge coefficients
            sc = QQ(2) ** (-int(mx.log2().round()))             # exact rescaling, roots unchanged
            Pe = [[sc * c for c in p] for p in Pe]
            # phi itself, or 1/phi (pencil P2 + t P1 + t^2 P0) when the fibre of phi over 1/2 has two points with
            # the same x (e.g. phi o iota = 1 - phi for the hyperelliptic involution iota); the dessin of phi is
            # then obtained from that of 1/phi by the certified wreath recursion of z -> 1/z.
            for chart, Pv in (("phi", Pe), ("1/phi", Pe[::-1])):
                try:
                    F = Pencil(Pv)
                    assert F.n == self.d, "pencil of degree %d, not %d" % (F.n, self.d)
                    s0, s1 = certified_monodromy(F)
                    D = (tuple(s0), tuple(s1))
                    if chart == "1/phi":
                        D = apply_map("1/z", D)
                    trip = self.tidx.get(form(D))
                    err = None if trip is not None else "triple not in the stored passport"
                    break
                except (ArithmeticError, AssertionError, ValueError) as ex:
                    err = "%s: %s" % (chart, ex or type(ex).__name__)
        except Timeout:
            trip, err = None, "timeout %ds" % self.limit
        except (ArithmeticError, AssertionError, ValueError) as ex:
            trip, err = None, "%s: %s" % (type(ex).__name__, ex)
        finally:
            signal.alarm(0)
        r = dict(map=mi, embedding=ei, triple=None if trip is None else list(trip), error=err, chart=chart,
                 seconds=round(time.time() - t0, 1))
        os.makedirs(g0.CACHE, exist_ok=True)
        with open(g0.cache_path(self.name), "a") as fh:
            fh.write(json.dumps(r) + "\n")
        self.cache[(mi, ei)] = r
        print(self.name, "map", mi, "embedding", ei, "->", trip, err or "", "%.0fs" % r["seconds"], flush=True)
        return trip


def main():
    limit = int(os.environ.get("CW_LIMIT", "3600"))
    max_maps = int(os.environ.get("G0_MAXMAPS", "3"))
    signal.signal(signal.SIGALRM, _alarm)
    g0.Passport = Passport
    names = sys.argv[1:] or OPEN
    out = {n: g0.run(n, limit, max_maps) for n in names}
    path = os.path.join(DATA, "certified_db_rest.json")
    with open(path + ".lock", "w") as lk:          # parallel runs (one passport each) merge into one file
        fcntl.flock(lk, fcntl.LOCK_EX)
        old = json.load(open(path)) if os.path.exists(path) else {}
        old.update(out)
        json.dump(old, open(path, "w"), indent=1)
        lines = ["%s: orbits %s, proved by %s (maps %s); partition proved: %s" % (
            k, v["orbit_sizes"], [e["proved_by"] for e in v["orbits"]], [e["map"] for e in v["orbits"]],
            v["partition_proved"]) for k, v in sorted(old.items())]
        lines.append("orbit partition proved for %d of the %d passports" % (
            sum(old[k]["partition_proved"] for k in OPEN if k in old), len(OPEN)))
        open(os.path.join(DATA, "certified_db_rest.log"), "w").write("\n".join(lines) + "\n")
        print(lines[-1])


if __name__ == "__main__":
    main()
