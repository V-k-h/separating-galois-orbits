"""Certified orbit partition of the genus-0 census passports that are not in the LMFDB
(sage -python certified_genus0_db.py [passport ...]).

Guillemot-Voight certify the monodromy of the LMFDB Belyi maps.  Six genus-0 passports of the census are in BelyiDB
but not in the LMFDB.  BelyiDB stores one map for each dessin of an orbit, every one over the whole field; one map
per orbit suffices.

For a stored map phi over K, the complex embeddings of K realise the Galois orbit O(phi) of its dessin, and the map
{embeddings} -> O(phi) is Galois-equivariant from a transitive set, so |O(phi)| divides [K:Q].  For each embedding
(exactly, through QQbar) we compute the permutations of the fibre over 1/2 along g_0 and g_1 by certified path
tracking (certified_words.certified_perms: Krawczyk's test in ball arithmetic on every step) and identify the
triple with a stored triple by its canonical form.  A stored orbit S is proved to be a Galois orbit
  (A) if the embeddings of one map realise pairwise distinct triples whose set is S, or
  (B) if every other stored orbit is proved by (A), and some map with [K:Q] = |S| has more than [K:Q]/2 certified
      embeddings, realising pairwise distinct triples of S: then |O(phi)| = [K:Q]; O(phi) meets S, so it is none of
      the other (Galois) orbits and is disjoint from them, hence lies in S by completeness
      (census_completeness.py), and |O(phi)| = |S| gives O(phi) = S.
Together with census_belyi_check.py (the stored maps are Belyi maps) this proves the orbit partition.
Per-embedding results are cached in data/certified_genus0_db/ (so a run can be resumed); writes
data/certified_genus0_db.json and data/certified_genus0_db.log.
"""
import fcntl
import json
import os
import re
import signal
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, QQbar  # noqa: E402

from belyidb import load  # noqa: E402
from belyidb_maps import raw_maps, sage_map  # noqa: E402
from census import convert  # noqa: E402
from certified_words import Map, Timeout, _alarm, certified_perms  # noqa: E402
from invariants import form  # noqa: E402
from monodromy import B, fibre  # noqa: E402

NOT_IN_LMFDB = ["8T49-[15,4,4]-53-4211-4211-g0", "8T49-[15,6,6]-53-3221-3221-g0", "8T49-[7,6,6]-71-3221-3221-g0",
                "8T50-[10,10,6]-521-521-3221-g0", "8T50-[5,10,10]-5111-521-521-g0", "9T34-[8,3,6]-81-3111111-63-g0"]
DATA = os.path.join(HERE, "..", "data")
CACHE = os.path.join(DATA, "certified_genus0_db")


def cache_path(name):
    return os.path.join(CACHE, re.sub(r"[^A-Za-z0-9_-]", "_", name) + ".jsonl")


def load_cache(name):
    out = {}
    if os.path.exists(cache_path(name)):
        for line in open(cache_path(name)):
            r = json.loads(line)
            out[(r["map"], r["embedding"])] = r
    return out


class Passport:
    def __init__(self, name, limit):
        self.name, self.limit = name, limit
        rec0 = next(r for r in load() if r["name"] == name)
        self.orbits = [set((oi, ti) for ti in range(len(orb))) for oi, orb in enumerate(rec0["orbits"])]
        self.tidx = {form(convert(t)): (oi, ti) for oi, orb in enumerate(rec0["orbits"]) for ti, t in enumerate(orb)}
        self.maps = {}
        for rec in raw_maps(name):
            if rec["genus0"]:
                K, f = sage_map(rec)
                self.maps[rec["index"]] = (K, f)
        self.cache = load_cache(name)
        self.embs = {}

    def degree(self, mi):
        K = self.maps[mi][0]
        return 1 if K is QQ else K.degree()

    def embeddings(self, mi):
        if mi not in self.embs:
            K = self.maps[mi][0]
            self.embs[mi] = [QQbar.coerce_map_from(QQ)] if K is QQ else list(K.embeddings(QQbar))
        return self.embs[mi]

    def result(self, mi, ei):
        """Certified stored triple (orbit, index) of embedding ei of map mi, or None; cached."""
        if (mi, ei) in self.cache and self.cache[(mi, ei)]["triple"] is not None:
            r = self.cache[(mi, ei)]
            return tuple(r["triple"])
        K, f = self.maps[mi]
        e = self.embeddings(mi)[ei]
        n, d = f.numerator(), f.denominator()
        t0 = time.time()
        signal.alarm(self.limit)
        try:
            num = [QQbar(e(c)) for c in n.list()]
            den = [QQbar(e(c)) for c in d.list()]
            F = Map(num, den)
            fn = np.array([complex(c) for c in reversed(num)])
            fd = np.array([complex(c) for c in reversed(den)])
            s = max(np.abs(fn).max(), np.abs(fd).max())
            ys = fibre(fn / s, fd / s, B)
            p0, p1 = certified_perms(F, ys)
            trip = self.tidx.get(form((tuple(p0), tuple(p1))))
            err = None if trip is not None else "triple not in the stored passport"
        except Timeout:
            trip, err = None, "timeout %ds" % self.limit
        except (ArithmeticError, AssertionError) as ex:
            trip, err = None, str(ex)
        finally:
            signal.alarm(0)
        r = dict(map=mi, embedding=ei, triple=None if trip is None else list(trip), error=err,
                 seconds=round(time.time() - t0, 1))
        os.makedirs(CACHE, exist_ok=True)
        with open(cache_path(self.name), "a") as fh:
            fh.write(json.dumps(r) + "\n")
        self.cache[(mi, ei)] = r
        print(self.name, "map", mi, "embedding", ei, "->", trip, err or "", "%.0fs" % r["seconds"], flush=True)
        return trip

    def attempt(self, mi, oi):
        """Certify the embeddings of map mi, stopping early if the first one is not in orbit oi."""
        first = self.result(mi, 0)
        if first is None or first[0] != oi:
            return dict(map=mi, first=first, triples=None)
        trips = [first] + [self.result(mi, ei) for ei in range(1, len(self.embeddings(mi)))]
        return dict(map=mi, first=first, triples=trips)


def rule_a(att, S):
    t = att["triples"]
    return t is not None and None not in t and len(set(t)) == len(t) and set(t) == S


def rule_b(att, S, deg):
    t = att["triples"]
    if t is None or deg != len(S):
        return False
    got = [x for x in t if x is not None]
    return len(set(got)) == len(got) and set(got) <= S and 2 * len(got) > deg


def run(name, limit, max_maps):
    P = Passport(name, limit)
    entries = [dict(size=len(S), proved_by=None, map=None, tried=[]) for S in P.orbits]
    attempts, skip = {}, set()

    def try_orbit(oi, budget):
        S, e = P.orbits[oi], entries[oi]
        for mi in sorted(P.maps):
            if e["proved_by"] or len(e["tried"]) >= budget:
                return
            if P.degree(mi) != len(S) or mi in e["tried"] or mi in skip:
                continue
            prev = P.cache.get((mi, 0))
            if prev and prev["triple"] is not None and prev["triple"][0] != oi:
                continue                     # this map realises another orbit
            att = P.attempt(mi, oi)
            if att["triples"] is None:
                if att["first"] is None:
                    skip.add(mi)             # first embedding not certified: do not retry it in this run
                continue
            e["tried"].append(mi)
            attempts.setdefault(oi, []).append(att)
            if rule_a(att, S):
                e.update(proved_by="A", map=mi, triples=[list(t) for t in att["triples"]])

    def try_b():
        open_ = [oi for oi, e in enumerate(entries) if e["proved_by"] is None]
        if len(open_) != 1:
            return
        oi = open_[0]
        for att in attempts.get(oi, []):
            if rule_b(att, P.orbits[oi], P.degree(att["map"])):
                entries[oi].update(proved_by="B", map=att["map"],
                                   triples=[None if t is None else list(t) for t in att["triples"]])
                return

    # one map per orbit first; a further map only for an orbit that neither rule settles
    for budget in range(1, max_maps + 1):
        for oi in range(len(P.orbits)):
            try_orbit(oi, budget)
        try_b()
        if all(e["proved_by"] for e in entries):
            break
    out = dict(orbit_sizes=[len(S) for S in P.orbits], orbits=entries)
    out["partition_proved"] = all(e["proved_by"] for e in entries)
    out["embeddings"] = [dict(map=r["map"], embedding=r["embedding"], triple=r["triple"], error=r["error"],
                              seconds=r["seconds"]) for r in sorted(P.cache.values(),
                                                                   key=lambda r: (r["map"], r["embedding"]))]
    print(name, "orbits", [(e["size"], e["proved_by"], e["map"]) for e in out["orbits"]],
          "partition proved:", out["partition_proved"], flush=True)
    return out


def main():
    limit = int(os.environ.get("CW_LIMIT", "3600"))
    max_maps = int(os.environ.get("G0_MAXMAPS", "3"))
    signal.signal(signal.SIGALRM, _alarm)
    names = sys.argv[1:] or NOT_IN_LMFDB
    out = {n: run(n, limit, max_maps) for n in names}
    path = os.path.join(DATA, "certified_genus0_db.json")
    # partial runs (one passport each, run in parallel) are merged into the same file
    with open(path + ".lock", "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        old = {}
        if os.path.exists(path):
            old = {k: v for k, v in json.load(open(path)).items() if "partition_proved" in v}
        old.update(out)
        json.dump(old, open(path, "w"), indent=1)
        lines = ["%s: orbits %s, proved by %s (maps %s); partition proved: %s" % (
            k, v["orbit_sizes"], [e["proved_by"] for e in v["orbits"]], [e["map"] for e in v["orbits"]],
            v["partition_proved"]) for k, v in sorted(old.items())]
        done = [k for k in NOT_IN_LMFDB if k in old]
        lines.append("orbit partition proved for %d of the %d passports" % (
            sum(old[k]["partition_proved"] for k in done), len(NOT_IN_LMFDB)))
        open(os.path.join(DATA, "certified_genus0_db.log"), "w").write("\n".join(lines) + "\n")
        print(lines[-1])


if __name__ == "__main__":
    main()
