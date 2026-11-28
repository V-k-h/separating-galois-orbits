"""Completeness of the database passports of the census (sage -python census_completeness.py).

For each of the 88 split passports with reliable orbit data, enumerate ALL transitive pairs (s0, s1) with the
cycle types of the passport, s0 fixed to a standard representative, up to simultaneous conjugation, keep those
whose monodromy group is the transitive group of the passport, and compare with the union of the BelyiDB
Galois orbits.  Checks: the database triples are pairwise non-conjugate, the orbits are disjoint, and their
union is exactly the enumerated set.  So every dessin of each passport lies in exactly one database orbit.
Writes data/census_completeness.json.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from belyidb import lmfdb_label, load                       # noqa: E402
from census import convert                                  # noqa: E402
from perm import (all_of_type, canonical, cycle_type, from_cycles, is_transitive, s_inf,  # noqa: E402
                  transitive_id)


def enumerate_all(d, l0, l1, linf):
    cyc, k = [], 1
    for part in l0:
        cyc.append(list(range(k, k + part)))
        k += part
    s0 = from_cycles(cyc, d)
    found = {}
    for s1 in all_of_type(d, l1):
        if cycle_type(s_inf(s0, s1)) != linf or not is_transitive((s0, s1)):
            continue
        f, _ = canonical((s0, s1))
        found.setdefault(f, (s0, s1))
    return found


def main():
    recs = [r for r in load() if r["orbits"] and len(r["orbits"]) >= 2 and not r["bad"]]
    recs.sort(key=lambda r: (r["degree"], r["name"]))
    assert len(recs) == 88
    out, ok_all = [], True
    for r in recs:
        grp, parts = lmfdb_label(r["name"])
        d = r["degree"]
        l0, l1, linf = (tuple(sorted(p, reverse=True)) for p in parts)
        db_forms, per_orbit = [], []
        for orb in r["orbits"]:
            fs = [canonical(convert(t))[0] for t in orb]
            per_orbit.append(set(fs))
            db_forms.extend(fs)
        distinct = len(set(db_forms)) == len(db_forms)
        disjoint = sum(len(s) for s in per_orbit) == len(set().union(*per_orbit))
        allf = enumerate_all(d, l0, l1, linf)
        same_group = {f for f, D in allf.items() if transitive_id(D)[1] == grp}
        other = len(allf) - len(same_group)
        complete = same_group == set(db_forms)
        ok = distinct and disjoint and complete
        ok_all &= ok
        out.append(dict(passport=r["name"], dessins_db=len(db_forms), dessins_enumerated=len(same_group),
                        other_groups=other, distinct=distinct, disjoint=disjoint, complete=complete))
        print(r["name"], "database", len(db_forms), "enumerated", len(same_group),
              "(+%d with another group)" % other, "OK" if ok else "MISMATCH", flush=True)
    json.dump(out, open(os.path.join(HERE, "..", "data", "census_completeness.json"), "w"), indent=1)
    print("all 88 passports complete:", ok_all, "; dessins:", sum(x["dessins_db"] for x in out))


if __name__ == "__main__":
    main()
