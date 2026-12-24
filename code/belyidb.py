"""Parse the Musty--Schiavone--Sijsling--Voight BelyiDB Magma files.

Source: https://github.com/michaelmusty/BelyiDB (sparse checkout of belyi_db/ under
data/cache/BelyiDB, see Makefile).  For every passport file we extract the Galois
orbits (lists of permutation triples), degree, genus, size and monodromy group
order.  Output is cached as data/belyidb_orbits.json.

Triples are stored as 1-based image lists [s0, s1, s_inf]; Magma composes
permutations as right actions, and s_inf*s1*s0 = 1 (checked when this module is run
as a script; census.convert inverts s0 and s1 to get our convention s0 s1 s_inf = 1).
"""
import glob
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
DB = os.path.join(HERE, "..", "data", "cache", "BelyiDB", "belyi_db")
OUT = os.path.join(HERE, "..", "data", "belyidb_orbits.json")

# passports flagged by the database authors as having bad Galois orbit data
# (BelyiDB/bad_galois_orbits.txt, 19 May 2023)
BAD = {"3T1-[3,3,3]-3-3-3-g1", "8T13-[6,3,2]-62-3311-2222-g0", "8T49-[5,6,15]-5111-3221-53-g0",
       "8T49-[6,15,2]-62-53-221111-g0", "8T49-[6,5,6]-62-5111-3221-g0", "8T49-[6,6,4]-62-3221-4211-g0",
       "8T49-[7,15,2]-71-53-221111-g0", "8T49-[7,3,5]-71-3311-5111-g0", "8T49-[7,3,6]-71-3311-3221-g0",
       "8T49-[7,4,4]-71-4211-4211-g0", "8T49-[7,6,2]-71-62-221111-g0", "8T49-[7,6,3]-71-62-311111-g0",
       "8T50-[6,10,4]-62-521-41111-g0", "8T50-[6,12,6]-62-431-32111-g0", "8T50-[8,4,4]-8-41111-4211-g0",
       "9T11-[6,3,2]-621-333-22221-g0", "9T9-[4,4,2]-441-441-22221-g0"}

TRIPLE_LINE = re.compile(r"^\[ ([\d, ]+) \],?\s*$")


def _block(text, key):
    i = text.find("s`" + key + " :=")
    if i < 0:
        return None
    j = text.find(";\n", i)
    return text[i:j]


def _triples(block):
    perms = []
    for line in block.splitlines():
        m = TRIPLE_LINE.match(line.strip())
        if m:
            perms.append([int(v) for v in m.group(1).split(",")])
    assert len(perms) % 3 == 0, len(perms)
    return [perms[k:k + 3] for k in range(0, len(perms), 3)]


def _scalar(text, key, cast=str):
    m = re.search(r"s`" + key + r" := (.+?);", text)
    return cast(m.group(1).strip('"')) if m else None


def parse_file(path):
    text = open(path).read()
    name = _scalar(text, "BelyiDBName")
    rec = dict(name=name, degree=_scalar(text, "BelyiDBDegree", int),
               genus=_scalar(text, "BelyiDBGenus", int), size=_scalar(text, "BelyiDBSize", int),
               bad=name in BAD)
    mg = _block(text, "BelyiDBMonodromyGroup")
    m = re.search(r"Order := (\d+)", mg or "")
    rec["group_order"] = int(m.group(1)) if m else None
    go = _block(text, "BelyiDBGaloisOrbits")
    if go is None:
        rec["orbits"] = None
        return rec
    parts = go.split("[ PowerSequence(PermutationGroup<")[1:]
    rec["orbits"] = [_triples(p) for p in parts]
    return rec


def build():
    recs = []
    for path in sorted(glob.glob(os.path.join(DB, "*", "*.m"))):
        recs.append(parse_file(path))
    json.dump(recs, open(OUT, "w"))
    return recs


def load():
    if not os.path.exists(OUT):
        return build()
    return json.load(open(OUT))


def lmfdb_label(name):
    """'9T34-[6,10,6]-6111-522-6111-g0' -> group '9T34', partitions."""
    grp, _, l0, l1, linf, g = name.split("-")
    return grp, [tuple(int(c) for c in l) for l in (l0, l1, linf)]


if __name__ == "__main__":
    import sys
    sys.path.insert(0, HERE)
    from perm import identity, mul
    recs = build()
    with_orbits = [r for r in recs if r["orbits"]]
    print(len(recs), "files;", len(with_orbits), "with Galois orbit data")
    bad_prod = 0
    for r in with_orbits:
        for orb in r["orbits"]:
            for t in orb:
                a, b, c = (tuple(v - 1 for v in p) for p in t)
                if mul(mul(c, b), a) != identity(len(a)):
                    bad_prod += 1
    print("triples violating s_inf*s1*s0 = 1 (right action):", bad_prod)
    split = [r for r in with_orbits if len(r["orbits"]) >= 2]
    print(len(split), "passports with >= 2 Galois orbits;", sum(r["bad"] for r in split), "flagged bad")
