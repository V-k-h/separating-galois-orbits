"""Analyse the extended Hurwitz sweep (data/hurwitz_fir2/*.log): for every Hurwitz curve, the multiset of
(component degree, component genus, cusp width) over the cusps of a dessin is a Galois invariant.  Check that it is
constant on every Galois orbit and report which orbits of each passport it separates
(python3 hurwitz2_analyse.py [DIR ...]; default data/hurwitz_fir2, the round-3 sweep is data/hurwitz_fir3)."""
import ast, glob, re, collections, sys
res = collections.defaultdict(list)       # passport -> list of (curve label, {orbit: set of invariants}, sizes)
DIRS = sys.argv[1:] or ["data/hurwitz_fir2"]
for f in sorted(f for d in DIRS for f in glob.glob(d + "/*.log")):
    cur = None
    for line in open(f):
        m = re.match(r"(\S+)\s+split (\S+)\s+C3=(\S+(?:, \S+)*\))\s+C4=(\([^)]*\)): \|Ni\| = (\d+), (\d+) component", line)
        if m:
            cur = dict(passport=m.group(1), label="split %s C3=%s C4=%s ncomp=%s" % (m.group(2), m.group(3), m.group(4), m.group(6)), inv=collections.defaultdict(set), size=collections.Counter())
            res[m.group(1)].append(cur)
            continue
        m = re.match(r"\s+orbit (\d+) dessin (\d+): (\{.*\})", line)
        if m and cur is not None:
            o = int(m.group(1)); d = ast.literal_eval(m.group(3))
            cur["inv"][o].add(tuple(sorted(d.items())))
            cur["size"][o] += 1
bad = 0
for pas, curves in res.items():
    sizes = curves[0]["size"]
    seps = collections.Counter()
    for c in curves:
        for o, s in c["inv"].items():
            if len(s) != 1:
                bad += 1; print("NOT CONSTANT on orbit", pas, c["label"], o)
        vals = {o: next(iter(s)) for o, s in c["inv"].items()}
        orbs = sorted(vals)
        for i in orbs:
            for j in orbs:
                if i < j and vals[i] != vals[j]:
                    seps[(i, j)] += 1
    print("==", pas, "orbit sizes", dict(sorted(sizes.items())), "curves", len(curves))
    orbs = sorted(sizes)
    for i in orbs:
        for j in orbs:
            if i < j:
                print("   orbits %d,%d (sizes %d,%d): separated by %d of %d curves" % (i, j, sizes[i], sizes[j], seps[(i, j)], len(curves)))
print("non-constant cases:", bad)
