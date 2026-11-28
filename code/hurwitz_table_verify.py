"""Independent recomputation of the seven Hurwitz curves of Table tab:hurwitzsep (sage -python hurwitz_table_verify.py).

Uses hurwitz_lb_verify.config (second entry fixed, breadth-first canonical forms, explicit check of the branch
cycle relation), which shares no code with hurwitz_coalesce.py.  That function takes all transitive 4-tuples;
hurwitz_coalesce.py takes those generating a group containing A_d.  A cusp coalescing to a dessin with group A_d or
S_d lies on a component all of whose tuples generate a group containing A_d (braids preserve the generated group),
so the per-dessin invariants are the same.  They are compared with the Fir logs.
Writes data/hurwitz_table_verify.log.
"""
import ast
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from belyidb import load  # noqa: E402
from census import convert  # noqa: E402
from hurwitz_lb_verify import config  # noqa: E402

DATA = os.path.join(HERE, "..", "data")
CURVES = [  # row, passport, split point, class of g_lambda, class of g'
    (1, "8T50-[10,10,3]-521-521-3311-g0", "0", (4, 1, 1, 1, 1), (2, 2, 2, 2)),
    (9, "7T7-[5,12,12]-511-43-43-g1", "0", (4, 1, 1, 1), (4, 1, 1, 1)),
    (10, "7T7-[6,6,5]-61-61-511-g1", "oo", (4, 1, 1, 1), (4, 1, 1, 1)),
    (11, "7T7-[7,4,10]-7-4111-52-g1", "0", (4, 1, 1, 1), (4, 1, 1, 1)),
    (12, "8T50-[8,4,4]-8-41111-44-g1", "0", (4, 1, 1, 1, 1), (2, 2, 2, 2)),
    (13, "8T50-[8,4,6]-8-41111-62-g1", "0", (4, 1, 1, 1, 1), (2, 2, 2, 2)),
    (14, "7T6-[7,7,6]-7-7-322-g2", "oo", (2, 2, 1, 1, 1), (2, 2, 1, 1, 1)),
]


def logged(name, point, c3, c4):
    """Per-dessin invariants {(orbit, dessin): {(deg, genus, width): count}} from the Fir logs."""
    pat = re.compile(r"(\S+)\s+split (\S+)\s+C3=(\([^)]*\))\s+C4=(\([^)]*\)): \|Ni\| = (\d+)")
    for f in sorted(glob.glob(os.path.join(DATA, "hurwitz_fir*", "*.log"))):
        cur = None
        out = {}
        for line in open(f):
            m = pat.match(line)
            if m:
                if cur:
                    return out
                cur = (m.group(1) == name and m.group(2) == point and ast.literal_eval(m.group(3)) == c3
                       and ast.literal_eval(m.group(4)) == c4)
                continue
            m = re.match(r"\s+orbit (\d+) dessin (\d+): (\{.*\})", line)
            if m and cur:
                out[(int(m.group(1)), int(m.group(2)))] = ast.literal_eval(m.group(3))
        if cur:
            return out
    return None


def main():
    db = {r["name"]: r for r in load()}
    lines, ok_all = [], True
    for row, name, point, c3, c4 in CURVES:
        idx, dessins = [], []
        for oi, orb in enumerate(db[name]["orbits"]):
            for ti, t in enumerate(orb):
                idx.append((oi, ti))
                dessins.append(convert(t))
        mine, n = config(dessins, point, c3, c4)
        got = {idx[k]: dict(v) for k, v in mine.items()}
        want = logged(name, point, c3, c4)
        ok = want is not None and {k: {tuple(a): b for a, b in v.items()} for k, v in got.items()} == want
        ok_all &= ok
        vals = {}
        for (oi, ti), v in sorted(got.items()):
            vals.setdefault(oi, set()).add(tuple(sorted(v.items())))
        sep = len({frozenset(s) for s in vals.values()}) == len(vals) and all(len(s) == 1 for s in vals.values())
        msg = "row %d %s split %s g_lambda %s g' %s: transitive Nielsen class %d; per-dessin invariants %s the Fir log; " \
              "constant on orbits and distinct between them: %s" % (row, name, point, c3, c4, n,
                                                                   "AGREE WITH" if ok else "DIFFER FROM", sep)
        print(msg, flush=True)
        lines.append(msg)
    lines.append("all agree: %s" % ok_all)
    print(lines[-1])
    open(os.path.join(DATA, "hurwitz_table_verify.log"), "w").write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
