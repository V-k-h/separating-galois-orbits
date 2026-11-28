"""Examples for Remark rem:liftrigid (sage -python liftrigid_examples.py): lifts along the
unramified characters of order p of an S_6 dessin (p = 2) and of A_5 and A_6 dessins (p = 3).
Prints the transitive identification and order of each lifted group, with multiplicities."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from perm import mul, inv, cycles
from cyclic_lifts import zn_characters, lift_ident
from sage.all import libgap
def P(cyc, d):
    s = list(range(d))
    for c in cyc:
        for i, x in enumerate(c):
            s[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(s)
def show(name, a, b, p):
    d = len(a)
    G = libgap.Group([libgap.PermList([x + 1 for x in a]), libgap.PermList([x + 1 for x in b])])
    sinf = inv(mul(a, b))
    types = [sorted((len(c) for c in cycles(s)), reverse=True) for s in (a, b, sinf)]
    g = (sum(d - len(cycles(s)) for s in (a, b, sinf)) - 2 * d + 2) // 2
    chars = zn_characters(a, b, {}, p)
    cnt = Counter(tuple(lift_ident(a, b, a0, a1, p)) for a0, a1 in chars)
    print(name, "|G| =", G.Size(), "types", types, "genus", g, "p", p, "#unramified chars", len(chars))
    for k, v in sorted(cnt.items(), key=str):
        print("    ", k, "x", v)
# S6 counterexample
a = P([(1,2,3,4,5,6)], 6); b = P([(1,2,3,5,6,4)], 6)
print("ab =", [tuple(x + 1 for x in c) for c in cycles(mul(a, b)) if len(c) > 1])
show("S6", a, b, 2)
show("A5", P([(1,2,3,4,5)], 5), P([(1,2,4,5,3)], 5), 3)
show("A6", P([(1,2,3,4,5)], 6), P([(2,4,6,3,5)], 6), 3)
