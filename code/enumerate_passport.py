"""Enumerate all dessins with given cycle types (lambda0, lambda1, lambda_inf),
up to simultaneous conjugation in S_d, by brute force over one class.

Usage: sage -python enumerate_passport.py 9 6,1,1,1 5,2,2 6,1,1,1
"""
import json
import sys

from perm import (all_of_type, canonical, cycle_str, cycle_type, from_cycles,
                  genus, is_transitive, mul, s_inf, transitive_id)


def enumerate_passport(d, l0, l1, linf):
    l0, l1, linf = (tuple(sorted(l, reverse=True)) for l in (l0, l1, linf))
    # fix s0 to a standard representative of its class
    cyc, k = [], 1
    for part in l0:
        cyc.append(list(range(k, k + part)))
        k += part
    s0 = from_cycles(cyc, d)
    found = {}
    for s1 in all_of_type(d, l1):
        if cycle_type(s_inf(s0, s1)) != linf:
            continue
        if not is_transitive((s0, s1)):
            continue
        form, aut = canonical((s0, s1))
        if form not in found:
            found[form] = aut
    out = []
    for form, aut in sorted(found.items()):
        a, b = form
        order, tid = transitive_id((a, b))
        out.append(dict(s0=a, s1=b, aut=aut, genus=genus(a, b),
                        group_order=order, group=tid,
                        cycles=[cycle_str(a), cycle_str(b), cycle_str(s_inf(a, b))]))
    return out


if __name__ == "__main__":
    d = int(sys.argv[1])
    lams = [tuple(int(x) for x in s.split(",")) for s in sys.argv[2:5]]
    res = enumerate_passport(d, *lams)
    for r in res:
        print(json.dumps({k: r[k] for k in ("cycles", "aut", "genus", "group", "group_order")}))
    print(len(res), "dessins")
