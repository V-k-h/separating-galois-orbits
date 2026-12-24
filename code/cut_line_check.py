"""Cut-line points of the certified wreath recursions (Appendix A, "Certified wreath recursions").

    sage -python cut_line_check.py > ../data/cut_line_check.log

certified_words.on_lines decides, for a fibre point over b = 1/2 whose certified box meets a cut line Re z = 0 or 1,
whether the point lies on the line, using the unique root in QQbar inside the box.  Before 2026-11-28 the root was
chosen as the one nearest to the box centre.  For every map of certified_words.py (the census maps, the library and
the Singerman realisations) this script recomputes the certified fibre boxes exactly as certified_recursion does,
without the path tracking, and checks at every such point that the root in the box is unique and is the nearest
root, so that the certified recursions stored in data/certified_words_*.json are those of the corrected code.
"""
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import certified_words as cw                       # noqa: E402

STATS = Counter()
POINTS = []


class FibreDone(AssertionError):
    pass


def fibre_only(F, order_points):
    from sage.all import QQbar, PolynomialRing as PR
    wb = cw.path_ball(0, 0.0, 0.0)
    fib = [cw.point_box(F, complex(z), wb, cw.B) for z in order_points]
    assert all(p is not None for p in fib), "fibre point not certified"
    assert len(fib) == F.n and cw.disjoint(fib), "fibre not separated"
    for pb in fib:
        for a in (0, 1):
            if cw.side(*pb, a) != 0:
                continue
            R = PR(QQbar, "x")
            num, den = F.exact
            P = R([QQbar(c) for c in num]) - QQbar(1) / 2 * R([QQbar(c) for c in den])
            roots = [r for r, _ in P.roots(QQbar)]
            c, rad = pb
            cr, ci, rr = cw.qf(c.real), cw.qf(c.imag), cw.qf(rad)
            inside = [t for t in roots if cr - rr < t.real() < cr + rr and ci - rr < t.imag() < ci + rr]
            nearest = min(roots, key=lambda t: abs(complex(t) - complex(c)))
            assert len(inside) == 1, "%d roots in the box" % len(inside)
            assert inside[0] == nearest, "nearest root is not the root in the box"
            on = inside[0].real() == a
            STATS["points meeting a cut line"] += 1
            STATS["of which exactly on the line" if on else "of which off the line (undecided side)"] += 1
            POINTS.append((CURRENT[0], a, on))
            cw.on_lines(F, pb)                     # the corrected routine itself
    STATS["maps"] += 1
    raise FibreDone("fibre only")


CURRENT = [None]


def compare(name, F, num, den, stored, normalise=True, up_to_relabelling=False):
    CURRENT[0] = name
    if normalise:
        s = max(abs(num).max(), abs(den).max())
        num, den = num / s, den / s
    try:
        fibre_only(F, cw.fibre(num, den, cw.B))
    except FibreDone:
        pass
    return dict(name=name, degree=F.n, agree=True)


def main():
    cw.certified_recursion = fibre_only
    cw.compare = compare
    cw.census_maps()
    n_census = STATS["maps"]
    lib = cw.library_maps()
    n_lib = STATS["maps"] - n_census
    assert not [r for r in lib if r.get("error")], [r for r in lib if r.get("error")][:3]
    CURRENT[0] = "singerman"
    res = cw.singerman_maps()
    n_sing = STATS["maps"] - n_census - n_lib
    errors = [r for r in res if r.get("error") not in (None, "fibre only")]
    assert not errors, errors[:3]
    print("(the lines 'DISAGREE fibre only' above mean only that the path tracking was skipped on purpose)")
    print("maps: census %d, library %d, Singerman %d" % (n_census, n_lib, n_sing))
    for k in ("points meeting a cut line", "of which exactly on the line", "of which off the line (undecided side)"):
        print(k, STATS[k])
    for name, a, on in POINTS:
        print("   ", name, "Re z = %d" % a, "on the line" if on else "off the line")
    print("ALL CHECKS PASSED: at every such point the root in the certified box is unique and is the nearest root")


if __name__ == "__main__":
    main()
