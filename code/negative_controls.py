"""Negative controls for the exact checks of the data check and of Lemma lem:peripheral
(sage -python negative_controls.py).

* census_belyi_check: phi + 1/7 (branch values 1/7 and 8/7 besides 0, 1, oo) must be rejected, and phi^2 (still a
  Belyi map, of degree 2d) accepted, in genus 0, 1 and 2, including a genus-2 model with two points at infinity
  (which needs the second chart).
* biset_certificate (Lemma lem:peripheral): the stored recursion of library map 50 must pass, and the recursions
  obtained by inverting a word, exchanging two sections or inserting a commutator must be rejected.
Writes data/negative_controls.log.
"""
import copy
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sympy as S  # noqa: E402
from sage.all import QQ  # noqa: E402

import biset_certificate as BC  # noqa: E402
import census_belyi_check as C  # noqa: E402
from belyidb_maps import raw_maps, sage_map  # noqa: E402

LINES = []


def say(s):
    print(s, flush=True)
    LINES.append(s)


def expect(label, got, want):
    say("%s: %s (expected %s)" % (label, got, want))
    assert bool(got) == want, label


def belyi_controls():
    rec = [r for r in raw_maps("8T49-[15,4,4]-53-4211-4211-g0") if r["genus0"]][0]
    K, f = sage_map(rec)
    expect("genus 0, stored map", C.genus0(K, f, 8)[0], True)
    expect("genus 0, phi + 1/7", C.genus0(K, f + QQ(1) / 7, 8)[0], False)
    expect("genus 0, phi^2", C.genus0(K, f ** 2, 16)[0], True)
    for name, g, d in (("7T6-[7,5,5]-7-511-511-g1", 1, 7), ("5T1-[5,5,5]-5-5-5-g2", 2, 5),
                       ("6T16-[6,6,5]-6-6-51-g2", 2, 6)):
        k, fc, cv, ex = C.curve_maps(name, g)[0]
        expect("%s, stored map" % name, C.curve_check(k, fc, cv, ex, d, g)[0], True)
        expect("%s, phi + 1/7" % name, C.curve_check(k, fc, cv, "(" + ex + ") + 1/7", d, g)[0], False)
        expect("%s, phi^2" % name, C.curve_check(k, fc, cv, "(" + ex + ")^2", 2 * d, g)[0], True)


def biset_controls():
    lib = json.load(open(os.path.join(HERE, "..", "data", "map_library.json")))
    f50 = S.sympify(lib[50]["phi"].replace("^", "**"))
    R = lib[50]["recursion"]

    def passes(R):
        try:
            BC.certify_rational("50", f50, R)
            return True
        except AssertionError:
            return False
    expect("library map 50, stored recursion", passes(R), True)
    R2 = copy.deepcopy(R)
    R2[1][1][2] = [-1]
    expect("library map 50, one word inverted", passes(R2), False)
    R3 = copy.deepcopy(R)
    R3[1][1][0], R3[1][1][1] = R3[1][1][1], R3[1][1][0]
    expect("library map 50, two sections exchanged", passes(R3), False)
    R4 = copy.deepcopy(R)
    R4[0][1][0] = [1, 2, -1, -2]
    expect("library map 50, commutator inserted", passes(R4), False)


def main():
    biset_controls()
    belyi_controls()
    say("all negative controls behave as expected")
    open(os.path.join(HERE, "..", "data", "negative_controls.log"), "w").write("\n".join(LINES) + "\n")


if __name__ == "__main__":
    main()
