"""Row 12 (8T50-8_4.1^4_4.4, genus 1) at p = 7: valuations of j at the primes above 7.
By the unique bad-reduction shape at 7 (b_1 = 1), bad reduction forces v(j) < 0; so v(j) >= 0 means
potentially good reduction. Run: sage -python row12_j.py"""
import re, sys
sys.path.insert(0, ".")
from sage.all import QQ, NumberField, PolynomialRing, EllipticCurve
from belyidb_maps import path_of

NAME = "8T50-[8,4,4]-8-41111-44-g1"
text = open(path_of(NAME)).read()
R = PolynomialRing(QQ, "t")
fields = {}
for m in re.finditer(r"K(\d+)<nu\d+> := NumberField\(Polynomial\(\[RationalField\(\) \| ([^\]]*)\]\)\)|K(\d+)<nu\d+> := RationalsAsNumberField\(\)", text):
    if m.group(1):
        fields[int(m.group(1))] = [QQ(c) for c in m.group(2).split(",")]
    else:
        fields[int(m.group(3))] = None
seen = set()
for m in re.finditer(r"aInvs(\d+) := \[([^\]]*)\];", text):
    k = int(m.group(1))
    key = (str(fields.get(k)), m.group(2).replace("nu%d" % k, "nu"))
    if key in seen:
        continue
    seen.add(key)
    assert k in fields, k
    if fields[k] is None:
        K = QQ
    else:
        K = NumberField(R(fields[k]), "nu")
    nu = K.gen() if K is not QQ else QQ(1)
    from sage.repl.preparse import preparse
    from sage.all import Integer, RealNumber
    ainv = [K(eval(preparse(a.replace("nu%d" % k, "nu")), {"nu": nu, "Integer": Integer, "RealNumber": RealNumber})) for a in m.group(2).split(",")]
    j = EllipticCurve(K, ainv).j_invariant()
    if K is QQ:
        print("map %d over Q: j = %s, v_7(j) = %d" % (k, j.factor(), j.valuation(7)))
    else:
        out = [(int(P.ramification_index()), int(P.residue_class_degree()), int(j.valuation(P))) for P in K.primes_above(7)]
        print("map %d over %s: (e, f, v_P(j)) at primes above 7: %s" % (k, K.defining_polynomial(), out))
