"""Explicit Belyi maps from BelyiDB, rebuilt exactly in Sage (sage -python).

Each passport file defines number fields K_i and maps phi_i in K_i(x) (genus 0) or on
a curve (genus > 0; skipped here).  `genus0_maps(name)` returns the maps as exact
elements of K(x).  `embedded(rec)` yields, for every complex embedding of K, numpy
coefficient arrays and the dessin's monodromy in our convention, identified with a
BelyiDB Galois orbit via canonical forms.
"""
import glob
import os
import re

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DB = os.path.join(HERE, "..", "data", "cache", "BelyiDB", "belyi_db")

_FIELD = re.compile(r"^K(\d+)<nu\d+> := (.+);$")
_MAP0 = re.compile(r"^phi(\d+) := KX\d+!\(")


def path_of(name):
    d = name.split("T")[0]
    return os.path.join(DB, d, name + ".m")


def raw_maps(name):
    lines = open(path_of(name)).read().splitlines()
    fields, maps, curves = {}, {}, {}
    i = 0
    while i < len(lines):
        ln = lines[i].strip()
        m = _FIELD.match(ln)
        if m and "K" + m.group(1) + "<" in ln and ":= K" + m.group(1) + ";" not in ln:
            body = m.group(2)
            if "RationalsAsNumberField" in body:
                fields[int(m.group(1))] = None
            else:
                cs = re.search(r"\| ([^\]]*)\]", body).group(1)
                fields[int(m.group(1))] = [c.strip() for c in cs.split(",")]
        if ln.startswith("X") and ":=" in ln:
            k = int(re.match(r"X(\d+)", ln).group(1))
            curves[k] = "ProjectiveSpace(PolynomialRing" in ln
        m = _MAP0.match(ln)
        if m:
            k = int(m.group(1))
            buf = ln[ln.index("!(") + 1:]
            while not buf.rstrip().endswith(");"):
                i += 1
                buf += lines[i].strip()
            maps[k] = buf.rstrip()[:-1]  # drop final ';'
        i += 1
    out = []
    for k, expr in sorted(maps.items()):
        out.append(dict(index=k, field=fields.get(k), genus0=curves.get(k, False), expr=expr))
    return out


def sage_map(rec):
    """Exact map as an element of K(x); returns (K, f)."""
    from sage.all import QQ, NumberField, PolynomialRing
    from sage.repl.preparse import preparse
    if rec["field"] is None:
        K = QQ
        nu = QQ(1)
    else:
        R = PolynomialRing(QQ, "t")
        poly = R([QQ(c) for c in rec["field"]])
        if poly.degree() == 1:
            K, nu = QQ, -poly[0] / poly[1]
        else:
            K = NumberField(poly, "nu")
            nu = K.gen()
    Rx = PolynomialRing(K, "x")
    F = Rx.fraction_field()
    # BelyiDB writes the field generator either as nu<index> or, in Magma style, as K.1
    expr = preparse(rec["expr"].replace("K.1", "nu%d" % rec["index"]))
    f = eval(expr, {"x": F.gen(), "nu%d" % rec["index"]: nu, "Integer": __import__("sage.all", fromlist=["Integer"]).Integer,
                    "RealNumber": __import__("sage.all", fromlist=["RealNumber"]).RealNumber})
    return K, F(f)


def numeric(f, emb):
    """numpy (num, den) coefficient arrays (highest degree first) of f under emb."""
    n, d = f.numerator(), f.denominator()
    num = np.array([complex(emb(c)) for c in reversed(n.list())])
    den = np.array([complex(emb(c)) for c in reversed(d.list())])
    s = max(np.abs(num).max(), np.abs(den).max())
    return num / s, den / s


def embeddings(K):
    from sage.all import ComplexField, QQ
    CF = ComplexField(212)
    if K is QQ:
        return [lambda c: CF(c)]
    return list(K.embeddings(CF))


def embedded(name, qidx=None):
    """Yield dicts (index, K, f, emb, num, den, s0, s1, orbit) for genus-0 maps."""
    from census import convert
    from invariants import form
    from monodromy import monodromy
    for rec in raw_maps(name):
        if not rec["genus0"]:
            continue
        K, f = sage_map(rec)
        for e in embeddings(K):
            num, den = numeric(f, e)
            (s0, s1), _ = monodromy(num, den)
            lab = qidx.get(form((s0, s1))) if qidx is not None else None
            yield dict(index=rec["index"], K=K, f=f, emb=e, num=num, den=den, s0=s0, s1=s1, orbit=lab)


if __name__ == "__main__":
    import sys
    from belyidb import load
    from census import quotient_index
    qidx = quotient_index(load())
    name = sys.argv[1]
    for r in embedded(name, qidx):
        print(r["index"], r["K"], r["orbit"])
