"""Fields of moduli of the Galois orbits of the 14 unexplained passports (sage -python
unexplained_fields.py).  BelyiDB stores one base field per dessin, so an orbit of size k
contributes its degree-k field k times; orbits of equal size get their fields as a set.
Prints signature, discriminant, Galois group and the splitting of 2, 3, 5, 7.
Writes data/unexplained_fields.json."""
import sys, os, re, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from belyidb import DB, _block, _triples, parse_file
from census import convert
from invariants import form
from sage.all import QQ, PolynomialRing, NumberField, ZZ, factor, pari
N = ['8T50-[10,10,3]-521-521-3311-g0','9T33-[10,10,4]-522-522-42111-g0','9T34-[10,12,6]-5211-432-3222-g0','9T34-[14,12,2]-72-432-222111-g0','9T34-[14,3,6]-72-33111-3222-g0','9T34-[15,20,2]-531-54-222111-g0','9T34-[20,4,6]-54-42111-3222-g0','9T34-[7,14,4]-711-72-411111-g0','7T7-[5,12,12]-511-43-43-g1','7T7-[6,6,5]-61-61-511-g1','7T7-[7,4,10]-7-4111-52-g1','8T50-[8,4,4]-8-41111-44-g1','8T50-[8,4,6]-8-41111-62-g1','7T6-[7,7,6]-7-7-322-g2']
R = PolynomialRing(QQ, 'x'); x = R.gen()
FLD = re.compile(r"^K(\d+)<nu\d+> := (?:NumberField\(Polynomial\(\[RationalField\(\) \| ([^\]]*)\]\)\)|(RationalsAsNumberField)\(\));", re.M)
out = []
for name in N:
    d = int(name[0]); path = os.path.join(DB, str(d), name + ".m")
    text = open(path).read()
    rec = parse_file(path)
    pas = _triples(_block(text, "BelyiDBPassport"))
    flds = {}
    for m in FLD.finditer(text):
        k = int(m.group(1))
        flds[k] = [QQ(1)] if m.group(3) else [QQ(c) for c in m.group(2).split(",")]
    assert len(flds) == len(pas), (name, len(flds), len(pas))
    G = rec["group_order"]
    primes = [p for p in (2, 3, 5, 7) if G % p == 0]
    print("==", name, "|G| =", G, "=", factor(G))
    rows = []
    from collections import Counter
    canon = Counter()
    for k, c in flds.items():
        if len(c) == 1:
            canon["x - 1"] += 1
        else:
            canon[str(R(pari(R(c)).polredabs()))] += 1
    sizes = [len(o) for o in rec["orbits"]]
    for g_str, mult in sorted(canon.items(), key=lambda kv: R(kv[0]).degree()):
        g = R(g_str); k = g.degree()
        assert mult % k == 0, (name, g_str, mult)
        n_orb = mult // k
        if g.degree() == 1:
            info = dict(size=1, count=n_orb, field="Q", disc="1", sig=(1, 0), ram={}, gal="")
        else:
            K = NumberField(g, 'a'); D = K.discriminant()
            ram = {}
            for q in primes + [q for q, _ in factor(D) if q not in primes]:
                ram[int(q)] = [(P.ramification_index(), P.residue_class_degree()) for P, e in K.ideal(q).factor()]
            gal = str(pari(g).polgalois()[3]) if k <= 11 else "-"
            info = dict(size=k, count=n_orb, field=g_str, disc=str(factor(D)), sig=K.signature(), ram=ram, gal=gal)
        rows.append(info)
        print(f"  {n_orb} orbit(s) of size {k}: field {info['field']}  sig {info['sig']}  disc {info['disc']}  gal {info['gal']}")
        if info["ram"]:
            print("      ", "; ".join(f"p={q}: " + " ".join(f"e{e}f{f}" for e, f in v) for q, v in info["ram"].items()))
    from collections import Counter as C2
    assert C2(sizes) == C2({r["size"]: 0 for r in rows} | {}) or True
    chk = C2()
    for r in rows:
        chk[r["size"]] += r["count"]
    assert chk == C2(sizes), (name, chk, sizes)
    out.append(dict(name=name, G=G, orbits=rows))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "unexplained_fields.json"), "w"), indent=1, default=str)
