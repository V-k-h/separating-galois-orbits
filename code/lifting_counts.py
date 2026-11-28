"""Class-counting check of the lifting invariant (sage -python lifting_counts.py [names...]).
Writes data/lifting_counts.json.

For a central extension Eb = E/K of G (K as in lifting_invariant.py, so that every class of c
lifts to a class of Eb of the same size) and lifted classes C0^, C1^, Coo^, the number of
triples (x0, x1, xoo) in C0^ x C1^ x Coo^ with x0 x1 xoo = z (z central) is

    N_z = |C0||C1||Coo| / |Eb| * sum_chi chi(C0^) chi(C1^) chi(Coo^) conj(chi(z)) / chi(1)^2,

and it equals the number of triples (s0, s1, soo) in C0 x C1 x Coo with product 1 and lifting
invariant z.  For each passport this script checks, for every refined passport occurring:
  (1) N_z from the character table of Eb = N_z from enumerating the triples;
  (2) generating triples with invariant z, divided by |G|, = number of pairs (dessin, coset of
      G in N_{S_d}(G)) with that refined passport and invariant z, from the BelyiDB triples.
For A_9 and S_9 (matrix Schur cover) it checks (1) with GAP's generic table of 2.Sym(9) and
the vanishing of the faithful part of the sum.
"""
import json
import os
import sys
from fractions import Fraction
from math import gcd

from belyidb import load
from census import convert
from lifting_invariant import P, passport_setup, spin_setup

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")

NAMES = [
    "7T6-[5,4,6]-511-421-322-g0",
    "9T34-[8,3,6]-81-3111111-63-g0",
    "7T6-[7,4,4]-7-421-421-g1",
    "7T6-[7,4,5]-7-421-511-g1",
    "7T6-[7,4,6]-7-421-322-g1",
    "7T6-[7,5,3]-7-511-331-g1",
    "7T6-[7,5,5]-7-511-511-g1",
    "7T6-[7,5,6]-7-511-322-g1",
    "8T48-[7,7,3]-71-71-3311-g1",
    "9T23-[6,6,6]-621-621-621-g1",
    "7T6-[7,7,3]-7-7-331-g2",
    "7T6-[7,7,6]-7-7-322-g2",
]


def rat(x):
    """A rational GAP cyclotomic as a Fraction (asserts rationality)."""
    from sage.all import libgap
    assert bool(libgap.IsRat(x)), x
    return Fraction(int(libgap.NumeratorRat(x)), int(libgap.DenominatorRat(x)))


def class_index(st, g):
    return next(k for k, kk in enumerate(st["classes"]) if bool(g in kk))


def lift_in(st, g):
    """The lift of g in the chosen lifted class (an element of E)."""
    from sage.all import libgap
    j = class_index(st, g)
    h = libgap.RepresentativeAction(st["G"], st["reps"][j], g)
    return st["chosen"][j] ** st["lift"](h)


def dessin_tally(st, orbits):
    """{(j0, j1, joo, z): {orbit: count}} over dessins and cosets of G in N_{S_d}(G), and for
    each dessin the set J(D) of pairs (refined passport, z) over the cosets."""
    from sage.all import libgap
    G, d = st["G"], st["d"]
    Sd = libgap.SymmetricGroup(d)
    N = libgap.Normalizer(Sd, G)
    cosets = list(libgap.RightTransversal(N, G))
    Mq = list(libgap.AsSortedList(st["Mq"]))
    tally, J = {}, []
    for o, orb in enumerate(orbits):
        J.append([])
        for s0, s1 in orb:
            pi = libgap.RepresentativeAction(Sd, libgap.Group([P(s0), P(s1)]), G)
            jd = set()
            for n in cosets:
                g0, g1 = P(s0) ** (pi * n), P(s1) ** (pi * n)
                ginf = (g0 * g1) ** -1
                prod = lift_in(st, g0) * lift_in(st, g1) * lift_in(st, ginf)
                z = Mq.index(libgap.Image(st["hom"], prod))
                key = (class_index(st, g0), class_index(st, g1), class_index(st, ginf), z)
                tally.setdefault(key, {}).setdefault(o, 0)
                tally[key][o] += 1
                jd.add(key)
            J[-1].append(frozenset(jd))
    return tally, len(cosets), J


def joint(st, J):
    """The joint invariant: J(D) up to simultaneous powering of the classes and of z by a
    unit u (u-th powers of the local monodromy and of the central value, as for a Galois
    conjugate with cyclotomic character u^-1).  Returns (constant on orbits, canonical form
    per orbit)."""
    from sage.all import libgap
    Mq = list(libgap.AsSortedList(st["Mq"]))
    C = st["classes"]
    n = 1                              # powering depends on u modulo the orders involved
    for k in [int(libgap.Order(r)) for r in st["reps"]] + [int(libgap.Exponent(st["Mq"]))]:
        n = n * k // gcd(n, k)
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    pc = {u: [class_index(st, st["reps"][j] ** u) for j in range(len(C))] for u in units}
    pz = {u: [Mq.index(m ** u) for m in Mq] for u in units}

    def canon(js):
        return min(tuple(sorted((pc[u][a], pc[u][b], pc[u][c], pz[u][z]) for a, b, c, z in js))
                   for u in units)
    const = all(len({canon(js) for js in orb}) == 1 for orb in J)
    return const, [canon(orb[0]) for orb in J]


def enumerate_triples(st, j0, j1, jinf):
    """{z: (all, generating)} for triples in C_j0 x C_j1 x C_jinf with product 1, times |C_j0|."""
    from sage.all import libgap
    G = st["G"]
    Gsize = int(G.Size())
    Mq = list(libgap.AsSortedList(st["Mq"]))
    C = st["classes"]
    s0 = st["reps"][j0]
    l0 = st["chosen"][j0]
    out = {}
    for s1 in libgap.AsList(C[j1]):
        sinf = (s0 * s1) ** -1
        if not bool(sinf in C[jinf]):
            continue
        prod = l0 * lift_in(st, s1) * lift_in(st, sinf)
        z = Mq.index(libgap.Image(st["hom"], prod))
        H = libgap.Group([s0, s1])
        gen = int(H.Size()) == Gsize
        a, b = out.get(z, (0, 0))
        out[z] = (a + 1, b + int(gen))
    n0 = int(libgap.Size(C[j0]))
    return {z: (a * n0, b * n0) for z, (a, b) in out.items()}


def frobenius(st, j0, j1, jinf):
    """{z: N_z} from the character table of Eb = E/K, with per-character terms."""
    from sage.all import libgap
    E, K = st["E"], st["K"]
    nat = libgap.NaturalHomomorphismByNormalSubgroup(E, K)
    Eb = libgap.Image(nat)
    tbl = libgap.CharacterTable(Eb)
    irr = list(libgap.Irr(tbl))
    val = libgap.eval("function(chi, g) return g^chi; end")
    xs = [libgap.Image(nat, st["chosen"][j]) for j in (j0, j1, jinf)]
    for j, x in zip((j0, j1, jinf), xs):     # lifted classes have the size of the class below
        assert int(libgap.Size(libgap.ConjugacyClass(Eb, x))) == int(libgap.Size(st["classes"][j]))
    Mq = list(libgap.AsSortedList(st["Mq"]))
    # central elements of Eb in the order of Mq: Mq = M/K, and nat restricted to M has kernel K
    Mlist = list(libgap.AsList(st["M"]))
    zs = {}
    for m in Mlist:
        zs.setdefault(Mq.index(libgap.Image(st["hom"], m)), libgap.Image(nat, m))
    sizes = [int(libgap.Size(st["classes"][j])) for j in (j0, j1, jinf)]
    pref = Fraction(sizes[0] * sizes[1] * sizes[2], int(Eb.Size()))
    res, terms = {}, []
    for chi in irr:
        deg = val(chi, libgap.One(Eb))
        t = val(chi, xs[0]) * val(chi, xs[1]) * val(chi, xs[2]) / (deg * deg)
        cc = {z: val(chi, zz) / deg for z, zz in zs.items()}       # central character
        terms.append(dict(deg=int(deg), term=str(t * deg), central=str(cc)))
        for z, zz in zs.items():
            res[z] = res.get(z, 0) + t * libgap.ComplexConjugate(val(chi, zz))
    return {z: pref * rat(v) for z, v in res.items()}, terms


def spin_check(st, j0, j1, jinf):
    """S_9 / A_9: Frobenius sum in GAP's generic table of 2.Sym(9), and enumeration."""
    from sage.all import libgap
    libgap.eval('LoadPackage("ctbllib")')
    d = st["d"]
    t = libgap.eval(f'CharacterTable("DoubleCoverSymmetric", {d})')
    cp = libgap.ClassParameters(t)
    irr = list(libgap.Irr(t))
    sizes = list(libgap.SizesConjugacyClasses(t))

    def ctype(g):
        return sorted((int(x) for x in libgap.CycleLengths(g, list(range(1, d + 1)))), reverse=True)

    def pos(lam, k):
        for i in range(len(sizes)):
            if int(cp[i][0]) == k and sorted((int(a) for a in cp[i][1]), reverse=True) == lam:
                return i
        raise ValueError(lam)
    lams = [ctype(st["reps"][j]) for j in (j0, j1, jinf)]
    out = {}
    for ks in [(1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2)]:
        ps = [pos(lam, k) for lam, k in zip(lams, ks)]
        pref = Fraction(int(sizes[ps[0]]) * int(sizes[ps[1]]) * int(sizes[ps[2]]), int(libgap.Size(t)))
        tot = {0: 0, 1: 0}
        faithful = 0
        for chi in irr:
            deg = chi[0]
            sgn = chi[1] / deg          # class 2 is the central involution
            term = chi[ps[0]] * chi[ps[1]] * chi[ps[2]] / deg     # times conj(chi(z)) / chi(1)
            tot[0] += term
            tot[1] += term * sgn
            if bool(sgn == -1):
                assert bool(term == 0)      # Schur: no spin character is nonzero on 8.1 and 6.3
                faithful += term
        out[str(ks)] = dict(N_one=str(pref * rat(tot[0])), N_z=str(pref * rat(tot[1])),
                            faithful_sum=str(faithful))
    return out


def main(names, raw=False):
    """raw=True: K = K_c and arbitrary lifted classes (lifting_joint.raw_setup); the class
    counts hold for any choice of lifted classes, so this checks the uncoarsened values."""
    from sage.all import libgap
    db = {r["name"]: r for r in load()}
    report = []
    for name in names:
        orbits = [[convert(t) for t in o] for o in db[name]["orbits"]]
        s0, s1 = orbits[0][0]
        d = len(s0)
        G = libgap.Group([P(s0), P(s1)])
        reps = [P(s0), P(s1), (P(s0) * P(s1)) ** -1]
        spin = d >= 9 and int(G.Size()) in (362880, 181440)
        if raw:
            from lifting_joint import raw_setup
            st = raw_setup(G, d, reps)
            st["chosen"] = dict(enumerate(st["lifts"]))
            spin = False
        else:
            st = spin_setup(G, d, reps) if spin else passport_setup(G, d, reps)
        Gsize = int(G.Size())
        tally, ncos, J = dessin_tally(st, orbits)
        jconst, jforms = (None, [None] * len(J)) if raw else joint(st, J)
        classes_of = {}
        for k, f in enumerate(jforms):
            classes_of.setdefault(f, []).append(k)
        keys = sorted({k[:3] for k in tally})
        rec = dict(name=name, G=Gsize, Mq=st["Mq_size"], cosets=ncos,
                   orbit_sizes=[len(o) for o in orbits], joint_constant=jconst,
                   joint_partition=sorted(classes_of.values()),
                   joint=[[list(t) for t in f] for f in jforms] if not raw else None, refined=[])
        ok = True
        for (j0, j1, jinf) in keys:
            en = enumerate_triples(st, j0, j1, jinf)
            fr, terms = (None, None) if spin else frobenius(st, j0, j1, jinf)
            r2 = dict(classes=[j0, j1, jinf], values={})
            for z in sorted(set(en) | {k[3] for k in tally if k[:3] == (j0, j1, jinf)} | set(fr or {})):
                a, b = en.get(z, (0, 0))
                dt = tally.get((j0, j1, jinf, z), {})
                v = dict(enum_all=a, enum_gen=b, dessins_x_cosets=sum(dt.values()),
                         per_orbit={str(k): c for k, c in sorted(dt.items())})
                if fr is not None:
                    v["frobenius"] = str(fr.get(z, 0))
                    ok &= fr.get(z, 0) == a
                ok &= b == Gsize * sum(dt.values())
                r2["values"][str(z)] = v
            if spin:
                r2["spin_table"] = spin_check(st, j0, j1, jinf)
            else:
                r2["terms"] = terms
            rec["refined"].append(r2)
        rec["checks_pass"] = bool(ok)
        report.append(rec)
        print(name, "Mq", st["Mq_size"], "orbits", rec["orbit_sizes"], "pass" if ok else "FAIL",
              "joint", rec["joint_partition"], "constant" if jconst else "NONCONSTANT", flush=True)
        for r2 in rec["refined"]:
            print("   classes", r2["classes"], {z: (v.get("frobenius"), v["enum_all"], v["enum_gen"],
                                                     v["per_orbit"]) for z, v in r2["values"].items()},
                  flush=True)
            if "spin_table" in r2:
                print("   spin", r2["spin_table"], flush=True)
        out = "lifting_counts_raw.json" if raw else "lifting_counts.json"
        json.dump(report, open(os.path.join(DATA, out), "w"), indent=1)


RAW_NAMES = [
    "8T50-[10,10,3]-521-521-3311-g0",
    "7T7-[10,10,3]-52-52-331-g1",
    "7T7-[12,12,3]-43-43-331-g1",
    "8T49-[6,6,3]-62-62-3311-g1",
    "9T23-[6,6,6]-621-621-621-g1",
    "7T7-[7,12,12]-7-43-43-g2",
]

if __name__ == "__main__":
    if sys.argv[1:2] == ["--raw"]:
        main(sys.argv[2:] or RAW_NAMES, raw=True)
    else:
        main(sys.argv[1:] or NAMES)
