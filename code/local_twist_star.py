"""The Dettweiler-Reiter rule at the sampled dessins where (*) fails
(sage -python local_twist_star.py SHARD NSHARDS  /  merge NSHARDS).

If (*) fails, chi_S is the restriction of a character eta of pi_1(U_t) that is trivial at 0
or at 1 (Frobenius reciprocity).  eta is quadratic: eta^2 is trivial on pi_1(X^o), hence on
its normal closure, which is pi_1(U_t) since the monodromy group is primitive.  So
K = eta (x) Perm, and for p not dividing d, K = eta + eta (x) W (W the sum-zero module),
MC_{-1}(eta) = 0, and rho = MC_{-1}(eta (x) W), to which the rule applies.

For every sampled dessin of local_twist.py at which (*) fails, and p in {3, 5, 7, 11}, this
script finds all quadratic eta = (eta(g0), eta(g1)) trivial at 0 or 1 that occur as a rank-one
subrepresentation of K, and at each untwisted finite point with p not dividing d compares the
actual Jordan type of rho(g_x) with the rule applied to eta (x) W (the input of K with one
block J(eta(g_x), 1) removed).
Writes data/local_twist_star.json (summary) and data/local_twist_star_points.json.
"""
import json
import os
import sys
from collections import Counter

from local_twist import (samples, signed_cycles, splitting_field, jordan_type, star_ok,
                         neg_invariant, vp, PRIMES)
from middle_convolution import canonical_cells
from symmetric_sampler import rho_mats

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def dr_rule(inp, F, dim):
    one = F(1)
    out = Counter()
    for (a, l), c in inp.items():
        if a == one:
            if l > 1:
                out[(-one, l - 1)] += c
        elif a == -one:
            out[(one, l + 1)] += c
        else:
            out[(-a, l)] += c
    m = dim - sum(l * c for (_, l), c in out.items())
    if m < 0:
        return None
    if m:
        out[(one, 1)] += m
    return out


def shard(k, n):
    from sage.all import GF, identity_matrix, PolynomialRing
    res = []
    for r, D in samples()[k::n]:
        P0 = sorted(canonical_cells(*D), key=lambda c: c[0])[0][1]
        d = len(D[0])
        recs = []
        for p in PRIMES:
            mats, As = rho_mats(D, P0, GF(p), with_input=True)
            scs = [signed_cycles(D, P0, x) for x in (0, 1)]
            fields = [splitting_field(sc, p) for sc in scs]
            if star_ok(As, fields):
                recs = []
                break
            F = GF(p)
            I = identity_matrix(F, d)
            etas = [(e0, e1) for e0 in (1, -1) for e1 in (1, -1) if (e0, e1) != (-1, -1)
                    and (As[0] - e0 * I).right_kernel().intersection((As[1] - e1 * I).right_kernel()).dimension()]
            rec = dict(d=d, types=r["types"], p=p, etas=etas, points={})
            for x in (0, 1):
                sc, Fx = scs[x], fields[x]
                actual = jordan_type(mats[x], Fx)
                info = dict(cycle=[l for l, _ in sc], twisted=any(e == -1 for _, e in sc),
                            neg=neg_invariant(actual))
                if len(etas) == 1 and d % p and not info["twisted"]:
                    ex = etas[0][x]
                    X = PolynomialRing(Fx, "X").gen()
                    inp = Counter()
                    for l, _ in sc:
                        v = vp(l, p)
                        for a, _m in (X ** (l // p ** v) - Fx(ex) ** (l // p ** v)).roots(ring=Fx):
                            inp[(a, p ** v)] += 1
                    inp[(Fx(ex), 1)] -= 1          # remove the summand eta
                    inp = +inp
                    info["corrected_ok"] = dr_rule(inp, Fx, mats[x].nrows()) == actual
                rec["points"][str(x)] = info
            recs.append(rec)
        res += recs
    json.dump(res, open(os.path.join(DATA, f"local_twist_star_{k}.json"), "w"))
    print(f"shard {k}: {len(res)} records", flush=True)


def merge(n):
    rows = []
    for k in range(n):
        rows += json.load(open(os.path.join(DATA, f"local_twist_star_{k}.json")))
    st = Counter()
    for r in rows:
        st["records (dessin, p) without (*)"] += 1
        st[f"number of quadratic eta = {len(r['etas'])}"] += 1
        for x, v in r["points"].items():
            if "corrected_ok" in v:
                st["corrected rule tested"] += 1
                st["corrected rule agrees"] += v["corrected_ok"]
            elif v["twisted"]:
                st["skipped: twisted"] += 1
            else:
                st["skipped: p divides d"] += 1
            if len(v["cycle"]) == 1 and r["d"] % 2 == 0 and not v["twisted"]:
                st[f"d-cycle points (d even): eta(g_x) = {r['etas'][0][int(x)]}, neg = {v['neg']}"] += 1
    st = dict(sorted(st.items()))
    for key, val in st.items():
        print(f"{key}: {val}")
    json.dump(st, open(os.path.join(DATA, "local_twist_star.json"), "w"), indent=1)
    json.dump(rows, open(os.path.join(DATA, "local_twist_star_points.json"), "w"))


if __name__ == "__main__":
    if sys.argv[1] == "merge":
        merge(int(sys.argv[2]))
    else:
        shard(int(sys.argv[1]), int(sys.argv[2]))
