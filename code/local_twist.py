"""Local obstruction to quadratic self-twists of rho = MC_{-1}(K) mod p
(sage -python local_twist.py SHARD NSHARDS  /  merge NSHARDS).

A self-twist rho (x) chi = rho with chi(g_x) = -1 forces rho(g_x) ~ -rho(g_x).  The Jordan
type of rho(g_x) at a finite point x in {0, 1} is predicted by the Dettweiler-Reiter rule
for MC_lambda (lambda = -1) from the Jordan type of the signed permutation K(g_x):
    J(a, l) -> J(-a, l)  (a != 1, -1),   J(1, l) -> J(-1, l - 1),   J(-1, l) -> J(1, l + 1),
and rho(g_x) is the identity on a complement: m = 2g - (sum of the sizes above) further
blocks J(1, 1).  Over F_p an l-cycle with sign eps has one Jordan block of size p^v (v = v_p(l)) at each root
of X^{l'} - eps, l' = l / p^v.

For every sampled dessin and p in {3, 5, 7, 11} this script
  (1) computes the actual Jordan type of rho(g_0), rho(g_1) over a splitting field and
      compares it with the DR prediction (including p | l, where the input is not
      semisimple);
  (2) tests whether rho(g_x) ~ -rho(g_x), against the combinatorial criterion (C3):
      p = 3, odd cycles of sigma_x have length 1 or 3, no even cycle has length divisible
      by 3, #(3-cycles) = #(even cycles), and m = 0, i.e. #(fixed points) + #(even cycles)
      = d - 2g   [for x carrying no twisted cycle];
  (3) checks that every self-twist found by symmetric_sampler.py satisfies the local
      condition at each finite point where the character is ramified.
Writes data/local_twist.json (summary) and data/local_twist_points.json (per point).
"""
import glob
import json
import os
import sys
from collections import Counter
from math import gcd

from invariants import form
from middle_convolution import canonical_cells
from perm import cycles
from symmetric_sampler import rho_mats

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
PRIMES = (3, 5, 7, 11)


def lcm(a, b):
    return a * b // gcd(a, b)


def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def signed_cycles(D, P0, x):
    """[(length, sign)] for sigma_x, x in {0, 1}; the canonical cycle is twisted (sign -1)
    when it lies over x and deg Q = d is odd (cf. rho_mats)."""
    fib, cyc = P0
    d = len(D[0])
    out = []
    for c in cycles(D[x]):
        twisted = fib == str(x) and d % 2 == 1 and set(c) == set(cyc)
        out.append((len(c), -1 if twisted else 1))
    return out


def splitting_field(sc, p):
    from sage.all import GF, Mod
    N = 2
    for l, _ in sc:
        N = lcm(N, 2 * (l // p ** vp(l, p)))
    f = int(Mod(p, N).multiplicative_order())
    return GF(p ** f, "z") if f > 1 else GF(p)


def jordan_type(M, F):
    from sage.all import identity_matrix
    M = M.change_ring(F)
    n = M.nrows()
    I = identity_matrix(F, n)
    out = Counter()
    for a, mult in M.charpoly().roots(ring=F):
        A = M - a * I
        ranks, P = [n], I
        for _ in range(mult):
            P = P * A
            ranks.append(P.rank())
        ge = [ranks[j] - ranks[j + 1] for j in range(mult)] + [0]
        for j in range(mult):
            if ge[j] - ge[j + 1]:
                out[(a, j + 1)] += ge[j] - ge[j + 1]
    assert sum(l * c for (_, l), c in out.items()) == n, "charpoly does not split"
    return out


def dr_prediction(sc, p, F, dim):
    from sage.all import PolynomialRing
    X = PolynomialRing(F, "X").gen()
    inp = Counter()
    for l, eps in sc:
        v = vp(l, p)
        for a, m in (X ** (l // p ** v) - eps).roots(ring=F):
            assert m == 1
            inp[(a, p ** v)] += 1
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


def star_ok(As, fields):
    """Dettweiler-Reiter's conditions (*) and (**) for the tuple (A_0, A_1) and all
    tau: no common eigenvector (or common left eigenvector) on which one A_j is 1 and
    the other A_k is a scalar.  For K = Ind chi_S this fails exactly when K has a rank-one
    sub or quotient that is trivial at 0 or at 1."""
    for k in (0, 1):
        F = fields[k]
        Ak, Aj = As[k].change_ring(F), As[1 - k].change_ring(F)
        n = Ak.nrows()
        from sage.all import identity_matrix
        I = identity_matrix(F, n)
        Kj, KjT = (Aj - I).right_kernel(), (Aj - I).transpose().right_kernel()
        for a, _ in Ak.charpoly().roots(ring=F):
            if Kj.intersection((Ak - a * I).right_kernel()).dimension():
                return False
            if KjT.intersection((Ak - a * I).transpose().right_kernel()).dimension():
                return False
    return True


def neg_invariant(T):
    return Counter({(-a, l): c for (a, l), c in T.items()}) == T


def criterion_C3(sc, p):
    """Predicted: rho(g_x) ~ -rho(g_x) for an untwisted point x."""
    if any(e == -1 for _, e in sc):
        return None
    ls = [l for l, _ in sc]
    d = sum(ls)
    even = [l for l in ls if l % 2 == 0]
    return (p == 3 and all(l in (1, 3) for l in ls if l % 2) and all(l % 3 for l in even)
            and sum(l == 3 for l in ls) == len(even)
            and ls.count(1) + len(even) == d - 2 * ((d - 1) // 2))


def samples():
    rows = []
    for fn in sorted(glob.glob(os.path.join(DATA, "selftwist_sample_*.json"))):
        rows += json.load(open(fn))
    uniq = {}
    for r in rows:
        D = (tuple(r["triple"][0]), tuple(r["triple"][1]))
        uniq.setdefault(form(D), (r, D))
    return sorted(uniq.values(), key=lambda t: (t[0]["d"], repr(t[1])))


def shard(k, n):
    out = []
    for r, D in samples()[k::n]:
        P0 = sorted(canonical_cells(*D), key=lambda c: c[0])[0][1]
        rec = dict(d=r["d"], symmetric=r["symmetric"], types=r["types"], twists=r["twists"], points={})
        for p in PRIMES:
            from sage.all import GF
            mats, As = rho_mats(D, P0, GF(p), with_input=True)
            scs = [signed_cycles(D, P0, x) for x in (0, 1)]
            fields = [splitting_field(sc, p) for sc in scs]
            star = star_ok(As, fields)
            for x in (0, 1):
                sc, F = scs[x], fields[x]
                actual = jordan_type(mats[x], F)
                pred = dr_prediction(sc, p, F, mats[x].nrows())
                rec["points"][f"{p}:{x}"] = dict(
                    star=star, dr_ok=actual == pred, neg=neg_invariant(actual), C3=criterion_C3(sc, p),
                    twisted=any(e == -1 for _, e in sc), p_divides=any(l % p == 0 for l, _ in sc))
        out.append(rec)
    json.dump(out, open(os.path.join(DATA, f"local_twist_{k}.json"), "w"))
    print(f"shard {k}: {len(out)} dessins", flush=True)


def merge(n):
    rows = []
    for k in range(n):
        rows += json.load(open(os.path.join(DATA, f"local_twist_{k}.json")))
    st = Counter()
    bad = []
    for r in rows:
        for key, v in r["points"].items():
            p = int(key.split(":")[0])
            st[("points", p)] += 1
            st[("star_fails", p)] += not v["star"]
            st[("dr_ok_given_star", p)] += v["star"] and v["dr_ok"]
            st[("dr_ok_star_and_p_divides", p)] += v["star"] and v["dr_ok"] and v["p_divides"]
            st[("star_and_p_divides", p)] += v["star"] and v["p_divides"]
            st[("dr_fails_without_star", p)] += (not v["star"]) and not v["dr_ok"]
            st[("neg", p, "twisted" if v["twisted"] else "untwisted")] += v["neg"]
            st[("neg_without_star", p)] += v["neg"] and not v["star"]
            if v["star"] and not v["dr_ok"]:
                bad.append(("DR", r["types"], key, v))
            if v["star"] and v["C3"] is not None and v["C3"] != v["neg"]:
                bad.append(("C3", r["types"], key, v))
        # every self-twist satisfies the local condition where chi is ramified at 0 or 1
        for p, tw in r["twists"].items():
            for name, hit in tw.items():
                if hit:
                    st[("selftwist", p, name)] += 1
                    pts = [c for c in name if c in "01"]
                    ok = all(r["points"][f"{p}:{x}"]["neg"] for x in pts)
                    st[("selftwist_local_ok", p, name)] += ok
                    st[("selftwist_C3", p, name)] += all(r["points"][f"{p}:{x}"]["C3"] for x in pts)
    json.dump(rows, open(os.path.join(DATA, "local_twist_points.json"), "w"))
    summary = {repr(k): v for k, v in sorted(st.items(), key=repr)}
    summary["n_dessins"] = len(rows)
    summary["mismatches"] = [repr(b) for b in bad]
    for k, v in summary.items():
        print(k, v)
    json.dump(summary, open(os.path.join(DATA, "local_twist.json"), "w"), indent=1)


if __name__ == "__main__":
    if sys.argv[1] == "merge":
        merge(int(sys.argv[2]))
    else:
        shard(int(sys.argv[1]), int(sys.argv[2]))
