"""Spin explains the reducible Hurwitz curves of rows 5, 6, 8 (sage -python hurwitz_spin_flip.py).

In rows 5, 6, 8 of Table tab:fourteen only the class of sigma_inf fails to split in the double covers of S_9.
Writing sigma_inf = g_lambda g' with g_lambda, g' in split classes, the lifting invariant
z = hat g_0 hat g_1 hat g_lambda hat g' (each lift in a fixed lift of its class) is braid invariant, so constant on
components; conjugating (g_lambda, g') by h in C(sigma_inf) whose lift anticommutes with that of sigma_inf fixes D,
commutes with A_inf and changes z to -z.  Here we check on the two smallest such curves (row 5, g_lambda a 3-cycle,
g' of type 6.3 or 7.2) that the two components are exactly the two fibres of z and that every dessin has the same
number of cusps of each width on both.  Lifts: 16-dimensional spin representation of 2.S_9, transposition (i j) ->
(g_i - g_j)/sqrt2 with g_1..g_9 anticommuting and squaring to 1.
"""
import sys, math
import numpy as np
from collections import Counter, defaultdict
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm import mul, inv
from belyidb import load
from census import convert
from invariants import form
from hurwitz_coalesce import ctype, all_perms_of_type, Canon, Q, Qinv, generates_Sd, generates_transitive, relabel_to


def curves(name, split_point, c3, db):
    orbits = [[convert(t) for t in o] for o in db[name]["orbits"]]
    s0, s1 = orbits[0][0]
    d = len(s0)
    sinf = inv(mul(s0, s1))
    if split_point == "0":
        s0, s1 = s1, sinf
    elif split_point == "1":
        s0, s1 = sinf, s0
    sinf = inv(mul(s0, s1))
    T1, Tinf = ctype(s1), ctype(sinf)
    forms = {}
    for o, orb in enumerate(orbits):
        for k, (a, b) in enumerate(orb):
            c = inv(mul(a, b))
            if split_point == "0":
                a, b = b, c
            elif split_point == "1":
                a, b = c, a
            forms[form((a, b))] = (o, k)
    C3 = all_perms_of_type(d, c3)
    C1 = all_perms_of_type(d, T1)
    rep = s0
    canon = Canon(rep)
    relevant = set()
    for g1 in C1:
        h = inv(mul(rep, g1))
        if ctype(h) != Tinf:
            continue
        for gl in C3:
            relevant.add(ctype(mul(inv(gl), h)))
    tuples = {T: set() for T in relevant}
    for g1 in C1:
        h = inv(mul(rep, g1))
        for gl in C3:
            ginf = mul(inv(gl), h)
            T = ctype(ginf)
            if T in tuples:
                tuples[T].add(canon((rep, g1, gl, ginf)))
    for T4 in sorted(tuples):
        Ni = [t for t in tuples[T4] if generates_Sd(t, d)]
        if not Ni or not any(ctype(mul(t[2], t[3])) == Tinf for t in Ni):
            continue
        idx = {t: i for i, t in enumerate(Ni)}
        act = lambda f: [idx[canon(f(t))] for t in Ni]
        Ainf = act(lambda t: Q(Q(t, 2), 2))
        A1 = act(lambda t: Q(Q(t, 1), 1))
        A0 = act(lambda t: Q(Q(Q(Qinv(t, 1), 0), 0), 1))
        cusp_dessin = {}
        for i, t in enumerate(Ni):
            if ctype(mul(t[2], t[3])) == Tinf and generates_transitive(t[0], t[1], d):
                k = forms.get(form((t[0], t[1])))
                if k is not None:
                    cusp_dessin[i] = k
        yield T4, Ni, A0, A1, Ainf, cusp_dessin

X = np.array([[0, 1], [1, 0]], dtype=complex); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1, -1]).astype(complex); I2 = np.eye(2)
def kron(ms):
    M = np.eye(1)
    for m in ms:
        M = np.kron(M, m)
    return M
m = 4
GAM = []
for k in range(m):
    for P in (X, Y):
        GAM.append(kron([Z] * k + [P] + [I2] * (m - k - 1)))
chi = np.eye(16, dtype=complex)
for g in GAM:
    chi = chi @ g
chi = chi * (1j ** m) if not np.allclose(chi @ chi, np.eye(16)) else chi
# fix phase so that chi^2 = 1
for ph in (1, 1j, -1, -1j):
    if np.allclose((ph * chi) @ (ph * chi), np.eye(16)):
        chi = ph * chi; break
GAM.append(chi)
for a in range(9):
    for b in range(9):
        want = 2 * np.eye(16) if a == b else 0
        assert np.allclose(GAM[a] @ GAM[b] + GAM[b] @ GAM[a], want)
TR = {}
def tlift(i, j):
    if (i, j) not in TR:
        TR[(i, j)] = (GAM[i] - GAM[j]) / math.sqrt(2)
    return TR[(i, j)]

def L(p):
    """lift of the function x -> p[x]; p = t1 o t2 o ... o tk  ->  T(t1)...T(tk)."""
    p = list(p); M = np.eye(16, dtype=complex)
    for i in range(9):
        if p[i] != i:
            j = p[i]
            M = M @ tlift(i, j)
            p = [j if v == i else (i if v == j else v) for v in p]
    return M

def compose(a, b):  # function composition a o b
    return tuple(a[b[x]] for x in range(len(a)))

class Canonical:
    def __init__(self):
        self.ref = {}
    def lift(self, g):
        from hurwitz_coalesce import ctype
        T = ctype(g)
        if T not in self.ref:
            self.ref[T] = (g, L(g))
        r, R = self.ref[T]
        # phi with phi r phi^-1 = g as RIGHT-action conj (conj(r, phi)[phi[p]] = phi[r[p]]): as functions g = phi o r o phi^-1
        phi = relabel_to(r, g)
        P = L(phi)
        return P @ R @ np.linalg.inv(P)

def z4(t, can):
    g0, g1, gl, gi = t
    # right-action product g0 g1 gl gi = 1  <=>  as functions gi o gl o g1 o g0 = id
    M = can.lift(gi) @ can.lift(gl) @ can.lift(g1) @ can.lift(g0)
    if np.allclose(M, np.eye(16)): return 1
    if np.allclose(M, -np.eye(16)): return -1
    raise ValueError("not scalar")



def check_KC1(T, d=9):
    """K_C = 1: the lifts of ALL elements of the centraliser of a representative commute with its lift."""
    r = all_perms_of_type(d, T)[0]
    R = L(r)
    for c in Canon(r).cent:                   # the full centraliser of r, as relabellings phi with phi r phi^-1 = r
        C = L(tuple(c))
        if not np.allclose(C @ R @ np.linalg.inv(C), R):
            return False
    return True


def main():
    name, sp, c3 = "9T34-[14,3,6]-72-33111-3222-g0", "oo", (3, 1, 1, 1, 1, 1, 1)
    db = {r["name"]: r for r in load()}
    for T in [(7, 2), (3, 3, 1, 1, 1), (3, 1, 1, 1, 1, 1, 1), (6, 3), (3, 2, 2, 2)]:  # last: control, K_C = M
        print("class", T, "centraliser lifts commute (K_C = 1):", check_KC1(T), flush=True)
    for T4, Ni, A0, A1, Ainf, cd in curves(name, sp, c3, db):
        if T4 not in [(6, 3), (7, 2)]:
            continue
        N = len(Ni)
        comp = [-1] * N; nc = 0
        for i in range(N):
            if comp[i] >= 0: continue
            comp[i] = nc; todo = [i]
            while todo:
                x = todo.pop()
                for A in (A0, A1, Ainf):
                    if comp[A[x]] < 0:
                        comp[A[x]] = nc; todo.append(A[x])
            nc += 1
        can = Canonical()
        zs = [z4(t, can) for t in Ni]
        byc = defaultdict(Counter)
        for i in range(N):
            byc[comp[i]][zs[i]] += 1
        print(name, "split", sp, "C3", c3, "C4", T4, "|Ni|", N, "components", nc,
              "z per component", {c: dict(v) for c, v in byc.items()}, flush=True)
        per = defaultdict(Counter); seen = set()
        for i in cd:
            if i in seen: continue
            orb = [i]; seen.add(i); y = Ainf[i]
            while y != i:
                orb.append(y); seen.add(y); y = Ainf[y]
            per[cd[i]][(zs[i], len(orb))] += 1
        for k in sorted(per):
            print("   orbit %d dessin %d: cusps by (z, width)" % k, dict(sorted(per[k].items())), flush=True)


if __name__ == "__main__":
    main()
