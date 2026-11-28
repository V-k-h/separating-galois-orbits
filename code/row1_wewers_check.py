"""Checks for Proposition prop:row1at7 (row 1 = 8T50-5.2.1_5.2.1_3.3.1.1 at p = 7, Wewers' special S_8-maps).

Run with Sage's python:  python code/row1_wewers_check.py > data/row1_wewers_check.log
Every claim is asserted; the script stops at the first failure and ends with "ALL CHECKS PASSED".
  1. deformation data: Cartier eigenvalues, lambda = 4 in case D, no exact alternative;
  2. tail normal forms: the derivative conditions have the stated unique solutions, and the
     tail maps have no critical points besides the prescribed ones;
  3. tail groups: 7:3 identity, resolvent factor for AGammaL(1,8), PSL_2(7) substitution, discriminant;
     Frobenius cycle types over F_{7^k}, k <= 3, compared with the cycle types of the groups;
  4. group theory in S_8 (GAP): normalisers, embeddings containing 7:3, Out, generation;
  5. n' from the extension criterion of the proof, and Wewers' counts (6/n') prod h_j/A_j.
"""
from sage.all import GF, PolynomialRing, factor, libgap, Subsets, prod
from collections import Counter

F = GF(7)

print("== 1. Deformation data: eta = z dx/(x(x-1)), z^6 = f;  C(eta) = (c_6)^(1/7) eta, P = D^7/(x(x-1)f)")
R = PolynomialRing(F, 'x,lam'); x, lam = R.gens()
for name, P, eps in [("A f=x^3(x-1)", x**3*(x-1)**5, 3), ("B f=x(x-1)^3", x**5*(x-1)**3, 3),
                     ("C f=x(x-1)", x**5*(x-1)**5, 5)]:
    c6 = P.coefficient({x: 6})
    print("  ", name, " P =", factor(P), " deg", P.degree(x), " c6 =", c6)
    assert c6 == eps
P = x**5*(x-1)**5*(x-lam)**5
c6, c13 = P.coefficient({x: 6}), P.coefficient({x: 13})
print("   D f=x(x-1)(x-lam)^2: c6 =", factor(c6), "; c13 =", c13)
print("     c6 + lam^7 c13 =", factor(c6 + lam**7*c13), "; c13(4) =", c13.subs(lam=4))
print("     exactness needs c6 = c13 = 0: lam = -1 and c13(-1) =", c13.subs(lam=-1))
assert c6 + lam**7*c13 == 3*lam**4*(lam-1)**4*(lam-4) and c13.subs(lam=4) == 4 and c13.subs(lam=-1) != 0

print("== 2. Tail normal forms over GF(7)bar")
A = PolynomialRing(F, 'a,b,c,d'); a, b, c, d = A.gens()
Y = PolynomialRing(A, 'y'); y = Y.gen()
def residual(N, Dn, known):
    """(N'D - ND')/known: the critical points of N/D besides the prescribed ones."""
    num = N.derivative()*Dn - N*Dn.derivative()
    q, r = num.quo_rem(known); assert r == 0
    return q
qII = residual(y**5*(y-1)**2*(y-a), y-b, y**4*(y-1))
GII = A.ideal([qII[2], qII[1]]).groebner_basis()
print("   II  y^5(y-1)^2(y-a)/(y-b): residual", qII, "-> ideal", GII)
assert set(GII) == {a-3, b+2}
qIII = residual(y*(y-1)**3*(y-a)**3, Y(1), (y-1)**2*(y-a)**2)
print("   III y(y-1)^3(y-a)^3: residual", qIII, "-> a = -1")
assert list(A.ideal([qIII[1]]).groebner_basis()) == [a+1]
qIV = residual((y**2+a*y+b)**3*(y**2+c*y+d), y, (y**2+a*y+b)**2)
print("   IV  (y^2+ay+b)^3(y^2+cy+d)/y: residual coefficients", qIV.list(),
      "-> with b*d != 0: a = c = 0, d = 4b")
assert qIV.list() == [-b*d, 2*a*d, 3*a*c + b - 2*d, -3*a - c]
assert ((y**2+b)**3*(y**2+4*b)).list() == (y**8 + b**2*y**4 - b**3*y**2 + 4*b**4).list()
# The normal forms: each residual is a nonzero constant, i.e. no further critical points.
Yf = PolynomialRing(F, 'y'); yf = Yf.gen()
forms = {"I": (yf**5*(yf+1)**2, Yf(1), yf**4*(yf+1)),
         "II": (yf**5*(yf-1)**2*(yf-3), yf-5, yf**4*(yf-1)),
         "III": (yf*(yf**2-1)**3, Yf(1), (yf**2-1)**2),
         "IV": (yf**8+yf**4-yf**2+4, yf, (yf**2+1)**2),
         "V": (yf**8+1, yf, Yf(1))}           # z^7 + 1/z = (z^8+1)/z
for t, (N, Dn, known) in forms.items():
    q = residual(N, Dn, known)
    print(f"   {t:3s} normal form: residual {q}")
    assert q.degree() == 0 and q != 0

print("== 3. Tail groups")
V = PolynomialRing(F, 'v'); v = V.gen()
assert (v**3)*(v**6-1)**3 == (v**7-v)**3
print("   III: y(y^2-1)^3 at y = v^3 equals (v^7-v)^3")
U2 = PolynomialRing(F, 'U,u,w,s'); U, u, w, s = U2.gens()
R7 = U**7 + U**5 - U**4 + 4*U**3 + 5*u**2
red = R7.subs(U=4*w**3+3, u=4*s**3).reduce([w**7 - w - s**2])
print("   IV: R7(4w^3+3, 4s^3) mod (w^7-w-s^2) =", red)
assert red == 0
ok = 0
for us in (list(GF(49, 'g'))[1::10], list(GF(343, 'g'))[1::20]):
    for u0 in us:                                        # deterministic sample of u
        f = PolynomialRing(u0.parent(), 'X')([4, -u0, -1, 0, 1, 0, 0, 0, 1])   # X^8 + X^4 - X^2 - u X + 4
        if not f.is_squarefree():
            continue
        L = f.splitting_field('h'); roots = [r for r, _ in f.change_ring(L).roots()]
        assert len(roots) == 8
        UL = PolynomialRing(L, 'U'); UU = UL.gen()
        vals = [sum(roots[i] for i in S)**2 for S in Subsets(range(8), 4) if 0 in S]
        R35 = prod(UU - t for t in vals)
        r7 = UL([5*u0**2, 0, 0, 4, -1, 1, 0, 1])
        assert R35 % r7 == 0
        ok += 1
assert ok >= 10
print("   IV: R7(U, u) divides the 35-value resolvent prod (sum of 4 roots)^2 at", ok, "values u in F_49, F_343")
Fu = PolynomialRing(F, 'u'); Z = PolynomialRing(Fu, 'Z').gen()
disc = (Z**8 - Fu.gen()*Z + 1).discriminant()
print("   V: disc_Z(Z^8 - uZ + 1) =", disc)
assert disc == 1
Q = PolynomialRing(F, 'z1,w'); z1, ww = Q.gens()
Zs = z1*ww/(ww-1)
num = ((Zs - z1)**6*Zs - 1/z1).numerator()
print("   V: with Z = z1 w/(w-1), (Z-z1)^6 Z - 1/z1 has numerator", factor(num))
assert any(num == e*(ww**7 - z1**8*ww - 1) for e in F if e != 0)


def g(cmd):
    out = None
    for st in [t.strip() for t in cmd.split(";;") if t.strip()]:
        out = libgap.eval(st)
    return out
def gb(cmd):
    return g(cmd).sage()


def cycle_types(gap_group, n):
    return {tuple(sorted(ct, reverse=True)) for ct in
            g(f"List(ConjugacyClasses({gap_group}), cl -> CycleLengths(Representative(cl), [1..{n}]))").sage()}


tails = {  # name: (polynomial in Y over F_q(U), degree, GAP group, its order)
    "I   (S7)":           (lambda Y, U: Y**5*(Y+1)**2 - U, 7, "SymmetricGroup(7)", 5040),
    "II  (S8)":           (lambda Y, U: Y**5*(Y-1)**2*(Y-3) - U*(Y-5), 8, "SymmetricGroup(8)", 40320),
    "III (7:3)":          (lambda Y, U: Y*(Y**2-1)**3 - U, 7, "TransitiveGroup(7,3)", 21),
    "IV  (AGammaL(1,8))": (lambda Y, U: Y**8 + Y**4 - Y**2 + 4 - U*Y, 8, "TransitiveGroup(8,36)", 168),
    "V   (PSL2(7))":      (lambda Y, U: Y**8 + 1 - U*Y, 8, "TransitiveGroup(8,37)", 168),
}
assert gb("IsomorphismTypeInfoFiniteSimpleGroup(TransitiveGroup(8,37)).series = \"L\"")
assert gb("Size(TransitiveGroup(8,36)) = 168 and not IsSimple(TransitiveGroup(8,36))")
for name, (fn, n, grp, order) in tails.items():
    assert gb(f"Size({grp})") == order
    pats = Counter()
    for k in (1, 2, 3):
        K = GF(7**k, 'g'); Yk = PolynomialRing(K, 'Y').gen()
        for u0 in K:
            fa = fn(Yk, u0).factor()
            if any(e > 1 for _, e in fa):
                continue
            pats[tuple(sorted((h.degree() for h, _ in fa), reverse=True))] += 1
    ct = cycle_types(grp, n)
    missing = sorted(ct - set(pats))
    print("   Frobenius cycle types", name, sorted(pats))
    print("     all occur in the group:", set(pats) <= ct, "; cycle types of the group not seen:", missing)
    assert set(pats) <= ct
    if order <= 168:
        assert not missing

print("== 4. Group theory in S_8 (GAP)")
g("al := (1,2,3,4,5,6,7);; c := (1,3,2,6,4,5);; S8 := SymmetricGroup(8);; P := Group(al);; H0 := Group(c);;")
g("I3 := Group(al, c^2);; D7 := Group(al, c^3);;")
facts = {"al^c = al^3": "al^c = al^3",
         "|N(P)| = 42": "Size(Normalizer(S8,P)) = 42",
         "N(P) = P : <c>": "Normalizer(S8,P) = Group(al, c)",
         "C(P) = P": "Centralizer(S8,P) = P",
         "N(P) cap C(H0) = H0": "Intersection(Normalizer(S8,P), Centralizer(S8,H0)) = H0",
         "[N(D7):D7] = 3": "Size(Normalizer(S8,D7))/Size(D7) = 3",
         "signs of c, c^2, c^3 = -1, 1, -1": "List([c,c^2,c^3], SignPerm) = [-1,1,-1]",
         "I3 = 7:3": "Size(I3) = 21 and IsTransitive(I3, [1..7])",
         "|Out(7:3)| = 2": "Size(AutomorphismGroup(I3))/Size(I3) = 2",
         "c^3 normalises I3, not in it": "I3^(c^3) = I3 and not c^3 in I3",
         "C_S8(S7) = 1": "Size(Centralizer(S8, SymmetricGroup(7))) = 1"}
for k_, st in facts.items():
    r = gb(st); print("  ", k_, ":", r); assert r is True
emb = {}
for i, nm in [(36, "AGammaL(1,8)"), (37, "PSL(2,7)")]:
    g(f"T := TransitiveGroup(8,{i});; cl := ConjugacyClassSubgroups(S8, T);; cont := Filtered(cl, U -> IsSubgroup(U, I3));;")
    info = dict(copies=g("Size(cl)").sage(), containing_I3=g("Size(cont)").sage(),
                normaliser_orders=g("List(cont, U -> Size(Normalizer(S8,U)))").sage(),
                normalised_by_c_c2_c3=g("List(cont, U -> [U^c = U, U^(c^2) = U, U^(c^3) = U])").sage(),
                N_U_I3_is_I3=g("List(cont, U -> Normalizer(U,I3) = I3)").sage(),
                in_A8=g("List(cont, U -> IsSubgroup(AlternatingGroup(8), U))").sage(),
                Out=g("List(cont, U -> Size(AutomorphismGroup(U))/Size(U))").sage(),
                with_S7=g("List(cont, U -> Size(ClosureGroup(U, SymmetricGroup(7))))").sage())
    print(f"   {nm}:", info)
    assert all(info["N_U_I3_is_I3"]) and info["with_S7"] == [40320]*info["containing_I3"]
    if i == 36:
        assert info["containing_I3"] == 2 and info["normaliser_orders"] == [168, 168] and info["in_A8"] == [True, True]
        assert info["normalised_by_c_c2_c3"] == [[False, True, False]]*2 and info["Out"] == [1, 1]
        assert gb("cont[1]^(c^3) = cont[2]")
        print("     c^3 exchanges the two copies: true")
        g("AGL8 := cont[1];;")
    else:
        assert info["containing_I3"] == 1 and info["normaliser_orders"] == [336]
        assert info["normalised_by_c_c2_c3"] == [[True, True, True]] and info["Out"] == [2]
qt = g("Filtered([1..NrTransitiveGroups(8)], i -> Size(TransitiveGroup(8,i)) mod 7 = 0 and "
       "ForAny(NormalSubgroups(TransitiveGroup(8,i)), N -> Index(TransitiveGroup(8,i),N) = 21))").sage()
print("   transitive groups of degree 8 with 7 | order and a normal subgroup of index 21:", qt)
assert qt == [36]

print("== 5. n' and Wewers' counts |L~| = (p-1)/n' * prod h_j/A_j")
# Extension criterion of the proof: the automorphism (g,y) -> (g c^i, y) of the induced original
# component extends to a tail iff c^i normalises G_j and conjugation by c^-i on G_j is induced by an
# automorphism of the tail fixing eta_j.  Group-theoretic for types II and IV (computed here);
# types I, III, V allow every i (I: c is in the inertia I_0:<c>; III: y -> -y induces conjugation
# by c^3; V: z -> zeta_8 z induces the outer automorphism, and PSL_2(7) is normalised by c).
allowed = {
    "I": set(range(6)), "III": set(range(6)), "V": set(range(6)),
    "II": {i for i in range(6) if gb(f"c^{i} in Group(al, c^3)")},          # inertia of type II, A_j = 1
    "IV": {i for i in range(6) if gb(f"AGL8^(c^{i}) = AGL8")},               # normaliser of AGammaL(1,8)
}
print("   allowed exponents i mod 6:", {t: sorted(S) for t, S in allowed.items()})
assert allowed["II"] == {0, 3} and allowed["IV"] == {0, 2, 4}
hA = {"I": (1, 1), "II": (1, 1), "III": (1, 1), "IV": (2, 2), "V": (4, 4)}
cases = {"A": ["II", "I", "III"], "B": ["I", "II", "III"], "C": ["I", "I", "IV"], "D": ["I", "I", "III", "V"]}
counts = {}
for case, ts in cases.items():
    nprime = len(set.intersection(*(allowed[t] for t in ts)))
    counts[case] = 6 // nprime * prod(hA[t][0] // hA[t][1] for t in ts)
    print(f"   {case}: tails {ts}, n' = {nprime}, |L~| = N' = {counts[case]}")
assert counts == {"A": 3, "B": 3, "C": 2, "D": 1}
print("   total 3+3+2+1 = 9 = 15 - 6 (characteristic 0 minus characteristic 7 counts, data/charp_count.log)")
print("ALL CHECKS PASSED")
