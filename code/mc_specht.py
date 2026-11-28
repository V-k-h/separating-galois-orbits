"""Middle convolutions of Specht-module local systems on the genus-zero rows of tab:fourteen
(sage -python mc_specht.py PARTITION P [LAM_ORDER [ROWS]] >> ../data/mc_specht.jsonl).

For a dessin D with monodromy rho: pi_1(U) -> S_d and the integral Specht module V = S^mu
(Young's natural representation), F_V(D) is a local system defined over Q, so the image of
MC_lam(F_V(D)) (x) F_p, up to conjugacy and with lam running over the primitive lam of a
given order, is a Galois invariant (transport of structure, as in Proposition prop:signchar).
For every dessin of the rows, every lam of the given order (lam = -1 for order 2) and p, we
record: the dimension, absolute irreducibility, composition factors and dimension of the
endomorphism ring (MeatAxe), the type of an invariant bilinear form, the quadratic self-twists,
and the e in (N/2, N] for which one of 60 seeded pseudo-random elements has order divisible by
a primitive prime divisor of p^e - 1 (skipped with the environment variable MC_SPECHT_NOORDERS=1,
used for S^(6,2,1) at p >= 5: matrix orders in dimension 160 need factorisations of p^e - 1 for
e up to 160).  Rows 2-8 have d = 9, row 1 has d = 8.
One JSON line per (dessin, lam)."""
import sys, os, json
CODE = os.path.expanduser("~/research/dessins-galois-orbits/code")
sys.path.insert(0, CODE)
from belyidb import load
from census import convert
from perm import mul, inv, s_inf
from middle_convolution import middle_convolution_field
from sage.all import SymmetricGroupRepresentation, Permutation, GF, libgap, matrix, ZZ, QQ, factor, Integer

ROWS = {1: '8T50-[10,10,3]-521-521-3311-g0', 2: '9T33-[10,10,4]-522-522-42111-g0', 3: '9T34-[10,12,6]-5211-432-3222-g0',
        4: '9T34-[14,12,2]-72-432-222111-g0', 5: '9T34-[14,3,6]-72-33111-3222-g0',
        6: '9T34-[15,20,2]-531-54-222111-g0', 7: '9T34-[20,4,6]-54-42111-3222-g0',
        8: '9T34-[7,14,4]-711-72-411111-g0'}

part = [int(c) for c in sys.argv[1].split(",")]
p = int(sys.argv[2])
lam_order = int(sys.argv[3]) if len(sys.argv) > 3 else 2
rows = [int(r) for r in sys.argv[4].split(",")] if len(sys.argv) > 4 else [r for r in sorted(ROWS) if r > 1]
REP = SymmetricGroupRepresentation(part, 'specht')


def A_of(x):
    """Left-action (column) homomorphism: A(mul(a,b)) = A(a) A(b)."""
    M = REP.representation_matrix(Permutation([i + 1 for i in inv(x)]))
    assert M.denominator() == 1
    return M.change_ring(ZZ)


def ppd_set(orders, N):
    """Set of e in (N/2, N] such that some order is divisible by a primitive prime divisor of p^e-1."""
    out = []
    for e in range(N // 2 + 1, N + 1):
        ppds = [q for q, _ in factor(Integer(p) ** e - 1)
                if all((Integer(p) ** f - 1) % q != 0 for f in range(1, e))]
        if any(any(o % q == 0 for q in ppds) for o in orders):
            out.append(e)
    return out


GAPf = libgap.eval("""function(gens, F, nrand)
  local M, cf, endo, G, ords, i, g, frm, absirr;
  M := GModuleByMats(gens, F);
  absirr := MTX.IsAbsolutelyIrreducible(M);
  cf := List(MTX.CollectedFactors(M), x -> [MTX.Dimension(x[1]), x[2]]);
  endo := Length(MTX.BasisModuleEndomorphisms(M));
  if absirr then frm := MTX.InvariantBilinearForm(M); else frm := fail; fi;
  if frm = fail then frm := "none";
  elif frm = TransposedMat(frm) then frm := "sym";
  elif frm = -TransposedMat(frm) then frm := "alt";
  else frm := "other"; fi;
  G := Group(gens);
  Reset(GlobalMersenneTwister, 1); Reset(GlobalRandomSource, 1);
  ords := [];
  for i in [1..nrand] do g := PseudoRandom(G); Add(ords, Order(g)); od;
  return [absirr, cf, endo, frm, ords];
end""")

ISO = libgap.eval("function(g, h, F) return MTX.IsomorphismModules(GModuleByMats(g, F), GModuleByMats(h, F)) <> fail; end")

db = {r['name']: r for r in load()}
if lam_order == 2:
    F = GF(p); lams = [F(-1)]
else:
    k = 1
    while (p ** k - 1) % lam_order:
        k += 1
    F = GF(p ** k, 'a')
    z = F.multiplicative_generator() ** ((p ** k - 1) // lam_order)
    from math import gcd
    lams = [z ** j for j in range(1, lam_order) if gcd(j, lam_order) == 1]
FG = libgap(F)
NRAND = 0 if os.environ.get("MC_SPECHT_NOORDERS") == "1" else 60
for r in rows:
    name = ROWS[r]
    for oi, orb in enumerate(db[name]['orbits']):
        for di, t in enumerate(orb):
            s0, s1 = convert(t)
            A0, A1 = A_of(s0), A_of(s1)
            for lam in lams:
                B = middle_convolution_field([A0, A1], lam, F)
                N = B[0].nrows()
                gens = [libgap(b) for b in B]
                absirr, cf, endo, frm, ords = GAPf(gens, FG, NRAND).sage()
                tw = []
                # quadratic self-twists (chi(g0), chi(g1)) in {+-1}^2 \ {(1,1)}
                for a, b in ((1, -1), (-1, 1), (-1, -1)):
                    if bool(ISO(gens, [libgap(B[0] * F(a)), libgap(B[1] * F(b))], FG)):
                        tw.append((a, b))
                rec = dict(row=r, orbit=oi, dessin=di, part=part, p=p, lam=str(lam), N=int(N),
                           absirr=bool(absirr), cf=[[int(a), int(b)] for a, b in cf], endo=int(endo), form=str(frm), twists=tw,
                           ppd=ppd_set(ords, N) if ords else None, maxord=int(max(ords)) if ords else None)
                print(json.dumps(rec), flush=True)
