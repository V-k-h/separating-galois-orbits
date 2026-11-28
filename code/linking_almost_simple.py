"""The linking formula for almost simple primitive monodromy (Remark rem:linking)
(sage -python linking_almost_simple.py SHARD NSHARDS  /  merge NSHARDS).

For every BelyiDB dessin with monodromy 6T12, 6T14, 6T15, 6T16, 7T5, 8T37, 8T43, 9T27 or 9T32
(socle T nonabelian simple, C_{S_d}(T) = 1), every Mobius map h and every non-Mobius
Belyi-extending map phi of the library, with M = M_phi(D o h), H the kernel of M -> Gamma and
G_1 the projection of H to the first sheet (assumed nontrivial):
  c'  = number of classes of sheets j under ker(rho psi_j) = ker(rho psi_j'),
        tested as |proj_{j,j'}(H)| = |G_1|;
  c   = number of classes under isomorphism of the sheet pullbacks (conjugate point
        stabilisers in H), as in Theorem thm:linking;
and checks |H cap T^m| = |T|^{c'} (so |M| = |Gamma| |T|^{c'} |Sigma|).  Records c' < c.
Writes data/linking_almost_simple.json."""
import sys, os, json
CODE = os.path.expanduser("~/research/dessins-galois-orbits/code")
sys.path.insert(0, CODE)
from belyidb import load
from census import convert
from invariants import apply_map
from belyi_extending import MOBIUS
from sage.all import libgap

GROUPS = ("6T12", "6T14", "6T15", "6T16", "7T5", "8T37", "8T43", "9T27", "9T32")
MAPS = ["z^2", "z^3", "4z(1-z)", "B21", "B31", "B22", "W2", "W3", "W4", "W5", "nu2", "xi"]
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")

ANALYSE = libgap.eval("""function(gens, d, m)
  local M, H, blocks, proj, G1, T, c, cS, cls, clsS, j, jj, found, TT, HT, sizes, res, Gam, Tj, g, act;
  M := Group(gens);
  blocks := List([0..m-1], j -> [j*d+1..j*d+d]);
  act := ActionHomomorphism(M, blocks, OnSets);
  Gam := Image(act);
  H := Kernel(act);
  proj := List([1..m], j -> Action(H, blocks[j]));
  G1 := proj[1];
  if Size(G1) = 1 then return [Size(M), Size(Gam), 1, 0, 0, 0, 0, 0]; fi;
  T := Socle(G1);
  # classes under equal kernels: |proj_{j,j'}(H)| = |G1|
  cls := []; clsS := [];
  for j in [1..m] do
    found := false;
    for c in cls do
      if Size(Action(H, Union(blocks[c[1]], blocks[j]), OnPoints)) = Size(G1) then Add(c, j); found := true; break; fi;
    od;
    if not found then Add(cls, [j]); fi;
    found := false;
    for c in clsS do
      if IsConjugate(H, Stabilizer(H, blocks[c[1]][1]), Stabilizer(H, blocks[j][1])) then Add(c, j); found := true; break; fi;
    od;
    if not found then Add(clsS, [j]); fi;
  od;
  # H cap T^m: T_j = socle of proj_j, embedded on block j
  TT := Group(Concatenation(List([1..m], j -> List(GeneratorsOfGroup(Socle(proj[j])),
          g -> PermList(Concatenation([1..(j-1)*d], List([1..d], x -> ((j-1)*d) + x^g), [j*d+1..m*d]))))));
  HT := Intersection(H, TT);
  return [Size(M), Size(Gam), Size(T), Length(cls), Length(clsS), Size(HT), Size(H), Size(G1)];
end""")

def shard(k, n):
    out = []
    recs = [r for r in load() if r["name"].split("-")[0] in GROUPS and r["orbits"]]
    recs.sort(key=lambda r: r["name"])
    for r in recs[k::n]:
        G = r["name"].split("-")[0]
        for oi, orb in enumerate(r["orbits"]):
            for di, t in enumerate(orb):
                D = convert(t)
                d = len(D[0])
                for h in MOBIUS:
                    Dh = apply_map(h, D)
                    for phi in MAPS:
                        S = apply_map(phi, Dh)
                        m = len(S[0]) // d
                        gens = [libgap.PermList([v + 1 for v in s]) for s in S]
                        sM, sG, sT, cA, cS, sHT, sH, sG1 = [int(x) for x in ANALYSE(gens, d, m)]
                        if sG1 == 1:
                            out.append(dict(name=r["name"], o=oi, i=di, h=h, phi=phi, trivialG1=True))
                            continue
                        ok = (sHT == sT ** cA) and (sM == sG * sH)
                        out.append(dict(name=r["name"], o=oi, i=di, h=h, phi=phi, m=m, cA=cA, cS=cS,
                                        ok=ok, sT=sT, sigma=sH // sHT))
    json.dump(out, open(os.path.join(DATA, f"linking_almost_simple_{k}.json"), "w"))
    print("shard", k, len(out), flush=True)


def merge(n):
    from collections import Counter
    rows = []
    for k in range(n):
        rows += json.load(open(os.path.join(DATA, f"linking_almost_simple_{k}.json")))
    st = Counter()
    for r in rows:
        g = r["name"].split("-")[0]
        if r.get("trivialG1"):
            st[f"{g} G_1 = 1"] += 1
            continue
        st[f"{g} records"] += 1
        st[f"{g} formula fails"] += not r["ok"]
        st[f"{g} c' < c"] += r["cA"] < r["cS"]
        st[f"{g} c' > c"] += r["cA"] > r["cS"]
    st = dict(sorted(st.items()))
    for key, val in st.items():
        print(f"{key}: {val}")
    json.dump(dict(summary=st, records=rows), open(os.path.join(DATA, "linking_almost_simple.json"), "w"))


if __name__ == "__main__":
    if sys.argv[1] == "merge":
        merge(int(sys.argv[2]))
    else:
        shard(int(sys.argv[1]), int(sys.argv[2]))
