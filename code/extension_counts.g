# Test of the extension theorem (Section 10): for a surjection E -> G with kernel K and a
# generating pair (s0, s1) of G, the multiset of E-class triples over all |K|^2 lifts depends
# only on the refined passport (G-classes of s0, s1, sinf) and the Schur lifting invariant
# z = t0 t1 tinf in M / K_loc, where t_x are lifts of s_x in a Schur cover transported by
# conjugation from fixed class representatives.
# Run: gap -q extension_counts.g   (output: data/extension_counts.log)

SchurKey := function(G, epit, sig, cg)
  local M, ts, gens, x, C, rep, trep, g, gt, z, h, Kloc;
  M := Kernel(epit);
  ts := []; gens := [];
  for x in [1..3] do
    C := cg[PositionProperty(cg, c -> sig[x] in c)];
    rep := Representative(C);
    trep := PreImagesRepresentative(epit, rep);
    g := RepresentativeAction(G, rep, sig[x]);
    gt := PreImagesRepresentative(epit, g);
    Add(ts, trep^gt);
    for h in GeneratorsOfGroup(Centralizer(G, rep)) do
      Add(gens, Comm(PreImagesRepresentative(epit, h), trep));
    od;
  od;
  z := ts[1]*ts[2]*ts[3];
  Assert(0, z in M);
  Kloc := Subgroup(M, Concatenation(gens, [One(M)]));
  return [List(sig, s -> PositionProperty(cg, c -> s in c)), Set(List(Elements(Kloc), k -> z*k))];
end;

LiftCounts := function(E, epi, sig, ce, dict)
  local K, s0, s1, out, k0, k1, a0, a1;
  K := Elements(Kernel(epi));
  s0 := PreImagesRepresentative(epi, sig[1]);
  s1 := PreImagesRepresentative(epi, sig[2]);
  out := [];
  for k0 in K do
    a0 := k0*s0;
    for k1 in K do
      a1 := k1*s1;
      Add(out, [LookupDictionary(dict, a0), LookupDictionary(dict, a1), LookupDictionary(dict, (a0*a1)^-1)]);
    od;
  od;
  return Collected(out);
end;

ElementDict := function(E, ce)
  local d, i, e;
  d := NewDictionary(One(E), true);
  for i in [1..Length(ce)] do
    for e in Elements(ce[i]) do AddDictionary(d, e, i); od;
  od;
  return d;
end;

# all generating pairs (s0 fixed per class) for all class triples of nontrivial classes
Pairs := function(G, cg)
  local res, i, j, s0, s1, sinf;
  res := [];
  for i in [2..Length(cg)] do
    s0 := Representative(cg[i]);
    for j in [2..Length(cg)] do
      for s1 in Elements(cg[j]) do
        sinf := (s0*s1)^-1;
        if sinf <> One(G) and Group(s0, s1) = G then Add(res, [s0, s1, sinf]); fi;
      od;
    od;
  od;
  return res;
end;

TestGroup := function(name, G, Elist)
  local epit, cg, pairs, keys, E, epi, ce, dict, byKey, sig, key, cnt, bad, nkeys, ndist, e;
  epit := EpimorphismSchurCover(G);
  cg := ConjugacyClasses(G);
  pairs := Pairs(G, cg);
  keys := List(pairs, sig -> SchurKey(G, epit, sig, cg));
  Print(name, ": |M| = ", Size(Kernel(epit)), ", generating pairs ", Length(pairs),
        ", keys ", Length(Set(keys)), "\n");
  for e in Elist do
    E := e[2]; epi := e[3];
    ce := ConjugacyClasses(E);
    dict := ElementDict(E, ce);
    byKey := rec();
    bad := 0; ndist := 0;
    for sig in [1..Length(pairs)] do
      cnt := LiftCounts(E, epi, pairs[sig], ce, dict);
      key := String(keys[sig]);
      if IsBound(byKey.(key)) then
        if byKey.(key) <> cnt then bad := bad + 1; fi;
      else
        byKey.(key) := cnt;
      fi;
    od;
    # how many distinct count functions occur at all (shows the test has teeth)
    ndist := Length(Set(RecNames(byKey), k -> byKey.(k)));
    Print("  E = ", e[1], " |E| = ", Size(E), " |K| = ", Size(Kernel(epi)),
          " K abelian ", IsAbelian(Kernel(epi)), ", distinct count functions ", ndist,
          ", VIOLATIONS ", bad, "\n");
  od;
end;

ExtensionsOf := function(G, orders, perfect)
  local res, n, i, E, R, q, iso, N, G0, N0, pi;
  res := [];
  for n in orders do
    if perfect then
      for i in [1..NumberPerfectGroups(n)] do
        E := Image(IsomorphismPermGroup(PerfectGroup(n, i)));
        R := RadicalGroup(E);
        q := NaturalHomomorphismByNormalSubgroup(E, R);
        iso := IsomorphismGroups(Image(q), G);
        if iso <> fail and Size(R) > 1 then
          Add(res, [Concatenation("Perf(", String(n), ",", String(i), ")"), E, q*iso]);
        fi;
      od;
    else
      for i in [1..NumberSmallGroups(n)] do
        G0 := SmallGroup(n, i);
        if not IsSolvable(G0) then
          for N0 in Filtered(NormalSubgroups(G0), N -> Size(N) = n / Size(G)) do
            if IsomorphismGroups(G0 / N0, G) <> fail then
              pi := IsomorphismPermGroup(G0);
              E := Image(pi);
              N := Image(pi, N0);
              q := NaturalHomomorphismByNormalSubgroup(E, N);
              Add(res, [Concatenation("Small(", String(n), ",", String(i), ")"), E,
                        q * IsomorphismGroups(Image(q), G)]);
              break;
            fi;
          od;
        fi;
      od;
    fi;
  od;
  return res;
end;

A5 := AlternatingGroup(5);
TestGroup("A5", A5, ExtensionsOf(A5, [120, 960, 1920, 3840, 7680], true));
L27 := PSL(2, 7);
TestGroup("PSL(2,7)", L27, ExtensionsOf(L27, [336, 1344], true));
S5 := SymmetricGroup(5);
W := WreathProduct(CyclicGroup(IsPermGroup, 2), S5);
TestGroup("S5", S5, Concatenation(ExtensionsOf(S5, [240, 480], false),
  [["C2 wr S5", W, Projection(W)]]));
QUIT;
