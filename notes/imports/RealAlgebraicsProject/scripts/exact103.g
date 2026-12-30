# exact103.g (session 103): exhaustive check of the candidate class tuples left by cls103.g
# (random search is not a proof). For each multiset of cycle types (tuples of length 3 or 4 in S_9 with
# product 1), fix g1 as a class representative and run over all g2 (and g3), with the last element
# forced. Record the groups generated; for transitive tuples generating A_9 or S_9, the genera of the
# orbits on the 240 cosets of M = PGammaL(2,8).
# Run: gap -q exact103.g
S9 := SymmetricGroup(9);
M := First(AllPrimitiveGroups(NrMovedPoints, 9), g -> Size(g) = 1512);
act := ActionHomomorphism(S9, RightCosets(S9, M), OnRight);
ct := g -> SortedList(CycleLengths(g, [1..9]));
elt := function(t) local l, s, c, i; l := []; s := 1;
  for c in t do if c > 1 then Add(l, CycleFromList([s..s+c-1])); fi; s := s + c; od;
  return Product(l, ());
end;
cand := [
  [[1,1,1,2,2,2],[3,3,3],[3,6]],
  [[1,2,2,2,2],[1,2,2,2,2],[9]],
  [[1,2,2,2,2],[1,1,1,3,3],[9]],
  [[1,2,2,2,2],[3,3,3],[1,2,6]],
  [[1,2,2,2,2],[3,3,3],[1,1,7]],
  [[1,2,2,2,2],[3,3,3],[9]],
  [[1,2,2,2,2],[1,4,4],[1,4,4]],
  [[1,2,2,2,2],[1,4,4],[1,2,6]],
  [[1,1,1,3,3],[3,3,3],[3,3,3]],
  [[3,3,3],[3,3,3],[3,3,3]],
  [[1,2,2,2,2],[1,2,2,2,2],[1,2,2,2,2],[1,2,2,2,2]] ];
for t in cand do
  g1 := elt(t[1]);
  C2 := AsList(ConjugacyClass(S9, elt(t[2])));
  res := [];
  if Length(t) = 3 then
    for g2 in C2 do
      g3 := (g1*g2)^-1;
      if ct(g3) = t[3] then Add(res, [g1, g2, g3]); fi;
    od;
  else
    C3 := C2;
    for g2 in C2 do for g3 in C3 do
      g4 := (g1*g2*g3)^-1;
      if ct(g4) = t[4] and IsTransitive(Group(g1, g2, g3), [1..9]) then Add(res, [g1, g2, g3, g4]); fi;
    od; od;
  fi;
  grps := Collected(List(res, r -> [IsTransitive(Group(r), [1..9]), Size(Group(r))]));
  Print(t, ": ", Length(res), " tuples (g1 fixed); [transitive, order] counts: ", grps, "\n");
  big := Filtered(res, r -> Size(Group(r)) >= 181440);
  if Length(big) > 0 then
    gens := Collected(List(big, function(r) local orbs;
      orbs := Orbits(Image(act, Group(r)), [1..240]);
      return List(orbs, o -> (Sum(r, x -> Length(o) - Length(Cycles(Image(act, x), o))) - 2*Length(o))/2 + 1);
    end));
    Print("   A_9/S_9 tuples: coset-orbit genera ", gens, "\n");
  fi;
od;
