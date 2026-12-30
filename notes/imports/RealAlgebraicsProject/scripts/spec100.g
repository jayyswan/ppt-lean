# spec100.g (session 100): genus of the special-group curves X_M over the c-line of a fact-7 polynomial map
# f_a = T_9 + a T_q with simple critical values (8 transpositions, a 9-cycle at infinity), for every maximal
# subgroup class M of S_9 with an exotic composition factor (PGammaL(2,8)) and, for comparison, all other
# primitive maximal classes. X_M is a component of the coset action of the monodromy on S_9/M.
# The branch cycles are any generating tuple of 8 transpositions with product a 9-cycle; realised by the
# standard tuple (1,2),(2,3),...,(8,9) whose product is a 9-cycle (a Hurwitz-equivalent choice).
# Run: gap -q spec100.g
G := SymmetricGroup(9);
ts := List([1..8], i -> (i, i+1));
prod := Product(ts);
Print("product cycle type: ", CycleLengths(prod, [1..9]), "\n");
Print("group generated: ", Size(Group(ts)) = Size(G), "\n");
genus := function(M)
  local act, n, orbs, s, ind, g;
  act := ActionHomomorphism(G, RightCosets(G, M), OnRight);
  n := Index(G, M);
  orbs := Orbits(Image(act, Group(ts)), [1..n]);
  s := 0;
  for g in Concatenation(ts, [prod]) do
    ind := n - Length(Cycles(Image(act, g), [1..n]));
    s := s + ind;
  od;
  return [n, Length(orbs), (s - 2*n)/2 + 1, List(ts, t -> n - Length(Cycles(Image(act, t), [1..n])))[1],
          CycleLengths(Image(act, prod), [1..n])];
end;
for c in ConjugacyClassesMaximalSubgroups(G) do
  M := Representative(c);
  if IsTransitive(M, [1..9]) then
    r := genus(M);
    Print(StructureDescription(M), " order ", Size(M), " primitive ", IsPrimitive(M, [1..9]),
          ": index ", r[1], ", components ", r[2], ", genus ", r[3], ", index of a transposition ", r[4],
          ", 9-cycle on cosets: ", Collected(r[5]), "\n");
  fi;
od;
# PGammaL(2,8) is maximal in A_9, not in S_9: treat it (and the A_9-maximal transitive classes) explicitly.
H := First(AllPrimitiveGroups(NrMovedPoints, 9), g -> Size(g) = 1512);
Print("PGammaL(2,8) = ", StructureDescription(H), " order ", Size(H), ", in A_9: ", IsSubgroup(AlternatingGroup(9), H), "\n");
Print("cycle types in it: ", Collected(List(Elements(H), h -> SortedList(CycleLengths(h, [1..9])))), "\n");
for c in ConjugacyClassesMaximalSubgroups(AlternatingGroup(9)) do
  M := Representative(c);
  if IsTransitive(M, [1..9]) then
    r := genus(M);
    Print("A_9-maximal ", StructureDescription(M), " order ", Size(M), ": index in S_9 ", r[1], ", components ", r[2],
          ", genus ", r[3], ", index of a transposition ", r[4], ", 9-cycle on cosets: ", Collected(r[5]), "\n");
  fi;
od;
QUIT;
