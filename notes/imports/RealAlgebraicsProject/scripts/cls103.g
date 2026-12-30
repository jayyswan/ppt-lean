# cls103.g (session 103): which branch-cycle data of a one-parameter family of degree-9 polynomials
# (geometric group A_9 or S_9) give a component of genus <= 1 on the PGammaL(2,8) coset cover?
# For every conjugacy class: index on 9 points and on the cosets of M = PGammaL(2,8).
# Then enumerate class multisets (k >= 3 branch points; k = 2 gives cyclic groups) with
# sum of coset indices <= 2*deg (genus <= 1), test the class structure constant and search for a
# generating tuple with product 1 and the coset-cover genus.
# Run: gap -q cls103.g
M := First(AllPrimitiveGroups(NrMovedPoints, 9), g -> Size(g) = 1512);
ind9 := g -> 9 - Length(Cycles(g, [1..9]));
Print("PGammaL(2,8) cycle types (type, count, index on 9 points):\n");
for c in ConjugacyClasses(M) do
  Print("  ", SortedList(CycleLengths(Representative(c), [1..9])), "  ", Size(c), "  ", ind9(Representative(c)), "\n");
od;
P := DerivedSubgroup(M);
Print("PSL(2,8) order ", Size(P), "\n");

run := function(G, M, maxk)
  local act, n, cls, info, c, g, h, ind, cands, rec1, search, tbl, irr, best, k, tup, comb, s, N, i, chi, found, tries, x, prodx, grp, orbs, gen;
  act := ActionHomomorphism(G, RightCosets(G, M), OnRight);
  n := Index(G, M);
  cls := Filtered(ConjugacyClasses(G), c -> Order(Representative(c)) > 1);
  info := List(cls, c -> [c, ind9(Representative(c)), n - Length(Cycles(Image(act, Representative(c)), [1..n]))]);
  Print("\nG of order ", Size(G), ", cosets ", n, "; classes (cycle type, ind9, ind on cosets):\n");
  for x in info do
    Print("  ", SortedList(CycleLengths(Representative(x[1]), [1..9])), "  ", x[2], "  ", x[3], "\n");
  od;
  # enumerate multisets with sum of coset indices <= 2n (genus <= 1 if connected)
  tbl := CharacterTable(G);
  irr := Irr(tbl);
  cands := [];
  search := function(start, chosen, s)
    local j;
    if Length(chosen) >= 3 then Add(cands, ShallowCopy(chosen)); fi;
    if Length(chosen) = maxk then return; fi;
    for j in [start..Length(info)] do
      if s + info[j][3] <= 2*n then
        Add(chosen, j); search(j, chosen, s + info[j][3]); Remove(chosen);
      fi;
    od;
  end;
  search(1, [], 0);
  Print("multisets with coset index sum <= ", 2*n, ": ", Length(cands), "\n");
  for comb in cands do
    s := Sum(comb, j -> info[j][3]);
    # parity / product-one structure constant via characters
    N := Sum(irr, chi -> Product(comb, j -> chi[Position(ConjugacyClasses(tbl), info[j][1])]) / chi[1]^(Length(comb) - 2));
    if N = 0 then continue; fi;
    # Riemann-Hurwitz on 9 points: a transitive tuple needs ind9 sum >= 16 (and even)
    if Sum(comb, j -> info[j][2]) < 16 then continue; fi;
    # random search for a tuple with product 1 generating G
    found := false; tries := 0;
    while not found and tries < 20000 do
      tries := tries + 1;
      tup := List(comb{[1..Length(comb)-1]}, j -> Random(info[j][1]));
      prodx := Product(tup)^-1;
      if prodx in info[comb[Length(comb)]][1] then
        Add(tup, prodx);
        grp := Group(tup);
        if Size(grp) = Size(G) then found := true; fi;
      fi;
    od;
    if found then
      orbs := Orbits(Image(act, Group(tup)), [1..n]);
      gen := List(orbs, o -> (Sum(tup, t -> Length(o) - Length(Cycles(Image(act, t), o))) - 2*Length(o))/2 + 1);
      Print("  FOUND ", List(comb, j -> SortedList(CycleLengths(Representative(info[j][1]), [1..9]))),
            " ind9 sum ", Sum(comb, j -> info[j][2]), " coset sum ", s, " orbits ", List(orbs, Length), " genera ", gen, "\n");
    else
      Print("  nonzero constant, no generating tuple in ", tries, " tries: ",
            List(comb, j -> SortedList(CycleLengths(Representative(info[j][1]), [1..9]))), " coset sum ", s, "\n");
    fi;
  od;
end;

run(SymmetricGroup(9), M, 4);
run(AlternatingGroup(9), M, 4);
run(AlternatingGroup(9), M^(1,2), 4);
