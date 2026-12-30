# psl103.g (session 103): branch data of a PSL(2,8)/PGammaL(2,8) subfamily of fact 7 (n = 9).
# By def103.gp and the Newton-polygon list, the local monodromies available on fact 7 are of types
# 1 2^4, 3^3, 9 and (q = 2, 7 only) 1^2 7. List the class multisets of PGammaL(2,8) of these types with
# product-one tuples generating a group containing PSL(2,8), with sum of indices 16 + 2g, g <= 2
# (g = genus of the root curve C_Gamma). Exhaustive with g1 fixed (k = 3, 4).
# Run: gap -q psl103.g
H := First(AllPrimitiveGroups(NrMovedPoints, 9), g -> Size(g) = 1512);
P := DerivedSubgroup(H);
ind9 := g -> 9 - Length(Cycles(g, [1..9]));
ok := [[1,2,2,2,2],[3,3,3],[9],[1,1,7]];
cls := Filtered(ConjugacyClasses(H), c -> SortedList(CycleLengths(Representative(c), [1..9])) in ok);
Print("classes used: ", List(cls, c -> [SortedList(CycleLengths(Representative(c), [1..9])), Size(c), Representative(c) in P]), "\n");
n := Length(cls);
for k in [3, 4] do
  for comb in UnorderedTuples([1..n], k) do
    s := Sum(comb, j -> ind9(Representative(cls[j])));
    if s > 20 or s mod 2 = 1 or s < 16 then continue; fi;
    g1 := Representative(cls[comb[1]]);
    res := [];
    if k = 3 then
      for g2 in AsList(cls[comb[2]]) do
        g3 := (g1*g2)^-1;
        if g3 in cls[comb[3]] then Add(res, Size(Group(g1, g2))); fi;
      od;
    else
      for g2 in AsList(cls[comb[2]]) do for g3 in AsList(cls[comb[3]]) do
        g4 := (g1*g2*g3)^-1;
        if g4 in cls[comb[4]] then Add(res, Size(Group(g1, g2, g3))); fi;
      od; od;
    fi;
    good := Filtered(res, x -> x >= 504);
    if Length(good) > 0 then
      Print("k=", k, " ", List(comb, j -> [SortedList(CycleLengths(Representative(cls[j]), [1..9])), Representative(cls[j]) in P]),
            " ind sum ", s, " (g = ", (s - 16)/2, "): orders ", Collected(res), "\n");
    fi;
  od;
od;
