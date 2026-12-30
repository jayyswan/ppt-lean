# Session 97: exact check of S82.1 remarks (b)-(d).
# Imprimitive transitive groups of degree 9, 10 have a block stabiliser of index 2, 3 or 5,
# so only primitive groups can be perfect with no proper subgroup of index <= 8.
minIdx := g -> Minimum(List(ConjugacyClassesMaximalSubgroups(g), x -> Index(g, Representative(x))));;
for d in [9, 10] do
  for i in [1 .. NrPrimitiveGroups(d)] do
    g := PrimitiveGroup(d, i);
    Print(d, " ", i, " ", Name(g), " perfect=", IsPerfectGroup(g), " minIdx=", minIdx(g), "\n");
  od;
od;
Print("S9 normal subgroup orders: ", List(NormalSubgroups(SymmetricGroup(9)), Size), "\n");
pg := First([1 .. NrPrimitiveGroups(9)], i -> Size(PrimitiveGroup(9, i)) = 1512);;
Print("PGammaL(2,8) = ", Name(PrimitiveGroup(9, pg)), " normal subgroup orders: ", List(NormalSubgroups(PrimitiveGroup(9, pg)), Size), "\n");
QUIT;
