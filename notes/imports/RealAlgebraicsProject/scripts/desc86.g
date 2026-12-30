# desc86.g: for H a nontrivial perfect subgroup of SL(2,p) and c an involution of GL(2,p) with det c = -1
# normalising H, Gam = <H, c>.  Print the least index of a proper subgroup of Gam containing c
# (a real subfield of P(E[p]) of that degree, by the Galois correspondence).  Expect <= 8 when H = 2.A5 or p <= 7,
# and >= p + 1 (>= 12) when H = SL(2,p), p >= 11.
MinIdxThrough := function(G, c)
  local best, M, x, cls;
  best := infinity;
  for M in MaximalSubgroupClassReps(G) do
    if Index(G, M) < best then
      for x in M do
        if x^2 = One(G) and IsConjugate(G, c, x) then best := Index(G, M); break; fi;
      od;
    fi;
  od;
  return best;
end;
for p in [5, 7, 11, 13, 19, 29, 31] do
  GL2 := GL(2, p);
  for H in RepresentativesPerfectSubgroups(SL(2, p)) do
    if Size(H) = 1 then continue; fi;
    N := Normalizer(GL2, H);
    invs := Filtered(List(ConjugacyClasses(N), Representative),
                     x -> Order(x) = 2 and DeterminantMat(x) = -One(GF(p)));
    res := List(invs, c -> MinIdxThrough(Group(Concatenation(GeneratorsOfGroup(H), [c])), c));
    Print("p = ", p, "  |H| = ", Size(H), "  det(-1) involutions normalising H (classes): ", Length(invs),
          "  least index through c: ", res, "\n");
  od;
od;
QUIT;
