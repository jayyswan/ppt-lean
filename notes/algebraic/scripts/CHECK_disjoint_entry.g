# Check for Wall-Disjoint-Entry (1) and 5.1. Run: gap -q CHECK_disjoint_entry.g
for n in [10,11] do
  G:=AlternatingGroup(n);
  M:=PermutationGModule(G,GF(2));
  cf:=List(MTX.CompositionFactors(M),m->m.dimension);
  Print("A_",n," F2 perm module factors ",cf,"\n");
od;
# subgroups of S_n of index < binom(n,2) that are transitive-free? check maximal subgroups indices
for n in [9,10] do
  S:=SymmetricGroup(n);
  mx:=MaximalSubgroupClassReps(S);
  Print("S_",n," maximal subgroup indices ",SortedList(List(mx,H->Index(S,H)))," binom ",Binomial(n,2),"\n");
od;
#
QUIT;
