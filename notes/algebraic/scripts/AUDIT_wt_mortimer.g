# AUDIT_wt_mortimer.g  (Audit-Witness-Traces.md, audit of Wall-Witness-Traces.md)
# Check of a cited input (Mortimer's submodule lattice), used by Cor. T3 and Prop. 4.1 through
# Entry-Steps Section 1: for G = A_n, S_n (n >= 5) the permutation module GF(2)^n has exactly the
# submodules 0, <1>, Z (sum zero), GF(2)^n, so dim W_x is in {0, 1, n-1, n}.
# Also checks the fact used in Prop. 4.1 (<=): in the quotient by <1> the images of the basis
# vectors e_i are pairwise distinct (in GF(2)^n itself this is trivial).
# Counterexample search over n = 5..12 (MeatAxe), not a census of fields.
check := function(n, lab)
  local G, gens, M, subs, dims, I, distinct;
  if lab = "A" then G := AlternatingGroup(n); else G := SymmetricGroup(n); fi;
  gens := List(GeneratorsOfGroup(G), g -> PermutationMat(g, n, GF(2)));
  M := GModuleByMats(gens, GF(2));
  subs := MTX.BasesSubmodules(M);
  dims := SortedList(List(subs, Length));
  I := IdentityMat(n, GF(2));
  distinct := ForAll(Combinations([1..n], 2),
     p -> RankMat([List([1..n], i -> One(GF(2))), I[p[1]] - I[p[2]]]) = 2);
  Print("n = ", n, ", G = ", lab, n, ": number of submodules = ", Length(subs),
        ", dimensions = ", dims, ", equal to [0,1,n-1,n]: ", dims = [0, 1, n-1, n],
        "; e_i distinct mod <1>: ", distinct, "\n");
end;
for n in [5..12] do
  check(n, "A");
  check(n, "S");
od;
QUIT;
