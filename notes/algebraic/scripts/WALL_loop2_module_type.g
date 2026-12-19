# WALL_loop2_module_type.g  (Wall-Loop2.md, Lemma E / Cor. E2)
# Claim checked: for every prime power p^k <= 41 with k >= 2, no subgroup S of GL_k(p)
# has a nontrivial solvable normal subgroup G0 acting irreducibly on F_p^k with
# S/G0 isomorphic to A_D for some D >= 6.  (k = 1 is impossible: GL_1(p) is abelian.)
# Method: (1) |A_6| = 360 must divide |GL_k(p)|; this leaves (k,p) = (4,2), (5,2).
#         (2) GL(4,2): run over all conjugacy classes of subgroups.
#         (3) GL(5,2): dimension 5 is prime, so an irreducible solvable G0 is primitive
#             (imprimitive => monomial with 1-dim blocks over F_2 => permutation group,
#             which fixes the all-ones vector => reducible).  A primitive solvable subgroup
#             of prime dimension q over F_p lies in GammaL_1(p^q) unless q | p-1 (extraspecial
#             case); 5 does not divide 1.  So G0 <= GammaL_1(32) = 31:5, G0 contains the
#             Singer cycle, and N(G0) <= N(Singer) = 31:5, which is solvable.  We check
#             |N_{GL(5,2)}(Singer cycle)| = 155.
cands := [];
for q in [4,8,9,16,25,27,32] do
  pk := Collected(Factors(q))[1];
  p := pk[1]; k := pk[2];
  o := Size(GL(k,p));
  Print("GL(",k,",",p,") order ", o, "  divisible by 360: ", o mod 360 = 0, "\n");
  if o mod 360 = 0 then Add(cands, [k,p]); fi;
od;
Print("candidates: ", cands, "\n");

IsAltQuot := function(Q)
  local n;
  if not IsSimpleGroup(Q) or IsAbelian(Q) then return false; fi;
  for n in [6..8] do
    if Size(Q) = Factorial(n)/2 and IsomorphismGroups(Q, AlternatingGroup(n)) <> fail then
      return true;
    fi;
  od;
  return false;
end;

G := GL(4,2);
found := false;
for c in ConjugacyClassesSubgroups(G) do
  S := Representative(c);
  if Size(S) mod 360 = 0 then
    for N in NormalSubgroups(S) do
      if Size(N) > 1 and IsSolvableGroup(N) then
        M := GModuleByMats(GeneratorsOfGroup(N), GF(2));
        if MTX.IsIrreducible(M) and IsAltQuot(S/N) then
          found := true; Print("FOUND in GL(4,2): ", StructureDescription(S), "\n");
        fi;
      fi;
    od;
  fi;
od;
Print("GL(4,2): module-type configuration found: ", found, "\n");

G5 := GL(5,2);
F := GF(32);
x := PrimitiveRoot(F);
B := Basis(F);
sing := List(B, b -> Coefficients(B, x*b));
sing := TransposedMat(sing) * One(GF(2));
sing := Immutable(sing);
Print("Singer element order: ", Order(sing), "\n");
N5 := Normalizer(G5, Group(sing));
Print("|N_GL(5,2)(Singer)| = ", Size(N5), "  solvable: ", IsSolvableGroup(N5), "\n");
QUIT;
