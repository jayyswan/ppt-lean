# Session 98: genera of the curves X_M = (Galois closure)/M for the square-discriminant
# trinomial family y^n + s*y + s (n = 9, 11), pulled back to the w-line (s = affine in w^2).
# s = -y^n/(y+1): branch cycles over s = 0, s0, oo of types (n), (2), (n-1,1).
# Pull back along the double cover branched at s0 and oo: generators s0, s1^-1*s0*s1, tau.
Genus := function(A, gens, M)
  local cos, act, N, tot;
  cos := RightCosets(A, M); N := Length(cos);
  tot := -2*N;
  for act in gens do
    tot := tot + N - Length(Orbits(Group(act), cos, OnRight));
  od;
  return tot/2 + 1;
end;
for n in [9, 11] do
  s0 := CycleFromList([1..n]);
  t := First(Combinations([1..n], 2), c -> CycleStructurePerm(s0*(c[1],c[2])) = CycleStructurePerm(CycleFromList([1..n-1])));
  s1 := (t[1], t[2]);
  sinf := (s0*s1)^-1;
  Print("n = ", n, ": s0*s1*sinf = ", s0*s1*sinf, ", type(sinf) = ", CycleStructurePerm(sinf), "\n");
  Print("  s-line monodromy is S_n: ", Group(s0, s1) = SymmetricGroup(n), "\n");
  g1 := s0; g2 := s1^-1*s0*s1; g3 := (g1*g2)^-1;
  A := Group(g1, g2);
  Print("  w-line monodromy = A_n: ", A = AlternatingGroup(n), "; types ",
        List([g1, g2, g3], CycleStructurePerm), "\n");
  for M in MaximalSubgroupClassReps(A) do
    Print("  index ", Index(A, M), ", transitive ", IsTransitive(M, [1..n]),
          ", ", StructureDescription(M), ": genus ", Genus(A, [g1, g2, g3], M), "\n");
  od;
od;
QUIT;
