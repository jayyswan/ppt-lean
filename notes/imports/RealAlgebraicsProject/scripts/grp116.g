# Session 116: PSL(2,8) frame. G = PSL(2,8) on 9 points, A = PGammaL(2,8).
A := PGammaL(2,8);; G := DerivedSubgroup(A);;
Print("|A| = ", Size(A), "  |G| = ", Size(G), "  degree ", NrMovedPoints(A), "\n");
# (a) minimality / dichotomy
mx := List(ConjugacyClassesMaximalSubgroups(G), Representative);;
Print("maximal subgroups of G: ", List(mx, Size), " solvable: ", List(mx, IsSolvableGroup), " indices ", List(mx, H->Index(G,H)), "\n");
mxA := List(ConjugacyClassesMaximalSubgroups(A), Representative);;
Print("maximal subgroups of A: ", List(mxA, Size), " contain G: ", List(mxA, H->IsSubgroup(H,G)), " solvable: ", List(mxA, IsSolvableGroup), "\n");
# every subgroup of A not containing G is solvable:
subsA := List(ConjugacyClassesSubgroups(A), Representative);;
bad := Filtered(subsA, H -> not IsSubgroup(H,G) and not IsSolvableGroup(H));;
Print("nonsolvable subgroups of A not containing G: ", Length(bad), "\n");
# (b) classes of G
ccG := ConjugacyClasses(G);;
Print("classes of G: orders ", List(ccG, c->Order(Representative(c))), " sizes ", List(ccG, Size), "\n");
# (c) outer elements: centralizer orders in G
ccA := ConjugacyClasses(A);;
for c in ccA do
  x := Representative(c);
  if not x in G then
    Print("outer class: order ", Order(x), " size ", Size(c), " |C_G(x)| = ", Size(Centralizer(G,x)), " -> 504/|C_G| = ", 504/Size(Centralizer(G,x)), "\n");
  fi;
od;
# all outer automorphisms beta = conjugation by x in A\G: fixed subgroup of beta on G = C_G(x)
# (d) generating (2,3,7) and (2,3,9) triples, up to Aut(G)=A conjugacy
triples := function(m1,m2,m3)
  local res, x, y, cl1, cl2;
  res := [];
  cl1 := Filtered(ccG, c->Order(Representative(c))=m1);
  for x in List(cl1, Representative) do
    for y in Elements(G) do
      if Order(y)=m2 and Order(x*y)=m3 and Size(Group(x,y))=504 then Add(res,[x,y]); fi;
    od;
  od;
  return res;
end;;
t237 := triples(2,3,7);; t239 := triples(2,3,9);; t277 := triples(2,7,7);;
Print("# generating (x,y) with x of order 2 (fixed rep), |y|=3, |xy|=7: ", Length(t237), "\n");
Print("# (2,3,9): ", Length(t239), "  (2,7,7): ", Length(t277), "\n");
# (e) quotient genera of the Macbeath curve: Mac/H for every subgroup class H
x := t237[1][1];; y := t237[1][2];; z := (x*y)^-1;;
Print("Macbeath triple orders: ", [Order(x),Order(y),Order(z)], " product ", x*y*z=(), "\n");
subsG := List(ConjugacyClassesSubgroups(G), Representative);;
for H in subsG do
  n := Index(G,H);
  if n = 1 then continue; fi;
  act := ActionHomomorphism(G, RightCosets(G,H), OnRight);;
  s := Sum([x,y,z], g -> n - Length(Orbits(Group(Image(act,g)), [1..n])));
  gH := (-2*n + s)/2 + 1;
  Print("H order ", Size(H), " ", StructureDescription(H), " index ", n, ": genus(Mac/H) = ", gH, "\n");
od;
# (f) Hurwitz: signatures (0;m1..mk), m_i in {2,3,7,9}, k<=5, with genus g<=30, and existence of generating tuples
ords := [2,3,7,9];;
Print("signatures with genus <= 30:\n");
for k in [3..5] do
  for sig in UnorderedTuples(ords, k) do
    g2 := 504*(-2 + Sum(sig, m->1-1/m));
    if g2 > 0 and IsInt(g2/2) and g2/2+1 <= 30 then Print("  ", sig, " genus ", g2/2+1, "\n"); fi;
  od;
od;
QUIT;
