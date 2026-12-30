# cyc114.g (session 114): cycle types of PGL(2,11) elements on the 12 points of P^1(F_11)
# and on the cosets of D24 and of S4 (both index 55); used to test Frobenius compatibility.
G := PGL(2,11);;
cls := ConjugacyClasses(G);;
mx := List(ConjugacyClassesMaximalSubgroups(G), Representative);;
H24 := First(mx, H -> Size(H) = 24 and not IsSolvableGroup(H) = false and IdGroup(H) <> IdGroup(SymmetricGroup(4)));;
HS4 := First(mx, H -> Size(H) = 24 and IdGroup(H) = IdGroup(SymmetricGroup(4)));;
Print("D24 id ", IdGroup(H24), "  S4 id ", IdGroup(HS4), "\n");
a24 := Action(G, RightCosets(G, H24), OnRight);;
aS4 := Action(G, RightCosets(G, HS4), OnRight);;
hom24 := ActionHomomorphism(G, RightCosets(G, H24), OnRight);;
homS4 := ActionHomomorphism(G, RightCosets(G, HS4), OnRight);;
ct := function(perm, n) local c; c := ShallowCopy(CycleLengths(perm, [1..n])); Sort(c); return Reversed(c); end;;
for C in cls do
  g := Representative(C);
  Print(Order(g), " | 12: ", ct(g, 12), " | D24: ", Collected(ct(Image(hom24, g), 55)),
        " | S4: ", Collected(ct(Image(homS4, g), 55)), "\n");
od;
QUIT;
