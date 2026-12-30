# mod113.g: genera of X_H(11) for H in {Borel, S4, D24 (N_ns), D20 (N_s)} via the triangle (2,3,11) action of PSL(2,11)
G := PGL(2,11);; P := DerivedSubgroup(G);;
# find a,b in P with a^2=b^3=1, (a*b) of order 11 (generating triangle for X(1))
a := First(P, g -> Order(g)=2);;
b := First(P, g -> Order(g)=3 and Order(a*g)=11);;
Print("triangle ok: ", Size(Group(a,b))=Size(P), "\n");
c := First(List(Filtered(ConjugacyClasses(G), C->Order(Representative(C))=2),Representative), r -> not r in P);;
for H in MaximalSubgroupClassReps(G) do

  if not H = P then
    HP := Intersection(H,P);
    hom := ActionHomomorphism(P, RightCosets(P,HP), OnRight);
    N := Index(P,HP);
    orbs := List([a,b,a*b], g -> Length(Cycles(Image(hom,g),[1..N])));
    g := 1 - N + (3*N - Sum(orbs))/2;
    cusps := orbs[3];
    Print(StructureDescription(H), ": degree ", N, " genus ", g, " cusps ", cusps, " cycle types of order-11 elt: ", Collected(CycleLengths(Image(hom,a*b),[1..N])),
      " ; contains c-conjugate: ", ForAny(ConjugacyClass(G,c), y->y in H), "\n");
  fi;
od;
QUIT;
