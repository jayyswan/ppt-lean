# blk113.g: block actions G/H' for proper H' containing c; fixed points of c on G/H'; trinomial feasibility by block size m
G := PGL(2,11);; P := DerivedSubgroup(G);;
c := First(List(Filtered(ConjugacyClasses(G), C->Order(Representative(C))=2),Representative), r -> not r in P);;
for S in ConjugacyClassesSubgroups(G) do
  H := Representative(S);
  if Size(H) < Size(G) and ForAny(ConjugacyClass(G,c), y -> y in H) then
    act := Action(G, RightCosets(G,H), OnRight);
    cc := Image(ActionHomomorphism(G, RightCosets(G,H), OnRight), c);
    d := Index(G,H); f := d - NrMovedPoints(cc);
    Print(d, " ", StructureDescription(H), " c-fixed cosets ", f, "\n");
  fi;
od;
QUIT;
