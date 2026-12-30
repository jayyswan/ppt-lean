# grp112.g (session 112, Main line G1, Phase A3/B1 preview): real subfields of the Galois closure of
# P(x), x a real root of Phi_11(X, j) with group PGL(2,11) on P^1(F_11), complex conjugation c: z -> -z.
G := PGL(2,11);;  # natural action on the 12 points of P^1(F_11)
S := DerivedSubgroup(G);;   # PSL(2,11)
Print("|G| = ", Size(G), ", |PSL| = ", Size(S), "\n");
inv := Filtered(List(ConjugacyClasses(G), Representative), g -> Order(g) = 2);;
for g in inv do Print("involution class: in PSL ", g in S, ", fixed points ", 12 - NrMovedPoints(g), ", class size ", Size(ConjugacyClass(G, g)), "\n"); od;
c := First(inv, g -> not g in S and NrMovedPoints(g) = 10);;
Print("complex conjugation c: cycle type ", CycleLengths(c, [1..NrMovedPoints(G)]), "\n");
res := [];;
for cl in ConjugacyClassesSubgroups(G) do
  H := Representative(cl);
  conj := Filtered(AsList(cl), K -> c in K);       # conjugates containing c
  if Length(conj) > 0 then
    idx := Index(G, H);
    # number of real places of Fix(H) = fixed points of c on G/H = #conjugates of H containing c
    Add(res, [idx, Size(H), Length(conj), StructureDescription(H), List(Orbits(H, [1..NrMovedPoints(G)]), Length)]);
  fi;
od;
Sort(res);
Print("subgroups H containing c (one line per conjugacy class): [index = degree of real field, |H|, real places, structure, H-orbits on 12 points]\n");
for x in res do Print(x, "\n"); od;
