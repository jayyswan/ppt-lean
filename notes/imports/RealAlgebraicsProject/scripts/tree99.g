# all degree-9 polynomial dessins with passport (3^2 1^3, 2^4 1, 9) in S_9, with their monodromy groups
S := SymmetricGroup(9);; z := (1,2,3,4,5,6,7,8,9);;
C2 := ConjugacyClass(S, (1,2)(3,4)(5,6)(7,8));;
res := [];;
for b in AsList(C2) do
  a := (b*z^-1)^-1;  # a*b*z^-1 ... choose a*b*c=1 with c = z^-1
  a := (b*z^-1)^-1;
  if SortedList(CycleLengths(a,[1..9])) = [1,1,1,3,3] then Add(res, [a,b,z^-1]); fi;
od;
Print("tuples with fixed 9-cycle: ", Length(res), "\n");
Cz := Centralizer(S, z);;
orb := [];; seen := [];;
for t in res do
  if not t in seen then
    o := Set(List(AsList(Cz), h -> List(t, x -> x^h)));
    Append(seen, o); Add(orb, t);
  fi;
od;
Print("dessins (S_9 classes): ", Length(orb), "\n");
for t in orb do
  g := Group(t);; Print(" group order ", Size(g), " ", StructureDescription(g), "\n");
od;
