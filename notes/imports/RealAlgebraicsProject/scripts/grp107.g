# grp107.g (session 107 audit of S91.1(b) side claims): which primitive groups G of degree n
# can be the Galois group over P of a degree-n field E in R with minimal signature r (1 for n odd, 2 for n even)?
# Conditions: complex conjugation c in G has cycle type 2^s 1^r, s = (n-r)/2;
#  disc sign (-1)^s and P Euclidean: G <= A_n iff s even;
#  fact 3: no subgroup H of index 2..8 contains a conjugate of c (else a real subfield of degree <= 8, trivial).
# A_n, S_n (n >= 9) are handled by theory: their only subgroup of index <= 8 is A_n in S_n.
for n in [9..18] do
  r := 2 - (n mod 2); s := (n - r)/2;
  surv := [];
  for i in [1..NrPrimitiveGroups(n)] do
    G := PrimitiveGroup(n, i);
    if IsNaturalAlternatingGroup(G) or IsNaturalSymmetricGroup(G) then
      ok := (s mod 2 = 0 and IsNaturalAlternatingGroup(G)) or (s mod 2 = 1 and IsNaturalSymmetricGroup(G));
      if ok then Add(surv, Name(G)); fi;
      continue;
    fi;
    if (s mod 2 = 0) and not IsSubset(AlternatingGroup(n), G) then continue; fi;
    cls := Filtered(ConjugacyClasses(G), C -> Order(Representative(C)) = 2
             and NrMovedPoints(Representative(C)) = 2*s);
    if cls = [] then continue; fi;
    low := Filtered(LowIndexSubgroups(G, 8), H -> Index(G, H) > 1);
    good := Filtered(cls, C -> ForAll(low, H ->
              ForAll(RightTransversal(G, H), g -> not Representative(C)^g in H)));
    if good <> [] then Add(surv, [Name(G), Size(G), Length(good)]); fi;
  od;
  Print("n=", n, " r=", r, " s=", s, " survivors: ", surv, "\n");
od;
QUIT;
