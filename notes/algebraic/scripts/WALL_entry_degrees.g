# WALL_entry_degrees.g  (Wall-Entry-Steps.md, Prop. 3.2 and Remark 3.4)
# Claims checked [exact] on GAP's transitive-groups library (degrees <= 30):
#  (A) For 9 <= n <= 15 there is no transitive group of degree m, n < m < 2n, having A_n as a quotient.
#      For n = 5,7,8 we list the exceptions (expected: n=5 at m=6; n=8 at m=15; none for n=7).
#  (B) Degree 2n is attained (minimal non-natural degree), e.g. A_n x C_2.
#  (C) "Disjoint" entries: transitive H with an epimorphism pi: H -> A_n with pi(H_1) = A_n
#      (equivalently ker pi transitive).  Minimal such degree <= 30 for n = 5,6,7.
HasAnQuotient := function(G, n)
  local o, R;
  o := Factorial(n)/2;
  if Size(G) mod o <> 0 then return []; fi;
  return Filtered(NormalSubgroups(G), R -> Index(G,R) = o and IsSimple(G/R) and
                   IsomorphismGroups(G/R, AlternatingGroup(n)) <> fail);
end;;
for n in [5..15] do
  hits := [];
  for m in [n+1 .. Minimum(2*n-1, 30)] do
    for i in [1..NrTransitiveGroups(m)] do
      G := TransitiveGroup(m,i);
      if Length(HasAnQuotient(G,n)) > 0 then Add(hits, [m,i]); fi;
    od;
  od;
  Print("n=",n,"  degrees ",n+1,"..",Minimum(2*n-1,30),"  transitive groups with A_n quotient: ",hits,"\n");
od;
# (B) degree 2n attained
for n in [5..15] do
  if 2*n <= 30 then
    found := false;
    for i in [1..NrTransitiveGroups(2*n)] do
      G := TransitiveGroup(2*n,i);
      if Length(HasAnQuotient(G,n)) > 0 then found := true; break; fi;
    od;
    Print("n=",n,"  degree 2n=",2*n," attained: ",found,"\n");
  fi;
od;
# (C) disjoint entries
for n in [5,6,7] do
  best := fail;
  for m in [n+1..30] do
    for i in [1..NrTransitiveGroups(m)] do
      G := TransitiveGroup(m,i);
      Rs := HasAnQuotient(G,n);
      if ForAny(Rs, R -> IsTransitive(R,[1..m])) then best := [m,i]; break; fi;
    od;
    if best <> fail then break; fi;
  od;
  Print("n=",n,"  minimal disjoint-entry degree (<=30): ",best,
        "  group: ", StructureDescription(TransitiveGroup(best[1],best[2])), "\n");
od;
QUIT;
