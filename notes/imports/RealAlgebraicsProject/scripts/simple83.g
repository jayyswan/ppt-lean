# Session 83 (from simple82.g, DMAX = 126): nonabelian simple groups S with small minimal degree m(S), from the primitive groups library.
# m(S) = least index of a proper subgroup = least degree of a primitive (faithful) action.
# Part 1: for d = 5..DMAX, the simple primitive groups of degree d; record the first degree at which each type occurs.
# Part 2 (check of the section claim): every nonabelian composition factor T of every primitive group of degree d <= DMAX
#         has m(T) <= d (with m read off from Part 1; factors first seen above DMAX are flagged).
DMAX := 126;;
first := rec();;
names := [];;
for d in [5..DMAX] do
  for G in AllPrimitiveGroups(NrMovedPoints, d) do
    if IsSimpleGroup(G) and not IsAbelian(G) then
      nm := IsomorphismTypeInfoFiniteSimpleGroup(G).name;
      if not IsBound(first.(nm)) then
        first.(nm) := d; Add(names, nm);
        Print("m = ", d, " : ", nm, "\n");
      fi;
    fi;
  od;
od;
Print("number of simple groups with 9 <= m <= 126: ", Length(Filtered(names, n -> first.(n) >= 9)), "\n");
bad := 0;; checked := 0;;
for d in [5..DMAX] do
  for G in AllPrimitiveGroups(NrMovedPoints, d) do
    cs := CompositionSeries(G);
    for i in [1..Length(cs)-1] do
      F := cs[i]/cs[i+1];
      if not IsAbelian(F) then
        checked := checked + 1;
        nm := IsomorphismTypeInfoFiniteSimpleGroup(F).name;
        if not IsBound(first.(nm)) or first.(nm) > d then
          bad := bad + 1; Print("VIOLATION: degree ", d, " group ", G, " factor ", nm, "\n");
        fi;
      fi;
    od;
  od;
  Print("degree ", d, " done: factors so far ", checked, ", violations ", bad, "\n");
od;
Print("section check: ", checked, " nonabelian factors of primitive groups of degree <= 126, violations ", bad, "\n");
QUIT;
