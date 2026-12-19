# WALL_basechange_fpf.g  (GAP 4)  -- notes/algebraic/Wall-RD.md §5
# Is (S_{2k}, c) 4-real when c is a fixed-point-free involution?  (Wall-Isaacs.md §0 definition.)
# G* = A_{2k}<c>.  fix_c(G*/K) = |C_{G*}(c)| * |c^{G*} cap K| / |K|.
# fix <= 3 forces |K| >= |C(c)|/3, so we enumerate all conjugacy classes of subgroups K of G* with
# |K| >= |C(c)|/3 by descending through maximal subgroups (every such K lies on a chain of maximal
# subgroups of order >= the bound), and report min fix over K with fix > 0 and K not containing A_{2k}.
MinFixLarge := function(Gs, c, Ginf)
  local C, cl, bound, todo, seen, res, K, M, f, key, isnew, L;
  C := Size(Centralizer(Gs, c));
  cl := ConjugacyClass(Gs, c);
  bound := C/3;
  todo := [Gs]; seen := [Gs]; res := [];
  while todo <> [] do
    K := Remove(todo);
    for M in MaximalSubgroupClassReps(K) do
      if Size(M) >= bound then
        isnew := true;
        for L in Filtered(seen, x -> Size(x) = Size(M)) do
          if IsConjugate(Gs, L, M) then isnew := false; break; fi;
        od;
        if isnew then Add(seen, M); Add(todo, M); fi;
      fi;
    od;
  od;
  for K in seen do
    if not IsSubgroup(K, Ginf) then
      f := C * Number(Elements(K), x -> x in cl) / Size(K);
      if f > 0 then Add(res, [f, Size(K), Index(Gs, K), StructureDescription(K)]); fi;
    fi;
  od;
  Sort(res);
  return [C, Length(seen), res{[1..Minimum(6, Length(res))]}];
end;

for k in [3,4,5,6] do
  n := 2*k;
  c := Product(List([1..k], i -> (2*i-1, 2*i)));
  Ginf := AlternatingGroup(n);
  Gs := ClosureGroup(Ginf, c);
  r := MinFixLarge(Gs, c, Ginf);
  Print("n=", n, " k=", k, " |C(c)|=", r[1], " classes(|K|>=C/3)=", r[2], "\n  smallest fix (fix, |K|, index, K): ", r[3], "\n");
od;
# q_min for k=4 (G* = A_8): least index of K with c in K, K not containing A_8.
c := (1,2)(3,4)(5,6)(7,8); A8 := AlternatingGroup(8);
cands := Filtered(List(ConjugacyClassesSubgroups(A8), Representative),
           K -> Index(A8,K) > 1 and Index(A8,K) <= 60 and ForAny(ConjugacyClass(A8,c), x -> x in K));
Print("k=4: indices <= 60 of K containing a conjugate of c: ", Set(List(cands, K -> Index(A8,K))), "\n");
QUIT;
