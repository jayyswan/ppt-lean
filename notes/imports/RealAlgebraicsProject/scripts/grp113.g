# grp113.g  session 113, main line G1 Phase B1
G := PGL(2,11);; P := DerivedSubgroup(G);;
Print("|G|=",Size(G)," |P|=",Size(P)," deg=",LargestMovedPoint(G),"\n");
invs := Filtered(ConjugacyClasses(G), C->Order(Representative(C))=2);;
for C in invs do r:=Representative(C); Print("inv class: in PSL ",r in P," fixed pts ",12-NrMovedPoints(r),"\n"); od;
c := First(List(invs,Representative), r -> not r in P);;
# (1) subgroups containing a conjugate of c
Print("(1) subgroup classes containing c:\n");
for S in ConjugacyClassesSubgroups(G) do
  H := Representative(S);
  if ForAny(ConjugacyClass(G,c), y -> y in H) then
    Print("  order ",Size(H)," index ",Index(G,H)," solvable ",IsSolvable(H)," ",StructureDescription(H),
          " orbits ",List(Orbits(H,[1..12]),Length),"\n");
  fi;
od;
# (2) F_2 permutation module
for K in [G,P] do
  M := PermutationGModule(K, GF(2));;
  Print("(2) F2 perm module of order ",Size(K),": composition factor dims ",
     List(MTX.CompositionFactors(M), f->f.dimension), " #submodules ", Length(MTX.BasesSubmodules(M)), " dims ",
     List(MTX.BasesSubmodules(M),Length),"\n");
od;
# (3) genus of Gamma_n / H for the trinomial Belyi cover (branch cycles (n), (n-1,1), (2,1^(n-2)))
centsize := function(ct) local n,cnt,res,k; res:=1; for k in Set(ct) do cnt:=Number(ct,x->x=k); res:=res*k^cnt*Factorial(cnt); od; return res; end;
ctype := function(g,n) local ct; ct := CycleLengths(g,[1..n]); return SortedList(ct); end;
genusQ := function(H,n)
  local cls, tab, fix, N, sig, tot, s, e, orb, k, t, ct;
  tab := [];
  for cls in ConjugacyClasses(H) do
    ct := ctype(Representative(cls),n);
    Add(tab, [ct, Size(cls)]);
  od;
  fix := function(ct) local m; m := Sum(Filtered(tab, x->x[1]=ct), x->x[2]); return centsize(ct)*m/Size(H); end;
  N := Factorial(n)/Size(H);
  sig := [ CycleFromList([1..n]), CycleFromList([1..n-1]), (1,2) ];
  tot := 0;
  for s in sig do
    e := Order(s); orb := 0;
    for k in [0..e-1] do orb := orb + fix(ctype(s^k,n)); od;
    orb := orb/e; tot := tot + (N - orb);
  od;
  return [N, (tot - 2*N)/2 + 1];
end;
Print("(3) m=1: Gamma_12/PGL(2,11): [N, genus] = ", genusQ(G,12), "\n");
Print("    m=1: Gamma_12/PSL(2,11): ", genusQ(P,12), "\n");
# (4) m = 2: subgroups H of C2 wr PGL(2,11) on 24 points projecting onto PGL(2,11)
W := WreathProduct(CyclicGroup(IsPermGroup,2), G);;
emb := Embedding(W,1);; B := NormalClosure(W, Image(emb));;  # base group 2^12
pr := Projection(W);;
Print("(4) |W|=",Size(W)," |B|=",Size(B)," moved ",LargestMovedPoint(W),"\n");
blocks := Blocks(W,[1..24]);; Print("    blocks of size ", Length(blocks[1]), "\n");
NS := Filtered(NormalSubgroups(W), N -> IsSubgroup(B,N));;
Print("    W-normal subgroups of B (G-submodules): orders ", List(NS,Size), "\n");
for N in NS do
  hom := NaturalHomomorphismByNormalSubgroup(W,N);
  Q := Image(hom); BQ := Image(hom,B);
  comps := ComplementClassesRepresentatives(Q, BQ);
  for Cq in comps do
    H := PreImage(hom, Cq);
    tr := IsTransitive(H,[1..24]);
    good := Filtered(List(ConjugacyClasses(H),Representative), g -> Order(g)=2 and NrMovedPoints(g)=22
               and ForAny(blocks, b -> IsSubset(b, Difference([1..24], MovedPoints(g)))));
    Print("    N=",Size(N)," |H|=",Size(H)," transitive ",tr, " r=2 involution (both fixed pts in one block) ", Length(good)>0);
    if tr then Print(" genus(Gamma_24/H) = ", genusQ(H,24)[2]); fi;
    Print("\n");
  od;
od;
QUIT;
