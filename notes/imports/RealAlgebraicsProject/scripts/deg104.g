# Session 104: stable limit (a -> 0) of the coset cover X_M -> P^1_c, M = PGammaL(2,8),
# along the fact-7 pencil c |-> T_9 + a T_q + c.  As a -> 0 the 8 simple critical values
# collide in two groups of 4 at c = +-1 (Chebyshev T_9).  Local monodromies:
#   bubble at +1: t1,t3,t5,t7 (disjoint transpositions of the path dessin of T_9)
#   bubble at -1: t2,t4,t6,t8
#   main component: tau1 = t1 t3 t5 t7, taum = t2 t4 t6 t8, sigma_inf = (tau1*taum)^-1.
# Dual graph of the admissible cover: vertices = orbits of the local groups on the 240 cosets,
# edges = cycles of tau1 (node at +1) and of taum (node at -1).
# Output: vertex genera, edge list, genus check, written to graph104.txt.
G := SymmetricGroup(9);;
t := List([1..8], i -> (i, i+1));;
prims := Filtered(AllPrimitiveGroups(NrMovedPoints, 9), H -> Size(H) = 1512);;
M := prims[1];; Print("M: ", Size(M), " ", IsSubgroup(AlternatingGroup(9), M), "\n");
hom := FactorCosetAction(G, M);;
T := List(t, x -> Image(hom, x));;
N := 240;;
tau1 := T[1]*T[3]*T[5]*T[7];; taum := T[2]*T[4]*T[6]*T[8];; sinf := (tau1*taum)^-1;;
Print("sinf order on 9 points: ", Order((t[1]*t[3]*t[5]*t[7]*t[2]*t[4]*t[6]*t[8])^-1), "\n");
Print("global group transitive: ", IsTransitive(Group(T), [1..N]), "\n");
orbs := function(gens) return Orbits(Group(gens), [1..N]); end;;
Omain := orbs([tau1, taum]);; Oplus := orbs([T[1],T[3],T[5],T[7]]);; Ominus := orbs([T[2],T[4],T[6],T[8]]);;
# genus of a component: RH over the component's branch points, restricted to an orbit
indexOn := function(g, O) return Length(O) - Length(Cycles(g, O)); end;;
genusComp := function(O, branch) local s; s := Sum(branch, g -> indexOn(g, O));
  return (s - 2*Length(O))/2 + 1; end;;
gm := List(Omain, O -> genusComp(O, [tau1, taum, sinf]));;
gp := List(Oplus, O -> genusComp(O, [T[1],T[3],T[5],T[7], tau1]));;
gn := List(Ominus, O -> genusComp(O, [T[2],T[4],T[6],T[8], taum]));;
which := function(Os, x) return PositionProperty(Os, O -> x in O); end;;
nm := Length(Omain);; np := Length(Oplus);; nn := Length(Ominus);;
edges := [];;
for c in Cycles(tau1, [1..N]) do Add(edges, [which(Omain, c[1]), nm + which(Oplus, c[1]), Length(c)]); od;
for c in Cycles(taum, [1..N]) do Add(edges, [which(Omain, c[1]), nm + np + which(Ominus, c[1]), Length(c)]); od;
V := nm + np + nn;; NE := Length(edges);;
Print("vertices main/plus/minus: ", nm, " ", np, " ", nn, "  edges: ", NE, "\n");
Print("orbit sizes main: ", Collected(List(Omain, Length)), "\n");
Print("orbit sizes plus: ", Collected(List(Oplus, Length)), "\n");
Print("component genera main ", Collected(gm), " plus ", Collected(gp), " minus ", Collected(gn), "\n");
Print("total genus = ", Sum(gm) + Sum(gp) + Sum(gn) + NE - V + 1, " (b1 = ", NE - V + 1, ")\n");
# genus of the generic fibre directly
Print("generic genus = ", (Sum(T, g -> indexOn(g,[1..N])) + indexOn(sinf,[1..N]) - 2*N)/2 + 1, "\n");
PrintTo("graph104.txt", V, "\n");
for e in edges do AppendTo("graph104.txt", e[1], " ", e[2], " ", e[3], "\n"); od;
QUIT;
