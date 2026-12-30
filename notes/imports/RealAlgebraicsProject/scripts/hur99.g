# Session 99: Hurwitz data for (2A,2A,2A,3A) PSL(2,8)-covers of degree 9, and the PGammaL(2,8) polynomial dessin.
V := NormedRowVectors(GF(8)^2);;
G := Action(SL(2,8), V, OnLines);;
frob := PermList(List(V, v -> Position(V, NormedRowVector(List(v, c -> c^2)))));;
PG := ClosureGroup(G, frob);;
Print("orders ", Size(G), " ", Size(PG), "\n");
cl := ConjugacyClasses(G);;
ct := function(g) return SortedList(CycleLengths(g, [1..9])); end;;
inv := Filtered(Elements(G), g -> Order(g) = 2);;
c3 := First(cl, c -> ct(Representative(c)) = [3,3,3]);;
g4 := Representative(c3);;
Print("#2A=", Length(inv), " #3A=", Size(c3), "\n");
# ordered Nielsen tuples (g1,g2,g3,g4), gi in 2A (i<=3), g4 in 3A, product 1, generating G
NT := [];;
for c4 in AsList(c3) do
  for a in inv do for b in inv do
    c := (a*b)^-1 * c4^-1;
    if Order(c) = 2 and Size(Group(a,b,c,c4)) = 504 then Add(NT, [a,b,c,c4]); fi;
  od; od;
od;
Print("ordered Nielsen tuples (inner, unreduced): ", Length(NT), "\n");
# absolute classes: mod conjugation by PG (= normaliser of G in S_9)
key := function(t) return List(t, x -> ListPerm(x, 9)); end;;
canon := function(t) return Minimum(List(AsList(PG), h -> key(List(t, x -> x^h)))); end;;
# canonical forms are expensive; instead fix g4 = rep and use centraliser
NT4 := Filtered(NT, t -> t[4] = g4);;
CPG := Centralizer(PG, g4);;
Print("tuples with fixed g4: ", Length(NT4), "  |C_PG(g4)|=", Size(CPG), "\n");
can4 := function(t) return Minimum(List(AsList(CPG), h -> key(List(t, x -> x^h)))); end;;
reps := Set(List(NT4, can4));;
N := Length(reps);;
Print("absolute Nielsen classes (ordered 2A points): ", N, "\n");
# braid actions
s1 := t -> [t[1]*t[2]*t[1]^-1, t[1], t[3], t[4]];;
s2 := t -> [t[1], t[2]*t[3]*t[2]^-1, t[2], t[4]];;
s2i := t -> [t[1], t[3], t[3]^-1*t[2]*t[3], t[4]];;
s3 := t -> [t[1], t[2], t[3]*t[4]*t[3]^-1, t[3]];;
# normalise a tuple to have t[4]=g4 by conjugation in PG, then canonicalise
norm := function(t) local h; h := RepresentativeAction(PG, t[4], g4); return can4(List(t, x -> x^h)); end;;
A12 := t -> s1(s1(t));;
A23 := t -> s2(s2(t));;
A24 := t -> s2i(s3(s3(s2(t))));;
perm := function(F) return PermList(List(reps, r -> Position(reps, norm(F(List(r, PermList)))))); end;;
p12 := perm(A12);; p23 := perm(A23);; p24 := perm(A24);;
Print("cycle types: A12 ", CycleLengths(p12,[1..N]), "\n A23 ", CycleLengths(p23,[1..N]), "\n A24 ", CycleLengths(p24,[1..N]), "\n");
Print("products: ", p12*p23*p24 = (), " ", p24*p23*p12 = (), " ", p23*p12*p24=(), "\n");
H := Group(p12, p23, p24);;
orbs := Orbits(H, [1..N]);;
Print("components (orbits): ", List(orbs, Length), "\n");
for o in orbs do
  ind := Sum([p12,p23,p24], p -> Length(o) - Length(Cycles(p, o)));
  Print(" orbit size ", Length(o), " genus of ordered reduced Hurwitz curve: ", (ind - 2*Length(o) + 2)/2, "\n");
od;
# real covers with totally real interval: circle order (g1,g2,g3,g4) = h1, h1h2, h2h3, h3 style
# count triples of involutions h1,h2,h3 with h1h2 in 3A, h2h3 in 2A, generating
cnt := 0;;
for h1 in inv do for h2 in inv do
  if ct(h1*h2) = [3,3,3] then
    for h3 in inv do
      if Order(h2*h3) = 2 and Size(Group(h1,h2,h3)) = 504 then cnt := cnt + 1; fi;
    od;
  fi;
od; od;
Print("real tuples with a totally real interval, pattern (2,3,2,2): ", cnt, " = ", cnt/504, " x |G|\n");
# PGammaL polynomial dessin: gam0 outer of order 3, gam1 in 2A, gamInf 9-cycle, gam0*gam1*gamInf=1, transitive generating PG
outer3 := Filtered(Elements(PG), g -> Order(g) = 3 and not g in G);;
Print("outer order-3 cycle types: ", Collected(List(outer3, ct)), "\n");
D := [];;
for a in outer3 do for b in inv do
  c := (a*b)^-1;
  if ct(c) = [9] and Size(Group(a,b)) = 1512 then Add(D, [a,b,c]); fi;
od; od;
Print("dessin triples (gam0, gam1, gamInf): ", Length(D), "  classes mod PG: ", Length(D)/1512, "\n");
Print("cycle types of gam0 in dessins: ", Collected(List(D, d -> ct(d[1]))), "\n");
d := D[1];;
t := [d[2], d[1]*d[2]*d[1]^-1, d[1]^2*d[2]*d[1]^-2, (d[2]*d[1])^-3];;
Print("pullback tuple: types ", List(t, ct), " product ", Product(t) = (), " group order ", Size(Group(t)), "\n");
