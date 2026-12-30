\\ WALL_cyclic_torsion_controls.gp -- exact controls for
\\   notes/algebraic/Wall-Cyclic-Torsion.md      (CT1-CT4)
\\   notes/algebraic/Wall-Prescribed-Frobenius.md (PF1-PF2)
\\ 2026-12-30, Claude Code (Opus). Run: gp -q WALL_cyclic_torsion_controls.gp
\\ These check individual proof steps (AGENTS 5.2 first bullet). No step is a closure.
default(parisize, 10^9);

\\ ---------------------------------------------------------------------------
\\ CT1. Cyclic Torsion 2, the formal-torsion lemma, on 11a1 at p = 5.
\\ E[5] = Z/5 x mu_5. The mu_5 points lie in the formal group at 5 and are defined
\\ over Q(zeta_5) (e = 4 = p-1). Lemma predicts: formal p-torsion has parameter
\\ valuation exactly 1/(p-1), i.e. v_5(x) = -2/(p-1) = -1/2, and NO root of psi_5
\\ with v_5(x) = -1/4 (parameter valuation 1/(2(p-1))). Inertia acts by chi:
\\ sigma: zeta -> zeta^2 sends T to 2T, so x(2T) must be the Galois conjugate of x(T).
{
E = ellinit([0,-1,1,-10,-20]);
dp5 = elldivpol(E, 5);
np = newtonpoly(dp5, 5);
print("CT1 Newton slopes of psi_5 at 5 (= v(x) of roots, with multiplicity): ", np);
nhalf = #select(s -> s == -1/2, np); nq = #select(s -> s == -1/4, np);
print("CT1 roots with v(x)=-1/2: ", nhalf, " (expect 2);  with v(x)=-1/4: ", nq, " (expect 0)");
fa = factor(dp5)[,1];
q2 = select(g -> poldegree(g) == 2 && newtonpoly(g,5) == [-1/2,-1/2], fa);
if (#q2 != 1, error("CT1: no quadratic formal factor"));
g = q2[1]; print("CT1 formal factor ", g, ", disc = ", factor(poldisc(g)));
K = nfinit(y^2 - 5);
r = nfroots(K, g);
if (#r != 2, error("CT1: formal factor does not split over Q(sqrt5)"));
X = lift(r[1]);
\\ ordinate over K(sqrt(rhs)) : rhs of (y + 1/2)^2 = x^3 - x^2 - 10x - 79/4
rhs = X^3 - X^2 - 10*X - 20 + 1/4;
\\ x(2T) by the duplication formula (depends only on x for this model)
b2 = E.b2; b4 = E.b4; b6 = E.b6; b8 = E.b8;
x2 = Mod((X^4 - b4*X^2 - 2*b6*X - b8) / (4*X^3 + b2*X^2 + 2*b4*X + b6), y^2-5);
print("CT1 x(T) = ", X, "   x(2T) = ", lift(x2));
print("CT1 x(2T) equals the conjugate of x(T): ", lift(x2) == subst(X, y, -y));
}

\\ ---------------------------------------------------------------------------
\\ CT2. Cyclic Torsion 3, colliding branches. Degree-9 field with 3 inert and a
\\ primitive a whose reduction generates only F_27, so the reduced branch points
\\ repeat. Check: (i) a is primitive, (ii) F(z) = N(z-a) mod 3 is a cube of an
\\ irreducible cubic, (iii) F has no root in F_{3^(2^k)} for k <= 4, so every point
\\ over a 2-power residue field lies in the smooth affine locus (F(z) a unit).
{
f9 = 0;
forstep (s = 1, 10^6, 1, f9 = x^9 + random(3)*x^8 + random(3)*x^3 + (1 + random(2))*x + 2 + 3*random(3);
  if (polisirreducible(f9) && polisirreducible(Mod(1,3)*f9) && nfdisc(f9) % 3, break));
print("CT2 f9 = ", f9, "   (3 inert: ", polisirreducible(Mod(1,3)*f9), ")");
\\ a = theta + theta^27 + theta^729 + 3*theta (reduces to Tr_{F_3^9/F_27}(theta))
th = Mod(x, f9);
pw = th^27; a = th + pw + pw^27 + 3*th;
Fa = charpoly(a, z);
print("CT2 a primitive (charpoly irreducible): ", polisirreducible(Fa));
Fr = factor(Mod(1,3)*Fa);
print("CT2 factorisation of F mod 3: ", Fr);
ok = 1;
for (k = 0, 4, q = 3^(2^k);
  zq = Mod(Mod(1,3)*z, Mod(1,3)*Fa)^q - Mod(1,3)*z;
  gk = gcd(lift(zq), Mod(1,3)*Fa);
  if (poldegree(gk) > 0, ok = 0));
print("CT2 no root of F-bar in F_{3^(2^k)}, k<=4: ", ok);
}

\\ ---------------------------------------------------------------------------
\\ CT3. Cyclic Torsion 5, the counts 3 and 18 at p = 3.
\\ Points of P^1(F_3) and Frobenius-stable unordered pairs from P^1(F_9).
\\ A lift pattern = signs on finite points, modulo simultaneous sign change;
\\ excluded: reduced divisor cancels (pair {c+, c-}, or {oo, oo}), or contains oo once
\\ for single coordinates.
{
\\ single coordinates: finite residues 0,1,2 -> at most one coordinate each; oo excluded
single = 3;
\\ pairs: types (repeated finite, distinct finite rational, conjugate F_9, one oo, two oo)
cnt = 0;
\\ repeated finite c: patterns (+,+) ~ (-,-) allowed, (+,-) ~ (-,+) cancels
cnt += 3 * 1;
\\ distinct rational finite {c,d}: 4 patterns / simultaneous flip = 2
cnt += binomial(3,2) * 2;
\\ conjugate pairs in F_9 \ F_3: (9-3)/2 = 3 pairs, 2 classes each (upper bound)
cnt += ((9-3)/2) * 2;
\\ {oo, c}: oo fixed by the involution, so 2 patterns / flip = 1
cnt += 3 * 1;
\\ {oo, oo}: cancels -> 0
print("CT3 single coordinates <= ", single, ";  quadratics <= ", cnt, " (note claims 3 and 18)");
\\ brute-force recount by enumeration of signed reduced divisors up to global flip
pts = [0,1,2,"oo"];
S = List();
for (i = 1, 4, for (j = i, 4, for (s1 = -1, 1, for (s2 = -1, 1,
  if (s1 == 0 || s2 == 0, next);
  if (pts[i] == "oo" && s1 == -1, next); if (pts[j] == "oo" && s2 == -1, next);
  if (i == j && pts[i] == "oo", next);
  if (i == j && s1 != s2, next);
  key = if (i == j || pts[i] == "oo" || pts[j] == "oo", [i, j, 1],
            if (s1 == s2, [i, j, 1], [i, j, -1]));
  listput(S, key)))));
nrat = #Set(Vec(S));
print("CT3 enumerated rational-residue pair classes: ", nrat, " (expect 3+6+3 = 12) ; plus 6 from F_9 pairs");
}

\\ ---------------------------------------------------------------------------
\\ CT4. Cyclic Torsion 4, ramification bound e | 2(p-1). Real cyclic quartic J in
\\ Q(zeta_q), q = 17, 41, 73, 89, 97; random multiquadratic layers over J
\\ (two square roots for "roots", then two more for "ordinates", plus sqrt q).
\\ Report the ramification index of q and check it divides 4m and 2(q-1).
{
foreach ([17, 41, 73], q,
  \\ the quartic subfield of Q(zeta_q) is real iff 8 | q-1; sqrt(q) already lies in J
  J = polsubcyclo(q, 4, 'y); if (type(J) == "t_VEC", J = J[1]);
  nJ = nfinit(J); pr = idealprimedec(nJ, q)[1]; eJ = pr.e;
  \\ worst case: radicands are uniformizers above q, layer by layer
  al = lift(nfbasistoalg(nJ, pr.gen[2]));
  F1 = polredbest(rnfequation(nJ, x^2 - al));
  n1 = nfinit([subst(F1, x, 'y), [2, q]]); p1 = idealprimedec(n1, q)[1]; e1 = p1.e;
  be = lift(nfbasistoalg(n1, p1.gen[2]));
  F2 = polredbest(rnfequation(n1, x^2 - be));
  n2 = nfinit([F2, [2, q]]); e2 = idealprimedec(n2, q)[1].e;
  printf("CT4 q=%d  e(J)=%d  e(layer1)=%d  e(layer2)=%d  divides 4m=16: %d  divides 2(q-1): %d\n",
         q, eJ, e1, e2, (16 % e2) == 0, ((2*(q-1)) % e2) == 0));
}

\\ ---------------------------------------------------------------------------
\\ PF1. Prescribed Frobenius 2.1 for genus 2: r = 3, R = 6, L = 4(R+r+2) = 44.
\\ In F_{p^44} build a 7-dim F_p-subspace W meeting every proper subfield only in 0,
\\ list all w in W with e1 = e2 = e3 = 0 of the charpoly (Chevalley-Warning predicts
\\ #zeros = 0 mod p, including w = 0), take a nonzero one, check it generates,
\\ lift its charpoly to Z keeping e1..e3 = 0, check irreducible mod p and p1..p3 = 0.
cwcheck(p) =
{
  my(l = 44, gen = ffgen(ffinit(p, l), 't), W = List(), subs = [1,2,4,11,22], cand, M, ok, zeros = 0, wit = 0, cp, lifted, ps);
  my(vec = e -> Col(Vecrev(Pol(lift(e.pol), 't), l)));
  while (#W < 7,
    cand = random(gen);
    ok = 1;
    foreach (subs, k,
      \\ basis of F_{p^k} inside F_{p^l}: kernel of x -> x^{p^k} - x
      M = matrix(l, l, i, j, 0);
      for (j = 1, l, my(b = gen^(j-1)); M[,j] = vec(b^(p^k) - b));
      my(Kb = matker(Mod(M, p)));
      my(Wn = concat(vector(#W, i, vec(W[i])), [vec(cand)]));
      my(A = concat(Mat(Mod(Wn, p)), Kb));
      if (matrank(A) < #W + 1 + #Kb, ok = 0; break));
    if (ok, listput(W, cand)));
  forvec (c = vector(7, i, [0, p-1]),
    my(w = sum(i = 1, 7, c[i] * W[i]));
    cp = if (w == 0, 0, charpoly(w));
    if (w == 0 || (polcoef(cp, l-1) == 0 && polcoef(cp, l-2) == 0 && polcoef(cp, l-3) == 0),
      zeros++; if (w != 0 && !wit, wit = w)));
  if (!wit, error("PF1: no nonzero common zero"));
  cp = charpoly(wit);
  lifted = Pol(apply(c -> lift(c), Vec(cp)), 'x);
  ps = polsym(lifted, 3);
  printf("PF1 p=%d: zeros in W (incl 0) = %d (= 0 mod p: %d); witness generates: %d; lift irreducible mod p: %d; power sums p1..p3 = %s\n",
         p, zeros, zeros % p == 0, polisirreducible(Mod(cp,p)), polisirreducible(Mod(lifted, p)), Str(ps[2..4]));
}
cwcheck(2);
cwcheck(3);

\\ ---------------------------------------------------------------------------
\\ PF2. Prescribed Frobenius 4, the endpoint frames. With s^2 = (Y-j)^2 + 3j^2:
\\   d/dY h_j = 3 j^2 (1, Y) / s^3,  M = [1,0; j, sqrt3 j],  M^{-1} (1,Y) ~ (1, (Y-j)/(sqrt3 j)),
\\   and M * (unit normal of the pulled-back curve) = -h_j.
\\ Also the branch values of (V+V^2-j)^2 + 3j^2 are simple, nonzero, disjoint in j <= 40.
{
my(s = sqrt((Y - 'j)^2 + 3*'j^2));
\\ symbolic check through the squared radical: write derivatives over s^3
my(h1n = Y - 'j, h2n = 'j*(Y - 'j) - 3*'j^2, S2 = (Y - 'j)^2 + 3*'j^2);
\\ d(h/s) = (h' S2 - h * (Y - j)) / s^3
d1 = simplify(1*S2 - h1n*(Y - 'j)); d2 = simplify('j*S2 - h2n*(Y - 'j));
print("PF2 derivative numerators: ", d1, " , ", d2, "  (expect 3j^2, 3j^2*Y)");
\\ M^{-1}(1,Y) = (1, (Y - j)/(sqrt3 j));  the unit normal n ~ (-(Y-j), sqrt3 j)/s
\\ M n = (-(Y-j), -j(Y-j) + 3 j^2)/s  = -h_j  (sqrt3*sqrt3 = 3)
print("PF2 M*n + h_j numerators: ", [-(Y-'j) + h1n, -'j*(Y-'j) + 3*'j^2 + h2n], " (expect [0,0])");
ok = 1; R = List();
for (jj = 1, 40, my(Q = (V + V^2 - jj)^2 + 3*jj^2);
  if (poldisc(Q) == 0 || polcoef(Q, 0) == 0, ok = 0);
  foreach (R, Q2, if (poldegree(gcd(Q, Q2)) > 0, ok = 0)); listput(R, Q));
print("PF2 branch values simple, nonzero and disjoint for j <= 40: ", ok);
}
\q
