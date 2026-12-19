\\ MO 214693 witness tower  Q(theta) < Q(alpha) < Q(beta)   [v2: fixed variable priorities]
\\   g  = y^3 + 2y - 1        theta
\\   f  = y^27 + 2y^9 - 1     alpha,  alpha^9 = theta
\\   fb = (y^3-1)^27 + 2(y^3-1)^9 - 1 = f(y^3 - 1)   beta,  beta^3 = 1 + alpha
\\ Run:  gp -q < mo214693_witness_checks.gp > mo214693_witness_checks_out.txt    (PARI/GP 2.17.3)
default(parisizemax, 4000000000);

g  = y^3 + 2*y - 1;
f  = y^27 + 2*y^9 - 1;
fb = (y^3-1)^27 + 2*(y^3-1)^9 - 1;

print("== 1. degrees ==");
print("  g  irreducible: ", polisirreducible(g), "   nfdisc: ", nfdisc(g));
print("  f  irreducible: ", polisirreducible(f), "   deg: ", poldegree(f));
print("  fb irreducible: ", polisirreducible(fb), "   deg: ", poldegree(fb));
print("  fb nonzero terms: ", #select(c -> c != 0, Vec(fb)));

print("== 2. theta is not a cube in Q(theta) ==");
nf = nfinit(g);
print("  nf signature: ", nf.sign, "  disc: ", nf.disc);
print("  x^9 - theta over Q(theta): ", nffactor(nf, x^9 - y));
print("  x^3 - theta over Q(theta): ", nffactor(nf, x^3 - y));

print("== 3. primes above 2 (residue degrees: the mod-2 argument) ==");
P = idealprimedec(nf, 2);
for (i = 1, #P, print("  prime ", i, ":  e = ", P[i][3], "  f = ", P[i][4]));

print("== 4. local factorization of fb at 3 ==");
t = gettime();
F = factorpadic(fb, 3, 10);
print("  time (ms): ", gettime());
print("  #factors: ", #F~);
print("  degrees: ", vector(#F~, i, poldegree(F[i,1])));
print("  exps:    ", vector(#F~, i, F[i,2]));

print("== 5. is 1+alpha a cube in Q(alpha)? ==");
fa = nfinit(f);
print("  norm(1+alpha) = ", nfeltnorm(fa, 1 + y));
print("  x^3 - (1+alpha) over Q(alpha): ", nffactor(fa, x^3 - (1 + y)));

print("== 6. Galois groups ==");
print("  polgalois(g) = ", polgalois(g));
