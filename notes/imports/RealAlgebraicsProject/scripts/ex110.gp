\\ ex110.gp (session 110): the sextic trinomial f = x^6 + 49x - 49 and the cyclic cubic field Q(2cos(2pi/7)).
f = x^6 + 49*x - 49;
print("Galois group: ", polgalois(f));
print("real roots: ", polsturm(f), "  disc factored: ", factor(poldisc(f)));
k = t^3 + t^2 - 2*t - 1;   \\ minimal polynomial of 2cos(2pi/7)
K = nfinit(k);
print("polredabs of the cubic subfield: ", polredabs(nfsubfields(f,3)[1][1]));
F = nffactor(K, subst(f, x, x));
print("factorisation of f over Q(2cos(2pi/7)):"); for (i = 1, #F[,1], print("  ", lift(F[i,1])));
\\ express 2cos(2pi/7) as a polynomial in a real root alpha of f
S = nfsubfields(f, 3); e = S[1][2];   \\ embedding: root of S[1][1] as polynomial in x mod f
print("cubic subfield generator in terms of alpha: ", e);
al = polrootsreal(f); print("real roots of f: ", al);
for (i = 1, #al, my(v = subst(e, x, al[i])); print("  alpha = ", al[i], " -> generator value ", v, "  (cubic ", S[1][1], ")"));
\\ map to 2cos(2pi/7): find the rational expression of 2cos(2pi/7) in Q(alpha)
nf = nfinit(f);
r = nfroots(nf, k); print("roots of t^3 + t^2 - 2t - 1 in Q(alpha): ", apply(z -> lift(nfbasistoalg(nf, z)), r));
c = 2*cos(2*Pi/7);
for (i = 1, #al, for (j = 1, #r, my(v = subst(lift(nfbasistoalg(nf, r[j])), x, al[i])); if (abs(v - c) < 1e-20, print("2cos(2pi/7) = ", lift(nfbasistoalg(nf, r[j])), " at alpha = ", al[i]))));
quit
