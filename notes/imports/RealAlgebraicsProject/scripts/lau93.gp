\\ Session 93: the Laurent moment family of decics and its lines in V_4 (exact).
\\ G(x; e5, e10) = A(x) - e5*x^5 + e10*A*(x), A = sum_{k<=4} (-1)^k binom(10,k) x^(10-k), A* = x^10 A(1/x).
\\ Claim: for sigma a root of G, y(k) = (sigma - 1) + kap*(1/sigma - 1) has Tr y^j = 0 for j = 1..4 (all kap),
\\ and Tr y^5 is a quintic in kap.  Then a real root kap gives y in V_5: charpoly x^10 - (quartic).
default(parisize, 10^9);
A = sum(k=0,4, (-1)^k*binomial(10,k)*x^(10-k));
As = sum(k=0,4, (-1)^k*binomial(10,k)*x^k);
G = A - e5*x^5 + e10*As;
\\ power sums of roots: positive from polsym(G), negative from polsym of reciprocal (monic after dividing by e10)
Ppos = polsym(G, 10);
Gr = polrecip(G)/e10;
Pneg = polsym(Gr, 10);
P(j) = if(j>=0, Ppos[j+1], Pneg[-j+1]);
\\ trace of Laurent polynomial L(s)/s^m given as polynomial L in s
trL(L, m) = sum(i=0, poldegree(L,s), polcoeff(L,i,s)*P(i-m));
tr_ypow(j) = trL(((s-1)*s + kap*(1-s))^j, j);   \\ y = (s-1) + kap*(1/s-1) = ((s-1)s + kap(1-s))/s
for(j=1,4, print("Tr y^", j, " = ", simplify(tr_ypow(j))));
q5 = simplify(tr_ypow(5));
print("Tr y^5 = ", factor(q5));
print("Laurent power sums P_j - 10 for |j|<=4: ", vector(9,i,simplify(P(i-5)-10)));
print("P_5 = ", simplify(P(5)), "   P_-5 = ", simplify(P(-5)));
\\ charpoly check at numbers: e5 = 300, e10 = 3, a symbolic kap: coefficients e1..e5 of charpoly of y
G0 = subst(subst(G, e5, 300), e10, 3);
print("G0 irreducible: ", polisirreducible(G0), "  real roots: ", polsturm(G0), "  galois: ", polgalois(G0));
yv = Mod((x-1)*x + kap*(1-x), G0) * Mod(1/x, G0);
cp = charpoly(yv, T);
print("charpoly coeffs of T^9..T^5 (should be 0,0,0,0, multiple of quintic):");
for(j=1,5, print("  T^", 10-j, ": ", factor(polcoeff(cp, 10-j, T))));
print("quintic at e5=300,e10=3: ", factor(subst(subst(q5,e5,300),e10,3)));
quit
