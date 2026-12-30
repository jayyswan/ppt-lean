\\ fib112.gp (session 112, Phase A3): real roots of Phi_11(X, j) for real j across the line,
\\ including near the elliptic points j = 0, 1728 (checks that j: X_0(11)(R) -> RP^1 is a 2:1 cover without folds).
default(parisize, 10^9);
Phi = polmodular(11);
cnt = Map();
js = concat([-10^12, -10^6, -32768, -121, -24729001, -1, -10^-6, 0, 10^-6, 1, 1727, 1728 - 10^-9, 1728, 1728 + 10^-9, 1729, 10^6, 10^12, 6912/31], vector(400, k, (k - 200)^3 * 37/10));
for(i = 1, #js, j = js[i]; F = subst(Phi, y, j); F = F/content(F); g = gcd(F, deriv(F, x)); n = polsturm(F); \
  if(poldegree(g) > 0, print("j = ", j, ": repeated roots, gcd degree ", poldegree(g), ", distinct real roots ", polsturm(F/g))); \
  k = Str(n); if(mapisdefined(cnt, k), mapput(cnt, k, mapget(cnt, k) + 1), mapput(cnt, k, 1)));
print("number of real roots (with multiplicity, Sturm) : count of j values = ", Mat(cnt));
E0 = ellinit([0,-1,1,-10,-20]); print("X_0(11) = 11a1: disc ", factor(E0.disc), " (negative: one real component)");
quit;
