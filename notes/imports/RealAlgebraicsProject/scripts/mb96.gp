\\ mb96.gp (session 96): exact checks for S96.1 and S96.4.
\\ (1) Genus-2 curve C: y^2 = f(x), D = d*oo (d = 5, 6). Divisors Z in |D| are zeros of h(x) + e*y,
\\     x-coordinates are roots of g = h^2 - e^2 f. Discriminant of g in x, factored: the branch divisor
\\     Delta of |D| = P^{d-2} should have degree 2d + 2g - 2 = 2d + 2; monodromy S_d by a specialisation.
\\ (2) T1 root curves x^10 = sum a_i(t) x^i (deg a_i <= m): deg_t disc_x, squarefree; genus by
\\     Riemann-Hurwitz for the t-map vs the Newton-polygon (Pick) count.
default(parisize, 10^9);
f = x^5 - x + 1;
print("(1) genus 2, f = ", f);
\\ Restrict to a random line (a,b,c,e,w) = P + T*Q of the linear system and factor in T:
\\ the degree of a factor = degree of the corresponding component of the discriminant hypersurface,
\\ and an irreducible restriction to a random line proves that component irreducible.
setrand(1);
{
for(d = 5, 6,
  my(h, g, D, F, P, Q, v, sub, k, gs);
  if(d == 5, h = a + b*x + c*x^2, h = a + b*x + c*x^2 + w*x^3);
  g = h^2 - e^2*f;
  P = vector(5, i, random(41) - 20); Q = vector(5, i, random(41) - 20);
  sub = vector(5, i, P[i] + T*Q[i]);
  D = poldisc(substvec(g, [a,b,c,e,w], sub), x);
  F = factor(D);
  print("  d = ", d, ": deg_T disc = ", poldegree(D, T), " (2d - 2 = ", 2*d - 2, " in the coefficients of g, which are quadratic)");
  for(k = 1, #F~, print("    factor: degree ", poldegree(F[k,1], T), ", exponent ", F[k,2],
     if(poldegree(F[k,1], T) == 1, Str(" = ", F[k,1]), "")));
  print("    predicted deg Delta = 2d + 2g - 2 = ", 2*d + 2);
  print("    e on the line: ", sub[4], ", w on the line: ", sub[5], ", leading coefficient of g on the line: ", pollead(substvec(g,[a,b,c,e,w],sub), x));
  gs = if(d == 5, substvec(g,[a,b,c,e],[3,-1,2,1]), substvec(g,[a,b,c,e,w],[3,-1,2,1,1]));
  print("    specialisation ", gs, ": irreducible ", polisirreducible(gs), ", Galois group ", polgalois(gs)[4]);
);
}
print("(2) T1 root curves, d = 10");
setrand(96);
{
for(m = 1, 7,
  my(F = x^10, Dt, dD, gc, gRH, gPick, sf);
  for(i = 0, 4, F -= sum(j = 0, m, (random(21) - 10)*t^j)*x^i);
  Dt = poldisc(F, x);
  dD = poldegree(Dt, t);
  sf = issquarefree(Dt);
  gc = gcd(6, m);
  gRH = (dD - 20 + 6 - gc)/2 + 1;
  gPick = (14*m - 10 - m - 4 - gc)/2 + 1;
  print("  m = ", m, ": deg_t disc = ", dD, " (13m = ", 13*m, "), squarefree: ", sf,
        ", genus RH = ", gRH, ", genus Pick = ", gPick, ", x-degree = ", poldegree(F, t));
);
}
quit
