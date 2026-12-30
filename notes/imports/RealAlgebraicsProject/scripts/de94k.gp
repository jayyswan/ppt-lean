\\ de94k.gp (session 94, S94.2): cost of Tr zeta^k = 0 alone on the affine family, k = 1, 2, 3.
\\ zeta_j = (tau_j - z)/(tau_j - u), u = conj z = X - iY; Tr zeta^k = sum_m binom(k,m) (u - z)^m S_m(u),
\\ S_m(u) = sum_j (tau_j - u)^(-m) = (-1)^m * (-1)^(m-1)/(m-1)! * L^(m-1)(u), L = g'/g.
cost(g, k) = {
  my(L = g'/g, Sm, T, num, u = X - I*Y, E, R, J, res, f, rr);
  T = 10; for(m=1,k, Sm = (-1)^m*(-1)^(m-1)/(m-1)!*derivn(L,m-1,x); T += binomial(k,m)*(-2*I*Y)^m*subst(Sm,x,u));
  num = numerator(T*subst(g,x,u)^k);
  E = num; R = substpol(real(E), Y^2, W); J = substpol(imag(E)/Y, Y^2, W);
  if (poldegree(R,Y) > 0 || poldegree(J,Y) > 0, error("parity"));
  res = polresultant(R, J, X); res = res/content(res);
  \\ remove W-power and repeated factors
  f = factor(res);
  rr = polrootsreal(f[#f~,1]);
  print("k = ", k, ": resultant degree ", poldegree(res), ", factors [deg, mult]: ", vector(#f~, i, [poldegree(f[i,1]), f[i,2]]));
};
g2 = x^10 + x^3 - 3*x - 1;
for(k=1,3, cost(g2,k));
quit
