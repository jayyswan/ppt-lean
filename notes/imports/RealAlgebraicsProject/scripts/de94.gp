\\ de94.gp (session 94, S94.2): the affine (scaling + translation) family absorbs the complex condition Tr zeta = 0.
\\ For tau in K with charpoly g (degree 10 over Q), and z0 = X + iY (Y > 0), zeta_j = -(tau_j - z0)/(tau_j - conj z0).
\\ Tr zeta = 0  <=>  E := 10 g(u) + 2 i Y g'(u) = 0, u = X - iY.  E(X,-Y) = conj E(X,Y): Re E even in Y, Im E = Y*J.
\\ With W = Y^2: R(X,W) = Re E, J(X,W). Count all solutions (degree of the 0-dim scheme), its factor degrees over Q,
\\ and the real solutions with W > 0 (genuine affine maps), W < 0 (not real maps).
de(g, name) = {
  my(n = poldegree(g), u = X - I*Y, E, Re, Im, R, J, res, f, rr, npos, nneg, tot);
  E = 10*subst(g, x, u) + 2*I*Y*subst(g', x, u);
  Re = real(E); Im = imag(E);
  \\ to (X, W)
  R = substpol(Re, Y^2, W); J = substpol(Im/Y, Y^2, W);
  if (poldegree(R,Y) > 0 || poldegree(J,Y) > 0, error("parity"));
  res = polresultant(R, J, X);
  res = res / content(res);
  f = factor(res);
  rr = polrootsreal(res); npos = #select(w->w>0, rr); nneg = #select(w->w<0, rr);
  print(name, ": g = ", g);
  print("   real roots of g: ", #polrootsreal(g), "   Galois group: ", if(poldegree(g)<=11, polgalois(g)[4], "?"));
  print("   deg_X R = ", poldegree(R,X), ", deg_W R = ", poldegree(R,W), ", deg_X J = ", poldegree(J,X), ", deg_W J = ", poldegree(J,W));
  print("   resultant in W: degree ", poldegree(res), ", squarefree: ", issquarefree(res), ", factor degrees: ", vector(#f~, i, [poldegree(f[i,1]), f[i,2]]));
  print("   real roots W > 0: ", npos, "   W < 0: ", nneg, "   (W = 0 root: ", polcoef(res,0)==0, ")");
  \\ check X is a rational function of W generically: degree of gcd on a random root
  res
};
g1 = 2*polchebyshev(10,1,x/2) + x/7 + 1/3;      \\ totally real
g2 = x^10 + x^3 - 3*x - 1;                       \\ r = 2 (checked below)
g3 = x^10 - 5*x^9 + 2*x^7 + 11*x^4 - 3*x^2 + 7*x - 2;
r1 = de(g1, "g1"); r2 = de(g2, "g2"); r3 = de(g3, "g3");
quit
