\\ rexp106.gp: export R(a, v) = Res_x(g', g - v), g = T_12 + a T_q, for q = 1, 11, as [i, j, coeff] (a^i v^j)
{ foreach([1, 11], q, g = polchebyshev(12, 1, x) + a*polchebyshev(q, 1, x); R = polresultant(deriv(g, x), g - v, x);
  R = R / content(R); L = List();
  for(j = 0, poldegree(R, v), cj = polcoeff(R, j, v); for(i = 0, poldegree(cj, a), cc = polcoeff(cj, i, a); if(cc, listput(L, [i, j, cc]))));
  write("R106_q" q ".txt", Vec(L)); print("q = ", q, ": terms ", #L, ", total degree ", vecmax(apply(t -> t[1] + t[2], Vec(L))))) };
quit
