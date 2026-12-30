\\ def106.gp (session 106, S106.3): points of the fact-7 dial plane (a, c) where f = T_12 + a T_q + c
\\ has defect >= 6 (defect = deg gcd(f, f') = multiplicity of v = -c as a root of R(a, v) = Res_x(g_a', g_a - v),
\\ g_a = T_12 + a T_q). A modular local monodromy at a finite point needs defect >= 6 (2^6: 6, 3^4: 8, (11,1): 10).
\\ q in {1, 5, 7, 11} (gcd(q, 12) = 1; other q decompose through T_d, imprimitive). Run: gp -q def106.gp
default(parisize, 2*10^9);
{
foreach([1, 5, 7, 11], q,
  g = polchebyshev(12, 1, x) + a * polchebyshev(q, 1, x);
  R = polresultant(deriv(g, x), g - v, x);
  D = vector(6); D[1] = R; for(k = 2, 6, D[k] = deriv(D[k-1], v));
  G = 0; for(k = 1, 5, G = gcd(G, polresultant(D[k], D[k+1], v)));
  print("q = ", q, ": deg_v R = ", poldegree(R, v), ", deg_a R = ", poldegree(R, a), ", common factor of E0..E4 in a: ", factor(G));
  F = factor(G)[, 1];
  for(i = 1, #F, if(poldegree(F[i], a) == 0, next);
    rts = polroots(F[i]);
    for(j = 1, #rts, a0 = rts[j]; cr = polroots(subst(R, a, a0));
      print("   a0 = ", a0, "  critical values (rounded): ", vecsort(round(real(cr) * 10^6) / 10^6))));
  H = polresultant(deriv(g, x), deriv(deriv(g, x), x), x);
  print("   degenerate critical points only at a with: ", factor(H)[, 1]~);
);
}
quit
