\\ def103.gp (session 103): points of the fact-7 dial plane where f = T_9 + a T_q + c has defect >= 4
\\ (defect = deg gcd(f, f') = number of critical points of g_a = T_9 + a T_q, with multiplicity,
\\ whose critical value is -c). A branch point of a one-parameter subfamily with local monodromy in
\\ PGammaL(2,8) other than 1 needs defect >= 4 (types 1 2^4, 1^3 3^2 need 4; 3^3, 1^2 7, 1 2 6 need 6; 9 needs 8).
\\ Necessary condition: v = -c is a root of multiplicity >= 4 of R(a, v) = Res_x(g_a', g_a - v).
\\ Run: gp -q def103.gp
default(parisize, 10^9);
{
forvec(Q = [[1, 8]], q = Q[1]; if(gcd(q, 9) > 1, next);
  g = polchebyshev(9, 1, x) + a * polchebyshev(q, 1, x);
  R = polresultant(deriv(g, x), g - v, x);
  R1 = deriv(R, v); R2 = deriv(R1, v); R3 = deriv(R2, v);
  E1 = polresultant(R, R1, v); E2 = polresultant(R1, R2, v); E3 = polresultant(R2, R3, v);
  G = gcd(gcd(E1, E2), E3);
  print("q = ", q, ": deg_v R = ", poldegree(R, v), ", common factor of E1, E2, E3 in a: ", factor(G));
  \\ verify each root a0 of G: multiplicity structure of R(a0, v)
  F = factor(G)[, 1];
  for(i = 1, #F, if(poldegree(F[i], a) == 0, next);
    rts = polroots(F[i]);
    for(j = 1, #rts, a0 = rts[j];
      Ra = subst(R, a, a0); cr = polroots(Ra);
      \\ cluster the critical values
      print("   a0 = ", a0, "  critical values: ", round(real(cr) * 10^6) / 10^6, " + i*", round(imag(cr) * 10^6) / 10^6)));
  \\ also the critical-point collision locus (degenerate critical points)
  H = polresultant(deriv(g, x), deriv(deriv(g, x), x), x);
  print("   degenerate critical points at a with: ", factor(H)[, 1]~);
);
}
