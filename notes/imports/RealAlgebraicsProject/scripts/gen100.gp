\\ gen100.gp (session 100): generic Galois groups of the unbounded engines, by one rational specialisation each.
\\ A specialisation with group S_n proves the arithmetic generic group over Q(dials) is S_n, so the geometric group
\\ contains A_n and every composition factor of a generic step is alternating or cyclic (input to S100.3).
\\ Run: gp -q gen100.gp   (needs pari-galdata for polgalois in degrees 8-11)
default(parisize, 10^8);
grp(f) = if(!polisirreducible(f), "reducible", my(g = polgalois(f)); Str(g[4], " order ", g[1]));
cheb(n) = polchebyshev(n, 1, x);
\\ fact 7: T_n + a T_q + c at (a, c) = (3/7, 2/11)
{
for(n = 9, 10,
  for(q = 1, n - 1,
    my(f = cheb(n) + 3/7*cheb(q) + 2/11);
    print("fact7 T_", n, " + (3/7)T_", q, " + 2/11: ", grp(f), "; real roots ", polsturm(f))));
}
\\ fact 7 all-real regime: small a, c
{
for(q = 1, 8, my(f = cheb(9) + 1/10*cheb(q) + 1/20);
  print("fact7 small T_9 + T_", q, "/10 + 1/20: ", grp(f), "; real roots ", polsturm(f)));
}
\\ Engine S: A cos p th + B sin p th + C cos q th + D sin q th + E, times (1+t^2)^p, t = tan(th/2)
es(p, q, A, B, C, D, E) = {
  my(u = (1 + I*t)^(2*p), v = (1 + I*t)^(2*q) * (1 + t^2)^(p - q));
  A*real(u) + B*imag(u) + C*real(v) + D*imag(v) + E*(1 + t^2)^p;
}
{
for(q = 1, 4,
  my(f = es(5, q, 1, 2/3, 1/5, 1/7, 1/11));
  print("EngS(5,", q, ") generic dials: deg ", poldegree(f), " ", grp(f), "; real roots ", polsturm(f));
  my(g = es(5, q, 1, 1/3, 1/10, 1/13, 1/17));
  print("EngS(5,", q, ") all-real regime: ", grp(g), "; real roots ", polsturm(g)));
}
\\ odd degree: root at theta = pi (t = infinity): E = -(-1)^p A - (-1)^q C
{
forstep(q = 1, 3, 2,
  my(A = 1/10, B = 1, C = 1/10, D = 0, E = -(-1)^5*A - (-1)^q*C);
  my(f = es(5, q, A, B, C, D, E));
  print("EngS(5,", q, ") odd, plan values: deg ", poldegree(f), " ", grp(f), "; real roots ", polsturm(f));
  my(A2 = 1/10, B2 = 1, C2 = 1/9, D2 = 1/13, E2 = -(-1)^5*A2 - (-1)^q*C2);
  my(g = es(5, q, A2, B2, C2, D2, E2));
  print("EngS(5,", q, ") odd, generic: deg ", poldegree(g), " ", grp(g), "; real roots ", polsturm(g)));
}
\\ trinomial, fact 4, T1 (control)
print("trinomial x^9 + 3x + 5: ", grp(x^9 + 3*x + 5));
print("fact 4 x^9 - (2x^3 - x^2 + 3x - 7): ", grp(x^9 - (2*x^3 - x^2 + 3*x - 7)));
print("T1 x^9 - (x^4 - 3x^3 + x^2 + 2x - 5): ", grp(x^9 - (x^4 - 3*x^3 + x^2 + 2*x - 5)));
print("trinomial x^10 + 3x + 5: ", grp(x^10 + 3*x + 5));
quit
