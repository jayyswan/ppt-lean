\\ dec110.gp (session 110): box search for x^10 + a x + b over Q whose stem field has a cyclic quintic subfield
\\ (S2 wr C5 Frobenius patterns: all factor degrees <= 2, or all in {5, 10}). Set A0, A1, B before reading this file.
good(f, D, p, P) = { forprime(l = 3, P, if (D % l == 0, next);
   my(d = apply(poldegree, factormod(f, l)[,1]~));
   if (!(vecmax(d) <= 2 || #select(x -> x % p, d) == 0), return(0))); 1 };
cnt = 0;
{
for (a = A0, A1, for (b = -B, B, if (b == 0, next);
  my(f = x^10 + a*x + b, D = 10^10*b^9 - 9^9*a^10);
  if (D == 0, next);
  if (!good(f, D, 5, 60), next);
  if (!polisirreducible(f), next);
  if (!good(f, D, 5, 600), next);
  cnt++;
  print([a, b, polsturm(f), polgalois(f)[1..2]]));
  if (a % 100 == 0, print("  done a = ", a)));
};
print("passed: ", cnt, "  (a = ", A0, "..", A1, ", |b| <= ", B, ")");
quit
