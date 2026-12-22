\\ Wall-Odd-Helpers Prop R check (step check, [numerical]: class numbers via bnfinit are GRH-conditional).
\\ Claim: K totally real, h^+(K) odd, Y in O_K generating K, D = charpoly(Y), a in Z with Y + a >> 0.
\\ If (-1)^n D(-a) = N(Y+a) is a rational square and coprime to disc(D), then Y + a is a square in K.
\\ (Necessity of N square is trivial.)  Control: fields with h^+ even should show failures.
default(parisize, 10^9);
issq_K(nfz, f, xel) = #nfroots(nfz, x^2 - subst(lift(xel), x, 'z)) > 0;
test(f, B, A) = {
  my(hp = bnfnarrow(bnfinit(f, 1))[1], nfz = nfinit(subst(f, x, 'z)), n = poldegree(f));
  my(hits = 0, good = 0, bad = 0, Stouch = 0, Stsq = 0);
  forvec(b = vector(n - 1, i, [-B, B]),
    my(Y = Mod(sum(i = 1, n - 1, b[i] * x^i), f), D = charpoly(Y));
    if (!polisirreducible(D), next);
    my(dD = poldisc(D), minY = vecmin(real(polroots(D))));
    for (a = floor(-minY) + 1, A,
      my(N = (-1)^n * subst(D, x, -a));
      if (N <= 0 || !issquare(N), next);
      hits++;
      my(sq = issq_K(nfz, f, Y + a));
      if (gcd(N, dD) != 1, Stouch++; Stsq += sq; next);
      if (sq, good++, bad++; if (bad <= 3, print("   counterexample-type: Y = ", lift(Y), ", a = ", a, ", N = ", factor(N))))));
  print("K = ", f, "  h+ = ", hp, " | N-square hits: ", hits, " | disc-coprime: square ", good, ", NOT square ", bad, " | disc-touching: ", Stouch, " (of which square ", Stsq, ")");
}
test(x^5 - 2*x^4 - 6*x^3 + 11*x^2 - 1, 3, 400);
test(x^5 - 2*x^4 - 8*x^3 + 15*x^2 - 3*x - 2, 3, 400);
test(x^5 - 11*x^3 - 6*x^2 + 4*x + 1, 3, 400);
test(x^5 - 11*x^3 - 6*x^2 + 6*x + 3, 3, 400);
