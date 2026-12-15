\\ Lead B sanity sieve: rational t = a/b with Z^18 - t Z + t having two real roots
\\ (t < 0 or t > T_18 = 18^18/17^17 ~ 47.6) and Galois group inside S_2 wr S_9.
\\ Necessary condition at each good prime p: in the factorisation mod p every odd degree
\\ occurs an even number of times (a block-cycle of length k gives (k,k) or (2k)).
\\ A survivor of all primes would be a candidate; expected count 0.
okp(f, p) = {
  my(F = factormod(f, p)[,1], c = vector(18));
  for (i = 1, #F, my(d = poldegree(lift(F[i]))); c[d]++);
  forstep (d = 1, 17, 2, if (c[d] % 2, return(0)));
  1;
}
T18 = 18^18 / 17^17;
sieve() = {
  my(B = 150, tested = 0, surv = List(), t, f, k, good);
for (b = 1, B, for (a = -B, B, if (gcd(a, b) != 1 || a == 0, next);
  t = a / b; if (t >= 0 && t <= T18, next);
  f = b*Z^18 - a*Z + a; tested++;
  k = 0; good = 1;
  forprime (p = 19, 2000, if ((b*a*poldisc(f)) % p == 0, next);
    if (!okp(f, p), good = 0; break); k++; if (k >= 25, break));
  if (good, listput(surv, t))));
  print("tested ", tested, " parameters t = a/b, |a|,b <= ", B, "; survivors: ", surv);
}
sieve();
quit;
