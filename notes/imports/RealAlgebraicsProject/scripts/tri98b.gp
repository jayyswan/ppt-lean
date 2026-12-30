\\ Session 98: every trinomial x^n + ax + b over Q (ab != 0) is a rescaling of y^n + s*y + s, s = a^n/b^(n-1).
\\ Square discriminant: n = 9: s = (w^2 - 3^18)/2^24; n = 11: s = -(w^2 + 11^11)/10^10, w in Q.
\\ Scan w = m/k, |m| <= M, 1 <= k <= K, gcd(m,k) = 1; Galois group by polgalois. Usage: gp -q tri98b.gp
default(parisize, 2*10^8);
integ(n, s) = my(N = numerator(s), D = denominator(s)); x^n + N*D^(n-2)*x + N*D^(n-1);
scan(n, M, K) = {
  my(T = Map(), tot = 0, red = 0);
  for(k = 1, K, for(m = -M, M, if(gcd(m, k) != 1, next);
    my(w = m/k, s = if(n == 9, (w^2 - 3^18)/2^24, -(w^2 + 11^11)/10^10));
    if(s == 0, next);
    my(f = integ(n, s));
    if(!polisirreducible(f), red++; next);
    tot++;
    my(G = polgalois(f), r = polsturm(f), key = Str(G[4], " r=", r));
    if(mapisdefined(T, key, &v), mapput(T, key, v + 1),
       mapput(T, key, 1); print("  first ", key, ": w = ", w, ", s = ", s))));
  print("n = ", n, ", |m| <= ", M, ", k <= ", K, ": irreducible ", tot, ", reducible ", red);
  print("  tally: ", Mat(T));
};
scan(9, 400, 40);
quit
