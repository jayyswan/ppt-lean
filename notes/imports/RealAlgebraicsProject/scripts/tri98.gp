\\ Session 98: trinomials x^n + a x + b over Q with square discriminant (n = 9, 11),
\\ then Galois group by polgalois (pari-galdata). Usage: gp -q tri98.gp
default(parisize, 10^8);
chk(n) = { my(f = x^n + 3*x + 5, F = (-1)^(n*(n-1)/2)*(n^n*5^(n-1) + (-1)^(n-1)*(n-1)^(n-1)*3^n)); if(poldisc(f) != F, error("disc formula")); };
chk(9); chk(11);
print("sanity x^7-7x+3: ", polgalois(x^7-7*x+3)[4], "  real roots ", polsturm(x^7-7*x+3));
run(n, A, B) = {
  my(cnt = 0, hits = List(), s = (-1)^(n*(n-1)/2), nn = n^n, mm = (n-1)^(n-1), sg = (-1)^(n-1));
  for(a = -A, A, if(a == 0, next);
    my(an = mm*a^n*sg);
    for(b = 1, B,
      my(D = s*(nn*b^(n-1) + an));
      if(D > 0 && issquare(D),
        my(f = x^n + a*x + b);
        if(polisirreducible(f), cnt++; listput(hits, [a, b])))));
  print("n = ", n, ": irreducible square-disc trinomials in box a in [-", A, ",", A, "], b in [1,", B, "]: ", cnt);
  my(T = Map());
  for(i = 1, #hits, my(a = hits[i][1], b = hits[i][2], f = x^n + a*x + b, G = polgalois(f), r = polsturm(f));
    my(key = Str(G[4], " r=", r));
    if(mapisdefined(T, key, &v), mapput(T, key, v + 1), mapput(T, key, 1); print("  first ", key, ": x^", n, " + (", a, ")x + (", b, ")")));
  print("  tally: ", Mat(T));
};
run(9, 1500, 1500);
run(11, 1500, 1500);
quit
