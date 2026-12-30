\\ Session 117: search the D_K row (Bezier (X,Y) over Q crossing y = x^3) for
\\ totally real nonics h = X^3 - Y with Galois group inside PGammaL(2,8).
\\ X = t^3 + a t + b, Y = c3 t^3 + c2 t^2 + c1 t + c0; a in [-A,A], b in [b0,b1], c in [-C,C]^4.
\\ Filters: cycle types mod primes in PGammaL(2,8) (exact list, cyc117.py), squarefree,
\\ square discriminant, 9 real roots (polsturm), then polgalois.
allowed = Set([[1,1,1,1,1,1,1,1,1],[1,2,2,2,2],[3,3,3],[1,1,7],[9],[1,1,1,3,3],[1,2,6]]);
pr = [11,13,17,19,23,29,31,37];
okmod(h) = {
  my(k = 0);
  for(i = 1, #pr, my(p = pr[i], f, d);
    f = factormod(h, p, 1);
    d = vecsort(f[,1]~);
    if(vecmax(f[,2]) > 1, next);  \\ not squarefree mod p: skip this prime
    if(!setsearch(allowed, d), return(0));
    k++; if(k >= 5, return(1)));
  return(1);
}
run(A, b0, b1, C) = {
  my(t0 = getabstime(), n = 0, nm = 0, hits = List());
  for(a = -A, A, for(b = b0, b1,
    my(X3 = (t^3 + a*t + b)^3);
    forvec(c = vector(4, i, [-C, C]),
      my(h = X3 - (c[1]*t^3 + c[2]*t^2 + c[3]*t + c[4]));
      n++;
      if(!okmod(h), next);
      nm++;
      if(!polisirreducible(h), next);
      my(D = poldisc(h)); if(D == 0 || !issquare(D), next);
      my(r = polsturm(h), g = polgalois(h));
      if(g[1] == 504 || g[1] == 1512 || r == 9, print("cand a=",a," b=",b," c=",c," real=",r," gal=",g));
      if(g[1] == 504 || g[1] == 1512, listput(hits, [a,b,c,r,g])))));
  print("done A=",A," b=[",b0,",",b1,"] C=",C,": ", n, " members, ", nm, " pass mod-p, time ", (getabstime()-t0)\1000, " s");
  hits;
}
