\\ Session 105: search fact-7 members T_9 + a T_q + c over Q (small height) for Galois group inside PGammaL(2,8).
\\ Filter: Frobenius cycle types mod primes must be PGammaL(2,8) types; survivors -> polgalois.
allowed = Set([[1,1,1,1,1,1,1,1,1],[1,1,1,3,3],[1,2,2,2,2],[1,2,6],[1,1,7],[3,3,3],[9]]);
pr = primes([11,400]);
ok(f) = {
  my(den = denominator(content(f)), g = f*den, nt = 0);
  for(i=1,#pr, my(p=pr[i]);
    if(den % p == 0, next);
    my(gp = g*Mod(1,p));
    if(poldegree(gp)<9 || poldisc(gp)==0, next);
    my(F = factormod(g,p)[,1], t = vecsort(apply(poldegree,F~)));
    if(!setsearch(allowed,t), return(0));
    nt++);
  nt >= 25;
}
T9 = polchebyshev(9);
hits = List(); cnt = 0;
{
for(D=1,DMAX,
  for(n1=-3*D,3*D, if(n1==0, next);
    for(n2=-3*D,3*D,
      a = n1/D; c = n2/D;
      if(denominator(a)!=D && denominator(c)!=D, next);
      foreach([1,2,4,5,7,8], q,
        f = T9 + a*polchebyshev(q) + c; cnt++;
        if(ok(f),
          if(polisirreducible(f), G = polgalois(f); listput(hits,[q,a,c,G]); print([q,a,c,G,polsturm(f)])))))));
print("tested ", cnt, " hits ", #hits);
}
