\\ Session 117, second D_K search, aimed at the totally real region:
\\ h = X^3 - e*X - (d3 t^3 + d2 t^2 + d1 t + d0), X = t^3 + x2 t^2 + a t + b.
\\ (X^3 - eX has 9 real roots when 0 < e < M^2, M the smaller |local extremum| of X; d small perturbs it.)
read("dk117.gp");
runb(x2, a0, a1, b0, b1, E, Dl) = {
  my(t0 = getabstime(), n = 0, ntr = 0, nm = 0, hits = List());
  for(a = a0, a1, for(b = b0, b1, my(X = t^3 + x2*t^2 + a*t + b, X3 = X^3);
    for(e = 1, E, my(H0 = X3 - e*X);
      forvec(d = vector(4, i, [-Dl, Dl]),
        my(h = H0 - (d[1]*t^3 + d[2]*t^2 + d[3]*t + d[4])); n++;
        if(!okmod(h), next); nm++;
        if(!polisirreducible(h), next);
        my(D = poldisc(h)); if(D == 0 || !issquare(D), next);
        my(r = polsturm(h), g = polgalois(h));
        if(g[1] == 504 || g[1] == 1512 || r == 9, print("cand x2=",x2," a=",a," b=",b," e=",e," d=",d," real=",r," gal=",g));
        if(g[1] == 504 || g[1] == 1512, listput(hits, [x2,a,b,e,d,r,g]))))));
  print("done x2=",x2," a=[",a0,",",a1,"] b=[",b0,",",b1,"] e<=",E," |d|<=",Dl,": ", n, " members, ", nm, " pass mod-p, time ", (getabstime()-t0)\1000, " s");
  hits;
}
\\ count of totally real members on a random 1/50 sample of the same box (calibration)
trcount(x2, a0, a1, b0, b1, E, Dl) = {
  my(n = 0, tr = 0);
  for(a = a0, a1, for(b = b0, b1, my(X = t^3 + x2*t^2 + a*t + b, X3 = X^3);
    for(e = 1, E, my(H0 = X3 - e*X);
      forvec(d = vector(4, i, [-Dl, Dl]), if(random(50) > 0, next);
        my(h = H0 - (d[1]*t^3 + d[2]*t^2 + d[3]*t + d[4])); n++;
        if(poldisc(h) != 0 && polsturm(h) == 9, tr++)))));
  print("calibration x2=",x2,": sampled ", n, ", totally real ", tr);
}
