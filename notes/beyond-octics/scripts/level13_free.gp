\\ Free vanishing of elementary symmetric functions of Gamma_0(13) translates.
\\ Part 1: valence prediction (Level13-landing.md section 2).
\\ Part 2: exact check by power sums of R(t) in K = Q(j)[t]/(G(t) - j t),
\\ t = 13 eta(13tau)^2/eta(tau)^2 (j-map verified in level13_jmap.gp).
ell = 13;
dimM(W) = if(W < 0 || W % 2, 0, if(W % 12 == 2, W\12, W\12 + 1));
maxord(W) = dimM(W) - 1;
\\ orders of the ell+1 translates in units of q: a once, b/ell ell times
sig(a, b, k) = my(v = vecsort(concat([a], vector(ell, i, b/ell)))); sum(i = 1, k, v[i]);
forced(w, a, b) = select(k -> ceil(sig(a, b, k)) > maxord(k*w), [1..ell+1]);
\\ w = 4X + 6Y; minimal elliptic zeros frac(X/3) at each order-3 point, frac(Y/2) at each order-2 point
xy(w) =
{
  if(w == 2, return([-1, 1]));
  for(k = 0, w\6, if((w - 6*k) % 4 == 0, return([(w - 6*k)/4, k])));
}
budget(w) = my(v = xy(w)); 7*w/6 - 2*frac(v[1]/3) - 2*frac(v[2]/2);

{
print("== Part 1: valence prediction, level 13 ==");
forstep(w = 2, 72, 2,
  my(B = budget(w), S = Set(), M);
  for(a = 0, B, for(b = 0, B - a,
     if(a + b == 0, next);
     S = setunion(S, Set([Set(select(k -> k <= 7, forced(w, a, b)))]))));
  M = select(s -> #select(u -> u != s && setintersect(s, u) == s, S) == 0, S);
  printf("w=%2d budget=%2d maximal free sets in 1..7: %s\n", w, B, M);
  if(#select(s -> setsearch(s, 6), S), print("   ** e6 forced at w=", w)));
}

A = x^2+5*x+13; Bq = x^4+7*x^3+20*x^2+19*x+1;
C = x^2+6*x+13; S6 = x^6+10*x^5+46*x^4+108*x^3+122*x^2+38*x-1;
T = A*Bq^3 - j*x;
esym(R, n) =
{
  my(p = vector(n, m, trace(Mod(R, T)^m)), e = vector(n));
  for(k = 1, n, e[k] = (sum(i = 1, k - 1, (-1)^(i-1)*e[k-i]*p[i]) + (-1)^(k-1)*p[k])/k);
  e;
}
\\ R = g/(E4^X E6^Y): order a at the cusp t = 0, order b at t = infinity, extra zeros at t = 37/11
mkR(w, a, b) =
{
  my(v = xy(w), X = v[1], Y = v[2], R, d);
  R = x^a * A^(-floor(X/3)) * C^(-floor(Y/2)) / (Bq^X * S6^Y);
  d = poldegree(denominator(R)) - poldegree(numerator(R)) - b;
  if(d < 0, return(0));
  R * (x - 37/11)^d;
}
{
print("== Part 2: exact check ==");
fails = 0; extra = 0;
forstep(w = 4, 12, 2, my(B = budget(w));
  for(a = 0, 2, for(b = 1, B - a,
    my(R = mkR(w, a, b), e, Z, P, ok);
    if(R == 0, next);
    e = esym(R, 7); Z = select(k -> e[k] == 0, [1..7]);
    P = select(k -> k <= 7, forced(w, a, b));
    ok = (setintersect(Set(Z), Set(P)) == Set(P)); if(!ok, fails++); if(Set(Z) != Set(P), extra++);
    printf("w=%2d a=%d b=%2d  predicted %-16s exact zeros %-16s %s\n", w, a, b, P, Z,
           if(!ok, "CRITERION FAILS", if(Set(Z) == Set(P), "sharp", "extra zeros"))))));
print("criterion failures (predicted zero but nonzero): ", fails, "; cases with extra zeros: ", extra);
}

\\ Control: the same criterion at level 11, weight 2, orders a = b = 1 (Atkin's form
\\ eta(tau)^2 eta(11 tau)^2) must give e_1..e_5, e_7, the support of Level11-sextic (1).
{
ell = 11;
print("== Control: level 11, w = 2, a = b = 1: free set ", forced(2, 1, 1), " (expect [1, 2, 3, 4, 5, 7]) ==");
ell = 13;
}
