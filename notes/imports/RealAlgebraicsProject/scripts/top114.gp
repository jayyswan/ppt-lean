\\ top114.gp (session 114): real topology of j_ns on X_ns^+(11)(R), CM check, seed points.
\\ Model E: Y^2 + 11Y = X^3 + 11X^2 + 33X (121b1 shifted); j_ns = h/den from jlib114.gp.
default(parisizemax, 2*10^9);
read("jlib114.gp");
E = ellinit([0,11,11,33,0]);
print("E j-invariant: ", E.j, "   disc: ", factor(E.disc), "  conductor: ", ellglobalred(E)[1]);
print("CM by -11 (j = -2^15): ", E.j == -2^15);
print("[p, a_p, (-11/p)]: ", vector(16, k, my(p = prime(k)); [p, ellap(E, p), kronecker(-11, p)]));
jf = h/den;
\\ derivative of j along the curve w.r.t. the invariant differential omega = dX/(2Y+11)
dj = deriv(jf, X)*(2*Y + 11) + deriv(jf, Y)*(3*X^2 + 22*X + 33);
\\ the real points over a real j0 and the signs of dj/omega there (orientation by omega)
realpts(j0) = {
  my(r = fib(j0), rr = polroots(r), out = List());
  for(k = 1, #rr, if(abs(imag(rr[k])) < 1e-15 * (1 + abs(rr[k])),
    my(xr = real(rr[k]), ys = polroots(Y^2 + 11*Y - (xr^3 + 11*xr^2 + 33*xr)), best = 0, bv = 1e300);
    for(s = 1, 2, my(yv = ys[s], v = abs(subst(subst(jf, X, xr), Y, yv) - j0)); if(v < bv, bv = v; best = yv));
    if(abs(imag(best)) < 1e-12, my(yr = real(best)); listput(out, [xr, yr, sign(subst(subst(dj, X, xr), Y, yr))]))));
  Vec(out);
}
{
  degs = List();
  foreach([-10^6, -5000, -1, 1/3, 1000, 1729, 2000, 10^5, 10^7], j0,
    my(pts = realpts(j0)); listput(degs, [j0, #pts, sum(i = 1, #pts, pts[i][3])]));
  print("[j0, #real points, sum of local degrees]: ", Vec(degs));
}
cu = polroots(polresultant(Y^2 + 11*Y - (X^3 + 11*X^2 + 33*X), X*Y - 11, Y)); print("cusp X: ", apply(real, cu), " max imag ", vecmax(apply(z -> abs(imag(z)), cu)));
g0 = if(ellisoncurve(E, [5/4 + 4, 7/8 + 5]), [5/4 + 4, 7/8 + 5], [5/4 - 4, 7/8 - 5]);
print("generator on this model: ", g0, "  order (0 = infinite): ", ellorder(E, g0));
jn(P) = if(#P == 1, "oo", my(d = P[1]*P[2] - 11); if(d == 0, "cusp", subst(subst(h, X, P[1]), Y, P[2]) / d^11));
{
  for(k = 1, 4, my(P = ellmul(E, g0, k), jv = jn(P));
    print("k = ", k, ": j = ", jv);
    if(type(jv) == "t_FRAC" || type(jv) == "t_INT",
      my(Ph = subst(subst(polmodular(11), x, X), y, jv), Ph2 = Ph/content(Ph), bad = 0, tot = 0);
      forprime(p = 13, 400, if(pollead(Ph2) % p == 0 || poldisc(Ph2) % p == 0, next); tot++;
        my(t = apply(poldegree, factormod(Ph2, p)[,1]~)); if(vecmax(t) == 11 || vecmax(t) == 5 || vecmax(t) == 10, bad++));
      print("     Phi_11(X,j): rational roots ", #nfroots(, Ph2), "; primes with 5/10/11-cycles (0 expected for image in N_ns): ", bad, " of ", tot)));
}
quit;
