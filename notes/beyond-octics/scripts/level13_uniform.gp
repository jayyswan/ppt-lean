\\ Uniform landing test (Level13-landing.md section 3): equations e_1 = ... = e_7 = 0 on the
\\ whole space M_w(Gamma_0(13)), written as R = g/(E4^X E6^Y) = sum c_i x^i / Den.
\\ e_k(R) is h/(E4^{kX} E6^{kY}) with h in M_{kw}(SL2Z), so it vanishes identically iff it
\\ vanishes at dim M_{kw} distinct j; we use dim + 2 sample values. Output: equations mod p.
A = x^2+5*x+13; Bq = x^4+7*x^3+20*x^2+19*x+1;
C = x^2+6*x+13; S6 = x^6+10*x^5+46*x^4+108*x^3+122*x^2+38*x-1;
G = A*Bq^3;
dimM(W) = if(W % 12 == 2, W\12, W\12 + 1);
xy(w) = for(k = 0, w\6, if((w - 6*k) % 4 == 0, return([(w - 6*k)/4, k])));
esym(y, n) =
{
  my(p = vector(n, m, trace(y^m)), e = vector(n));
  for(k = 1, n, e[k] = (sum(i = 1, k - 1, (-1)^(i-1)*e[k-i]*p[i]) + (-1)^(k-1)*p[k])/k);
  e;
}
eqs(w, pr, kmax) =
{
  my(v = xy(w), X = v[1], Y = v[2], Den, D, cv, out = List(), js = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]);
  Den = A^(X\3) * C^(Y\2) * Bq^X * S6^Y; D = poldegree(Den);
  cv = vector(D + 1, i, eval(Str("c", i - 1)));
  for(s = 1, dimM(kmax*w) + 2,
    my(T = G - js[s]*x, y, e);
    if(poldegree(gcd(T, T')) > 0, error("non-squarefree sample"));
    y = Mod(sum(i = 0, D, cv[i+1]*x^i) * Mod(1, T) / Mod(Den, T), T);
    e = esym(y, kmax);
    for(k = 1, kmax, if(s <= dimM(k*w) + 2, listput(out, e[k] * Mod(1, pr)))));
  [Vec(out), cv];
}

\\ Restrict to the kernel of the linear equations (e_1) and write every other equation
\\ as a list of [exponent vector, coefficient mod pr] in the kernel coordinates u_1..u_r.
monos(f, vars) =
{
  if(#vars == 0, return([[[], f]]));
  my(v = vars[1], rest = vars[2..#vars], out = List(), d = poldegree(f, v));
  for(i = 0, max(d, 0), my(cf = polcoef(f, i, v));
    if(cf != 0, foreach(monos(cf, rest), m, listput(out, [concat([i], m[1]), m[2]]))));
  Vec(out);
}
exporteqs(w, pr, kmax, fname) =
{
  my(r = eqs(w, pr, kmax), E = r[1], cv = r[2], L = [], K, uv, sub, others = List());
  foreach(E, f, my(fl = lift(f)); if(fl != 0 && poldegree(fl, cv[1]) <= 1 && totdeg(fl, cv) == 1,
     L = concat(L, [vector(#cv, i, polcoef(fl, 1, cv[i]))]), listput(others, fl)));
  K = matker(matrix(#L, #cv, a, b, Mod(L[a][b], pr)));
  uv = vector(#K, i, eval(Str("u", i)));
  sub = vector(#cv, i, sum(k = 1, #K, lift(K[i, k]) * uv[k]));
  write(fname, "p=", pr, ";w=", w, ";nvars=", #K, ";linear=", #L, ";");
  foreach(others, f, my(g = substvec(f, cv, sub) * Mod(1, pr), ms);
    g = lift(g); if(g == 0, next);
    ms = monos(g, uv); write(fname, ms));
}
totdeg(f, vars) = my(g = substvec(f, vars, vector(#vars, i, 'zz*vars[i]))); poldegree(g, 'zz);
