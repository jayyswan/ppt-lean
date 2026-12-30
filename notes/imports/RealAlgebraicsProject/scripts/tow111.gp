\\ tow111.gp (session 111): readout polynomials of offset towers of depth j crossed with a line.
\\ Tower: c(t) base curve; z_0 = A_0 c; z_k = A_k (z_{k-1} + d_k N_{k-1}), N = unit normal; A_j absorbed by the line.
\\ With P_k = A_k ... A_0 and r_k = |P_k c'|:  z_j = P_j c + sum_k d_k W_k J P_{k-1} c' / r_{k-1},  W_k = A_j...A_k.
\\ Readout: E = a X_j + b Y_j + cc = 0; clear the r's and eliminate them (norm), giving F(t).
\\ Functions: towerF (readout polynomial, content removed, and the metrics Q_k), towerG (same without content division), snTest (Dedekind S_n test).
\\ Library file (read by the session-111 scripts, which set default(parisizemax, ...) themselves: setting the stack inside a read() file aborts the read).
J = [0,-1;1,0];
\\ build F. base = [X0, Y0] in t; As = vector of j 2x2 matrices A_0..A_{j-1}; ds = vector of j offsets; L = [a,b,cc]
towerF(base, As, ds, L) = {
  my(j = #ds, cv = base~, cp = deriv(cv, t), P = vector(j), rv = vector(j, k, eval(Str("r", k - 1))), Q = vector(j), G);
  P[1] = As[1]; for(k = 2, j, P[k] = As[k] * P[k - 1]);
  for(k = 1, j, my(v = P[k] * cp); Q[k] = v[1]^2 + v[2]^2);
  my(z = P[j] * cv, pr = prod(k = 1, j, rv[k]));     \\ final plane = plane j-1 (A_j = I absorbed)
  G = (L[1] * z[1] + L[2] * z[2] + L[3]) * pr;
  for(k = 1, j,
    my(W = matid(2)); for(i = k + 1, j, W = As[i] * W);
    my(v = W * J * P[k] * cp);
    G += ds[k] * (L[1] * v[1] + L[2] * v[2]) * pr / rv[k]);
  for(k = 1, j, G = polresultant(G, rv[k]^2 - Q[k], rv[k]));
  G = G / content(G);
  [G, Q];
}
pat(f, p) = my(F = factormod(f, p)[,1]); vecsort(vector(#F, i, poldegree(F[i])));
snTest(f, B = 30000) = {
  if(!polisirreducible(f), return(Str("reducible ", apply(poldegree, factor(f)[,1]~))));
  f = f / content(f); my(n = poldegree(f), d = poldisc(f) * pollead(f), a = 0, b = 0, c = 0);
  forprime(p = 3, B, if(d % p == 0, next);
    my(v = pat(f, p));
    if(!a && #v == 1, a = p);
    if(!b && #v == 2 && v[1] == 1 && v[2] == n - 1, b = p);
    if(!c && #select(x -> x == 2, v) == 1 && #select(x -> x % 2 == 0, v) == 1, c = p);
    if(a && b && c, break));
  if(a && b && c, Str("S_", n, " (Dedekind: n-cycle mod ", a, ", (n-1)-cycle mod ", b, ", transposition-type mod ", c, ")"), Str("INCONCLUSIVE ", [a, b, c]));
}
\\ towerG: same as towerF without the content division (for exact derivatives in a parameter direction)
towerG(base, As, ds, L) = {
  my(j = #ds, cv = base~, cp = deriv(cv, t), P = vector(j), rv = vector(j, k, eval(Str("r", k - 1))), Q = vector(j), G);
  P[1] = As[1]; for(k = 2, j, P[k] = As[k] * P[k - 1]);
  for(k = 1, j, my(v = P[k] * cp); Q[k] = v[1]^2 + v[2]^2);
  my(z = P[j] * cv, pr = prod(k = 1, j, rv[k]));
  G = (L[1] * z[1] + L[2] * z[2] + L[3]) * pr;
  for(k = 1, j,
    my(W = matid(2)); for(i = k + 1, j, W = As[i] * W);
    my(v = W * J * P[k] * cp);
    G += ds[k] * (L[1] * v[1] + L[2] * v[2]) * pr / rv[k]);
  for(k = 1, j, G = polresultant(G, rv[k]^2 - Q[k], rv[k]));
  G;
}
