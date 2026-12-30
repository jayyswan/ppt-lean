\\ norm111.gp (session 111): metric normal form of a line readout of a depth-j tower.
\\ Claim: E = c + l'.c(t) + sum_k delta_k l'.G_k^{-1} J c'(t) / sqrt(c'^T G_k c'), with G_k = P_k^T P_k, l' = l P_{j-1},
\\ delta_k = d_k det(P_{k-1}) (order of layers irrelevant). Check: the norm polynomial equals towerF's, exactly.
default(parisizemax, 2*10^9);
read("tow111.gp");
rq() = (random(41) - 20) / (random(9) + 1);
rnz() = my(x = 0); while(x == 0, x = rq()); x;
rmat() = my(M); until(matdet(M) != 0, M = matrix(2, 2, i, j, rq())); M;
normalF(base, Gs, dl, lp, c) = {
  my(j = #Gs, cv = base~, cp = deriv(cv, t), rv = vector(j, k, eval(Str("r", k - 1))), pr = prod(k = 1, j, rv[k]));
  my(G = (c + lp * cv) * pr);
  for(k = 1, j, G += dl[k] * (lp * Gs[k]^-1 * J * cp) * pr / rv[k]);
  for(k = 1, j, G = polresultant(G, rv[k]^2 - cp~ * Gs[k] * cp, rv[k]));
  G / content(G);
}
{
setrand(5);
foreach([[[t, t^2], 2], [[t, t^2], 3], [[t^3 - t/2 + 1/3, 2*t^3 + t^2 - 3/5*t + 1/4], 2]], run,
  my(base = run[1], j = run[2], As = vector(j, k, rmat()), ds = vector(j, k, rnz()), L = [rq(), rq(), rq()]);
  my(F1 = towerF(base, As, ds, L)[1], P = vector(j)); P[1] = As[1]; for(k = 2, j, P[k] = As[k] * P[k - 1]);
  my(Gs = vector(j, k, P[k]~ * P[k]), dl = vector(j, k, ds[k] * matdet(P[k])), lp = [L[1], L[2]] * P[j]);
  my(F2 = normalF(base, Gs, dl, lp, L[3]));
  \\ permuted layer order
  my(pm = vector(j, k, j + 1 - k), F3 = normalF(base, vecextract(Gs, pm), vecextract(dl, pm), lp, L[3]));
  print("base deg ", poldegree(base[1]), " depth ", j, ": tower = normal form: ", F1 == F2 || F1 == -F2, "; reversed layer order gives the same F: ", F2 == F3 || F2 == -F3));
}
quit
