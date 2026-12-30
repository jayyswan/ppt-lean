\\ exc95.gp (session 95): Engine S (p,q) members lying in P[t^N] for N >= 3.
\\ For each (p, q, N): kernel of the linear conditions "coefficient of t^k = 0 for N not dividing k" on (A,B,C,D,E).
engS(p, q) = { my(u = (1 + I*t)^2, w = 1 + t^2, F = vector(5));
  F[1] = real(u^p); F[2] = imag(u^p); F[3] = real(u^q*w^(p-q)); F[4] = imag(u^q*w^(p-q)); F[5] = w^p; F };
kern(p, q, NN) = { my(F = engS(p, q), rows = List());
  for (k = 0, 2*p, if (k % NN, listput(rows, vector(5, c, polcoeff(F[c], k, t)))));
  matker(matrix(#rows, 5, i, j, rows[i][j])) };
member(p, q, v) = { my(F = engS(p, q)); sum(c = 1, 5, v[c]*F[c]) };
{
my(big = List(), cnt = 0);
for (p = 2, 30, for (q = 1, p-1, for (NN = 3, 2*p,
  my(K = kern(p, q, NN));
  if (#K,
    cnt++;
    my(G = member(p, q, K[,1]));
    if (#K >= 2 || poldegree(G, t)/NN > 8, listput(big, [p, q, NN, #K, poldegree(G, t)/NN]));
    if (p <= 8, print([p, q, NN], " ker dim ", #K, " basis ", vector(#K, j, K[,j]~), " member ", G))))));
print("total (p,q,N) with nonzero kernel, p <= 30: ", cnt);
print("with kernel dim >= 2 or descended degree > 8 [p,q,N,dim,deg]: ", Vec(big));
}
quit
