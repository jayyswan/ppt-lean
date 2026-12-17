\\ trace-zero LLL basis of O_K for a totally real field
\p 80
setupfield(f, fn) = {
  my(K = nfinit(f), B = K.zk, n = poldegree(f), T, L0, G, U, Bz, E, rts);
  T = vector(n, j, nfelttrace(K, B[j]));
  L0 = matkerint(Mat(T));
  Bz = vector(n-1, j, sum(i=1, n, L0[i,j]*B[i]));
  G = matrix(n-1, n-1, i, j, nfelttrace(K, nfeltmul(K, Bz[i], Bz[j])));
  U = qflllgram(G);
  Bz = vector(n-1, j, sum(i=1, n-1, U[i,j]*Bz[i]));
  G = matrix(n-1, n-1, i, j, nfelttrace(K, nfeltmul(K, Bz[i], Bz[j])));
  rts = polroots(f);
  E = matrix(n, n-1, i, j, real(subst(lift(Bz[j]), x, rts[i])));
  write(fn, "n=", n); write(fn, "covol=", sqrt(matdet(G)));
  write(fn, "gram=", G); write(fn, "emb=", E);
  write(fn, "basis=", apply(lift,Bz)); write(fn, "pol=", f);
};
