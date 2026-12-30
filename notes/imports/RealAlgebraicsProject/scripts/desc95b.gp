\\ desc95b.gp (session 95): Kummer descent of fact 7 and of the power x conic rows.
\\ (a) members of T_n + a T_q + c lying in P[x^N], N >= 3: kernel of the linear conditions on (1, a, c)
{
my(hits = List());
for (n = 3, 40, for (q = 1, n-1, for (NN = 3, n,
  my(T = [polchebyshev(n), polchebyshev(q), 1], rows = List());
  for (k = 0, n, if (k % NN, listput(rows, vector(3, c, polcoeff(T[c], k)))));
  my(K = matker(matrix(#rows, 3, i, j, rows[i][j])));
  for (j = 1, #K, if (K[1, j] != 0, listput(hits, [n, q, NN, #K]))))));
print("(a) fact 7, 3 <= n <= 40: (n,q,N) with a member T_n + aT_q + c in P[x^N]: ", Vec(hits));
}
\\ (b) power x conic rows, support S = {0,q,p,2q,p+q,2p}: S cap NZ, divided by N, is contained in some row support
{
my(bad = List(), tot = 0);
for (p = 2, 40, for (q = 1, p-1, for (NN = 2, 2*p,
  my(S = Set([0, q, p, 2*q, p+q, 2*p]), SN = List());
  for (i = 1, #S, if (S[i] % NN == 0, listput(SN, S[i] / NN)));
  SN = Set(SN); if (#SN <= 1, next);
  tot++;
  my(D = vecmax(SN), ok = 0);
  if (#SN <= 2, ok = 1);   \\ binomial: radical
  for (pp = 1, D, for (qq = 1, pp, if (!ok && setminus(SN, Set([0, qq, pp, 2*qq, pp+qq, 2*pp])) == [], ok = 1)));
  if (!ok, listput(bad, [p, q, NN, SN])))));
print("(b) power x conic rows, p <= 40: ", tot, " nontrivial descents; not contained in a row support: ", Vec(bad));
}
\\ (c) every exception in (b) has the form {0, a, (a+b)/2, b} with a < b both odd (descended tetranomials, odd degree b)
{
my(nb = 0, off = List(), degs = Set());
for (p = 2, 40, for (q = 1, p-1, for (NN = 2, 2*p,
  my(S = Set([0, q, p, 2*q, p+q, 2*p]), SN = List());
  for (i = 1, #S, if (S[i] % NN == 0, listput(SN, S[i] / NN)));
  SN = Set(SN); if (#SN <= 2, next);
  my(D = vecmax(SN), ok = 0);
  for (pp = 1, D, for (qq = 1, pp, if (!ok && setminus(SN, Set([0, qq, pp, 2*qq, pp+qq, 2*pp])) == [], ok = 1)));
  if (!ok, nb++; degs = setunion(degs, [D]);
    if (!(#SN == 4 && SN[2] % 2 == 1 && SN[4] % 2 == 1 && SN[3] == (SN[2] + SN[4])/2), listput(off, [p, q, NN, SN]))))));
print("(c) exceptions: ", nb, "; not of tetranomial form {0,a,(a+b)/2,b}, a,b odd: ", Vec(off), "; degrees occurring: ", degs);
}
quit
