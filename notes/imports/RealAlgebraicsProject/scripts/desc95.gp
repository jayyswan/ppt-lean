\\ desc95.gp (session 95): exact checks for Kummer descent and weight orbits.
\\ (1) charpoly of y = theta*e in A = E[theta]/(theta^N - beta) equals charpoly_E(beta*e^N)(x^N), by an independent 30x30 multiplication matrix
\\ (2) along y(s) = y0 + s*theta*y1 + s^2*theta^2*y2 (N = 3) every power sum is a polynomial in s^3
\\ (3) p_N is not identically zero on theta*E (sample) ; (4) Chebyshev descent ; (5) Engine S descent ranks
default(parisize, 10^9);
f = x^10 + x^3 - 3*x - 1;   \\ S_10, r = 2 (sample from S94)
m = 10; N = 3;
beta = Mod(t + 2, subst(f,x,t)); e = Mod(t^2 - t + 3, subst(f,x,t));
\\ multiplication matrix of an element sum_j theta^j a_j (a_j in E) on basis theta^j t^i, i<m, j<N
mulE(a) = matrix(m, m, i, k, polcoeff(lift(a*Mod(t^(k-1), subst(f,x,t))), i-1, t));
mulA(v) = {  \\ v = vector of N elements of E: v[1] + theta v[2] + ... ; theta^N = beta
  my(M = matrix(N*m, N*m));
  for (jj = 0, N-1, for (c = 0, N-1,   \\ theta^jj * v[c+1] applied to block c' -> block (c'+jj)
    my(src = c, dst = (c + jj) % N, a = v[jj+1]);
    if (c + jj >= N, a = a*beta);
    my(B = mulE(a));
    for (i = 1, m, for (k = 1, m, M[dst*m + i, src*m + k] += B[i, k]))));
  M };
MA = mulA([Mod(0,subst(f,x,t)), e, Mod(0,subst(f,x,t))]);
chiA = charpoly(MA, x);
z = beta*e^N; chiz = charpoly(z, x);
print("(1) charpoly(theta*e) == charpoly(beta e^3)(x^3): ", chiA == subst(chiz, x, x^N));
\\ (2) weight orbit
y0 = Mod(t^3 - 2*t + 1, subst(f,x,t)); y1 = Mod(2*t^5 + t - 1, subst(f,x,t)); y2 = Mod(t^7 - 3, subst(f,x,t));
Ms = mulA([y0, s*y1, s^2*y2]);
ok = 1; P = Ms;
for (l = 1, 7, my(tr = trace(P)); my(d = poldegree(tr, s)); for (k = 0, d, if (polcoeff(tr, k, s) != 0 && k % N != 0, ok = 0)); if (l < 7, P = P*Ms));
print("(2) p_l(y(s)) in Q[s^3] for l <= 7: ", ok);
print("    degrees in s of p_1..p_7: ", vector(7, l, poldegree(trace(Ms^l), s)));
\\ (3) p_3 on theta*E at a sample point
print("(3) p_3(theta*e) = ", trace(MA^3), "  (= 3 Tr(beta e^3) = ", 3*trace(beta*e^3), ")");
\\ (4) Chebyshev
okc = 1; for (mm = 1, 30, if (polchebyshev(2*mm) != subst(polchebyshev(mm), x, 2*x^2 - 1), okc = 0));
okd = 1; for (n = 3, 60, if (polcoeff(polchebyshev(n), n-2) != -n*2^(n-3), okd = 0));
print("(4) T_2m = T_m(2x^2-1) for m <= 30: ", okc, "; x^(n-2) coeff of T_n = -n 2^(n-3) != 0 for 3 <= n <= 60: ", okd);
\\ (5) Engine S: F(t) = (1+t^2)^p (A cos p th + B sin p th + C cos q th + D sin q th + E), t = tan(th/2)
engS(p, q) = { my(u = (1 + I*t)^2, w = 1 + t^2, F = vector(5));
  F[1] = real(u^p); F[2] = imag(u^p); F[3] = real(u^q*w^(p-q)); F[4] = imag(u^q*w^(p-q)); F[5] = w^p; F };
res5 = [];
{
for (p = 2, 12, for (q = 1, p-1, my(F = engS(p, q));
  for (NN = 2, 2*p, my(rows = List());
    for (k = 0, 2*p, if (k % NN, listput(rows, vector(5, c, polcoeff(F[c], k, t)))));
    my(M = matrix(#rows, 5, i, j, rows[i][j])); my(kd = 5 - matrank(M));
    if (NN == 2,
      if (kd != 3, res5 = concat(res5, [[p,q,NN,kd]]));
      my(K = matker(M)); if (K[2,] != 0 || K[4,] != 0, res5 = concat(res5, [[p,q,NN,-1]])),
      if (kd != 0, res5 = concat(res5, [[p,q,NN,kd]]))))));
}
print("(5) Engine S: kernel dim 3 = {B = D = 0} for N = 2 and 0 for 3 <= N <= 2p (p <= 12, all q < p); exceptions: ", res5);
\\ (5b) even members descend to fact 7 in degree p: with w = t^2, c = (1 - w)/(1 + w): (1+w)^p (A T_p(c) + C T_q(c) + E)
F = engS(5, 2); p = 5; q = 2;
lhs = A*F[1] + C*F[3] + E*F[5];
rhs = (1 + t^2)^p * (A*subst(polchebyshev(p), x, (1 - t^2)/(1 + t^2)) + C*subst(polchebyshev(q), x, (1 - t^2)/(1 + t^2)) + E);
print("(5b) even Engine S (p,q) = (5,2) member == (1+w)^p (A T_p + C T_q + E)((1-w)/(1+w)), w = t^2: ", lhs == simplify(rhs));
quit
