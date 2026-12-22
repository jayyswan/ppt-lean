\\ WALL_witness_traces.gp  (Wall-Witness-Traces.md)
\\ Checks of steps in the written proofs; no search for a field or degree as a result.
\\  (A) Theorem T, both directions, on an entangled example (n=5, Example 2.3 field J_1):
\\      y1 = sqrt(s1^2+1) is recovered from the twisted traces tau_k = sum_i s_i^k y_i by the
\\      trace-dual basis of Q(s1)/Q, and the tau_k are fixed by Gal(-/J_1)  [numerical, 300 digits].
\\  (B) Theorem T, orbit version (group drop): E = Q(s1+s2) for the same quintic, O = {1,2};
\\      the minimal witness field L = E(y1+y2, s1*y1+s2*y2) recovers y1 via the dual basis of E(s1)/E,
\\      and [Q(y1+y2):Q] = 40 = binom(5,2)*4  [exact degree; numerical recovery].
\\  (C) Cor. T3 degree bound in the sum-zero (Z-type) case for n=5: a rational t with
\\      prod(s_i^2+t) a nonzero rational square, not honest, should give theta-factor degrees [16,16]  [exact].
default(realprecision, 300);
f5 = x^5 - 5*x^3 + 4*x - 1;
r = polroots(f5); r = real(r);
\\ ---------- (A)
{
  my(n = 5, y = vector(n, i, sqrt(r[i]^2 + 1)), tau, M, ystar, err);
  tau = vector(n, k, sum(i = 1, n, r[i]^(k-1) * y[i]));       \\ tau_k, k = 0..4 (one sign vector: all +)
  \\ trace-dual basis: solve sum_k tau_k * d_k(s_i) = y_i, where d_k are dual to s^k w.r.t. Tr_{K/Q}.
  \\ Equivalent check: the Vandermonde system V^T c = tau has solution c_i = y_i (c = values at the roots).
  M = matrix(n, n, k, i, r[i]^(k-1));
  ystar = matsolve(M, tau~);
  err = vecmax(vector(n, i, abs(ystar[i] - y[i])));
  print("(A) n=5, t=1: max |recovered y_i - y_i| = ", err);
  \\ dual basis in Q(s): d(T) = sum_k tau_k * e_k(T)/f'(T) with f(X)/(X-T) = sum_k e_k(T) X^k
  my(q, val);
  q = (f5 - subst(f5, x, 'T)) / (x - 'T);                    \\ = sum_k e_k(T) x^k
  val = vector(n, i, sum(k = 0, n-1, tau[k+1] * subst(polcoef(q, k, x), 'T, r[i])) / subst(f5', x, r[i]));
  print("(A) dual-basis formula y(s_i) = sum_k tau_k e_k(s_i)/f'(s_i): max error = ",
        vecmax(vector(n, i, abs(val[i] - y[i]))));
}
\\ ---------- (B)
{
  my(y = vector(5, i, sqrt(r[i]^2 + 1)), t0, t1, s1 = r[1], s2 = r[2], a, b, rec, P, v, N);
  t0 = y[1] + y[2];  t1 = s1*y[1] + s2*y[2];
  \\ in E(s1)/E with f_O = X^2 - (s1+s2) X + s1 s2: dual basis of {1, s1} is {-s2/(s1-s2), 1/(s1-s2)}
  rec = t0 * (-s2/(s1 - s2)) + t1 * (1/(s1 - s2));
  print("(B) orbit {1,2}: |recovered y1 - y1| = ", abs(rec - y[1]));
  \\ exact degree of y1+y2 over Q: product over the 40 values  +-y_i +- y_j  (i<j)
  v = [];
  for (i = 1, 5, for (j = i+1, 5, foreach([[1,1],[1,-1],[-1,1],[-1,-1]], e, v = concat(v, e[1]*y[i] + e[2]*y[j]))));
  P = prod(k = 1, #v, x - v[k]);  P = apply(c -> round(real(c)), P);
  print("(B) min poly of y1+y2: degree ", poldegree(P), ", irreducible over Q: ", polisirreducible(P));
}
\\ ---------- (C)
\\ Forms Q = (T-p)^2 + rho with integer p, rho > 0 (f monic integral, so theta is an algebraic integer).
thetapolQ(f, p, rho) = {
  my(n = poldegree(f), rr = real(polroots(f)), N = 2^n, v, P);
  v = vector(N, k, my(e = binary(k-1+N)[2..n+1]); sum(j=1, n, (1-2*e[j]) * sqrt((rr[j]-p)^2 + rho)));
  P = prod(k = 1, N, x - v[k]);  apply(c -> round(real(c)), P)
};
{
  my(found = 0, Nm, P, fp);
  for (p = -6, 6, for (rho = 1, 3000,
     fp = subst(f5, x, x + p);                         \\ roots s_i - p
     Nm = polresultant(fp, x^2 + rho, x);              \\ = prod((s_i-p)^2 + rho) > 0
     if (issquare(Nm),
        P = thetapolQ(f5, p, rho);
        print("(C) Q=(T-(", p, "))^2+", rho, ": prod Q(s_i) = ", Nm, " (square); theta factor degrees: ",
              apply(poldegree, factor(P)[,1]~));
        found++; if (found >= 3, break(2)))));
  if (!found, print("(C) no sum-zero form with |p|<=6, rho<=3000"));
}
\\ ---------- (D) exact confirmation of the honest form found in (C) (factor pattern [1,1,5,5,10,10]):
\\ is T^2-2T+5 = (T-1)^2+4 a square in K = Q(s)?  (Theorem T with E = F: honest iff some signed sum is in F.)
{
  my(K = nfinit(subst(f5, x, w)), fa);
  fa = nffactor(K, y^2 - (w^2 - 2*w + 5));
  print("(D) y^2 - (s^2-2s+5) over Q(s): factor degrees ", apply(poldegree, fa[,1]~), "; root: ", lift(fa[1,1]));
}
\\ ---------- (E) the honest form of (D) as a signed distance sum (Remark 4.1): z = 2s^4-8s^2-s+3 has z^2 = (s-1)^2+4;
\\ the signed sum  sum_i sign(z_i) * |(1,2)-(s_i,0)|  equals Tr(z) = 3.
{
  my(z = vector(5, i, 2*r[i]^4 - 8*r[i]^2 - r[i] + 3), d = vector(5, i, sqrt((r[i]-1)^2 + 4)));
  print("(E) |z_i| - dist_i: ", vecmax(vector(5, i, abs(abs(z[i]) - d[i]))), "; signs ", vector(5, i, sign(z[i])),
        "; signed distance sum = ", round(sum(i = 1, 5, sign(z[i]) * d[i]), &e), " (rounding error exponent ", e, ")");
}
