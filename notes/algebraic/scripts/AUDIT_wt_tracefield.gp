\\ AUDIT_wt_tracefield.gp  (Audit-Witness-Traces.md, audit of Wall-Witness-Traces.md)
\\ Check of proof steps (Theorem T, Cor. T3(b) and the audit's sharpening L = B(tau_0)); not a search.
\\ For fixed f, x in Z[s] (n = 5) with all square roots taken positive (principal branch):
\\   tau_k = sum_i s_i^k sqrt(x_i), k = 0..4,  Phi_k(X) = prod_eps (X - sum_i eps_i s_i^k sqrt(x_i)) in Z[X].
\\ Steps:
\\   1. Phi_k by 1500-digit evaluation and rounding (max distance to Z printed as a sanity check).
\\   2. P0 = irreducible factor of Phi_0 with P0(tau_0) = 0; [Q(tau_0):Q] = deg P0.
\\   3. f irreducible over Q(tau_0) (nffactor)  => m = n, as Cor. T3 requires.
\\   4. For k = 1..4 find r_k in Q[t]/P0 with Phi_k(r_k) = 0 and r_k(tau_0) = tau_k (nfroots + identification).
\\   5. EXACT: Y := sum_k r_k(t) e_k(s) / f'(s) satisfies Y^2 = x(s) in Q[t]/(P0) [s]/(f).
\\ Step 5 does not depend on the rounding in step 1: whatever P0 and r_k are, it proves that x is a square in
\\ L0(s) for the field L0 = Q[t]/(P0) of degree deg P0 over which f stays irreducible. With step 4 it also shows
\\ L = Q(tau_0,...,tau_4) = Q(tau_0) (Theorem T's trace field), [exact] + [numerical identification].
default(realprecision, 1500);
t = varlower("t");

phik(f, xp, k) = {
  my(n = poldegree(f), rr = polroots(f), y, N = 2^n, v, P, err);
  y = vector(n, i, sqrt(subst(xp, x, rr[i])));
  v = vector(N, j, my(e = binary(j - 1 + N)[2..n+1]); sum(i = 1, n, (1 - 2*e[i]) * rr[i]^k * y[i]));
  P = prod(j = 1, N, 'X - v[j]);
  err = vecmax(apply(c -> abs(c - round(real(c))), Vec(P)));
  [apply(c -> round(real(c)), P), err]
};

tracecheck(name, f, xp) = {
  my(n = poldegree(f), rr = polroots(f), y, tau, R, P0, fa, ok, ek, finv, Y, rts, rk, best, fac);
  print("== ", name, ": f = ", f, ", x = ", xp);
  y = vector(n, i, sqrt(subst(xp, x, rr[i])));
  tau = vector(n, k, sum(i = 1, n, rr[i]^(k-1) * y[i]));
  R = phik(f, xp, 0);
  print("  Phi_0: degree ", poldegree(R[1]), ", max rounding distance ", R[2]);
  fa = factor(R[1]);
  print("  Phi_0 factor degrees: ", apply(poldegree, fa[,1]~));
  P0 = 0;
  for (j = 1, #fa[,1], if (abs(subst(fa[j,1], 'X, tau[1])) < 10^(-1000), P0 = fa[j,1]));
  P0 = subst(P0, 'X, t);
  print("  [Q(tau_0):Q] = ", poldegree(P0), "  (P0 irreducible: ", polisirreducible(P0), ")");
  fac = nffactor(P0, f);
  print("  f over Q(tau_0): factor degrees ", apply(poldegree, fac[,1]~), "  => f irreducible: ", #fac[,1] == 1);
  rk = vector(n, k, 0);
  rk[1] = Mod(t, P0);                                            \\ r_0 = tau_0 itself
  for (k = 1, n - 1,
    R = phik(f, xp, k);
    rts = nfroots(P0, subst(R[1], 'X, x));
    best = 0;
    for (j = 1, #rts, if (abs(subst(lift(rts[j]), t, tau[1]) - tau[k+1]) < 10^(-1000), best = rts[j]));
    if (best == 0, print("  tau_", k, " NOT found in Q(tau_0)"); return(0));
    rk[k+1] = best;
    print("  tau_", k, " in Q(tau_0): yes (Phi_", k, " rounding distance ", R[2], ", ", #rts, " roots of Phi_", k, " in Q(tau_0))"));
  \\ exact identity, step 5: e_k from (f(X)-f(s))/(X-s) = sum_k e_k(s) X^k
  ek = vector(n, k, 0); ek[n] = pollead(f);
  forstep (k = n - 1, 1, -1, ek[k] = ek[k+1] * x + polcoef(f, k));
  finv = lift(Mod(f', f)^(-1));
  Y = Mod(sum(k = 1, n, rk[k] * ek[k]) * finv, f);
  ok = (Y^2 == Mod(xp, f));
  print("  EXACT: (sum_k r_k e_k(s)/f'(s))^2 == x(s) in Q(tau_0)[s]/(f): ", ok);
  ok
};

f5 = x^5 - 5*x^3 + 4*x - 1;
g5 = x^5 + 20*x + 16;
tracecheck("S5, sum-zero, N(x) square", f5, (x + 1)^2 + 6);
tracecheck("A5, sum-zero", g5, (x + 3)^2 + 5);
tracecheck("S5, generic (Entry-Steps Ex. 2.3, J_1)", f5, x^2 + 1);
tracecheck("S5, sum-zero, N(x) = disc f nonsquare", f5, f5');
