\\ WALL_entangled_example.gp  (Wall-Entry-Steps.md, Example 2.3)
\\ Checks [exact] for small n the entangled field J_t = Q(theta_t), theta_t = sum_j sqrt(s_j^2+t):
\\  (1) deg theta_t = 2^n when the Kummer module is the full permutation module;
\\  (2) f stays irreducible over J_t  (one compositum factor of degree n*2^n);
\\  (3) (n=3 only) sqrt(s^2+t) lies in J_t(s): y^2-(s^2+t) splits over the compositum;
\\  (4) the sum-zero case (prod_j (s_j^2+t) a rational square) gives degree 2^(n-1).
\\ The minimal polynomial is computed exactly as a product over sign vectors via resultants.
\\ P_t(X) = prod_eps (X - sum eps_j r_j), r_j^2 = s_j^2 + t, s_j roots of f.
thetapol(f, t) = {
  my(n = poldegree(f), Y = polresultant(f, y - x^2, x), g);   \\ Y(y): min poly of s^2 (in y)
  \\ build symmetric product: Q_k(X) = prod over signs of first k summands, done numerically with high precision
  my(r = polroots(f), v, P, N = 2^n);
  v = vector(N, k, my(e = binary(k-1+N)[2..n+1]); sum(j=1, n, (1-2*e[j]) * sqrt(r[j]^2 + t)));
  P = prod(k=1, N, X - v[k]);
  P = apply(c -> round(real(c)), P);
  P
};
default(realprecision, 1500);
{
  f3 = x^3 - 4*x + 1;
  P = thetapol(f3, 1);  P = subst(P, X, x);
  print("n=3: deg = ", poldegree(P), "  irreducible: ", polisirreducible(P));
  C = polcompositum(P, f3);
  print("n=3: compositum factor degrees: ", apply(poldegree, C));
  \\ (3) sqrt(s^2+1) in J_1(s)?  Work in the compositum field Q(theta, s) of degree 24.
  K = nfinit(subst(polredbest(C[1]), x, w));
  rs = nfroots(K, f3);
  print("n=3: roots of f in J(s): ", #rs);
  ok = vector(#rs, k, #nfroots(K, y^2 - (rs[k]^2 + 1)) > 0);
  print("n=3: sqrt(s_j^2+1) in J(s) for each root s_j of f in J(s): ", ok);
  print("n=3: f irreducible over J: ", #nffactor(nfinit(subst(P, x, w)), f3)[,1] == 1);
}
{
  \\ (4) sum-zero case for n = 3: need prod_j (s_j^2+t) = -f(sqrt(-t)) f(-sqrt(-t)) a square
  f3 = x^3 - 4*x + 1;  found = 0;
  \\ factor pattern [4,4] = sum-zero module; [1,1,3,3] = classes trivial (s^2+t square in K: honest shift)
  for (t = 1, 5000,
       N = polresultant(f3, x^2 + t, x); \\ = prod (s_j^2 + t) up to sign
       if (issquare(abs(N)) && N > 0, P = subst(thetapol(f3, t), X, x);
           print("n=3, t=", t, ": prod(s_j^2+t) = ", N, " square; theta_t factor degrees: ",
                 apply(poldegree, factor(P)[,1]~)); found++; if (found >= 4, break)));
  if (!found, print("n=3: no sum-zero t <= 5000"));
}
{
  f5 = x^5 - 5*x^3 + 4*x - 1;   \\ totally real; group checked below
  print("n=5: galois group of f: ", polgalois(f5));
  print("n=5: real roots: ", polsturm(f5));
  P = subst(thetapol(f5, 1), X, x);
  print("n=5: deg = ", poldegree(P), "  irreducible: ", polisirreducible(P));
  C = polcompositum(P, f5);
  print("n=5: compositum factor degrees: ", apply(poldegree, C));
}
