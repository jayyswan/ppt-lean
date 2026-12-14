\\ Lead A (IDEAS.md): fixed-coefficient sparse auxiliaries F(t, t^N), S_n forced by three primes.
\\ Run:  gp -q < A_sparse_aux.gp > A_sparse_aux_out.txt
\\ Backend: PARI/GP 2.17.3 (exact integer / mod-p / p-adic Newton polygons; polgalois with galdata).
\\ Note: newtonpoly(f,p) returns one slope per root, i.e. the p-adic valuations of the roots
\\ (with sign convention: entry = -(slope of segment) = valuation of the corresponding roots).

default(parisizemax, 2000000000)

\\ ---------- the three local certificates ----------

\\ (P1) a root valuation with prime denominator q, n/2 < q <= n-3. Returns q or 0.
cyc(f, p) = {
  my(n = poldegree(f), v = newtonpoly(f, p), q);
  for (i = 1, #v,
    q = denominator(v[i]);
    if (isprime(q) && 2*q > n && q <= n - 3, return(q)));
  0;
}

\\ (P2) Eisenstein at p (monic f): every non-leading coefficient divisible by p, constant exactly once.
eis(f, p) = {
  my(n = poldegree(f));
  if (polcoeff(f, n) % p == 0, return(0));
  for (k = 0, n - 1, if (polcoeff(f, k) % p, return(0)));
  valuation(polcoeff(f, 0), p) == 1;
}

\\ (P3) transposition at p: exactly two roots of positive valuation, both with denominator 2,
\\ and the reduction of the unit-root part is squarefree (so that part is unramified).
tra(f, p) = {
  my(v = newtonpoly(f, p), pos = [], fb, h);
  for (i = 1, #v, if (v[i] > 0, pos = concat(pos, v[i])));
  if (#pos != 2 || denominator(pos[1]) != 2 || denominator(pos[2]) != 2, return(0));
  fb = lift(Mod(1, p) * f);
  if (valuation(fb, t) != 2, return(0));
  h = fb / t^2;
  poldegree(lift(gcd(Mod(1, p) * h, Mod(1, p) * deriv(h)))) == 0;
}

\\ Full certificate: returns [q, eisenstein?, transposition?]; S_n follows when all hold.
cert(f, p1, p2, p3) = [cyc(f, p1), eis(f, p2), tra(f, p3)];

\\ ---------- independent Frobenius (Dedekind) cross-check ----------
\\ Search unramified primes for (a) a cycle type with a prime part l, n/2 < l <= n-3, and
\\ (b) a cycle type with exactly one even part, equal to 2. With irreducibility these give S_n.
frob(f, B) = {
  my(n = poldegree(f), D = poldisc(f), fa, d, pa = 0, pb = 0, ev, ok, cnt = 0, ncyc = 0);
  forprime (p = 3, B,
    if (D % p == 0, next);
    cnt++;
    fa = factormod(f, p)[, 1];
    d = vector(#fa, i, poldegree(fa[i]));
    if (#d == 1, ncyc++);
    if (!pa,
      for (i = 1, #d,
        if (isprime(d[i]) && 2*d[i] > n && d[i] <= n - 3,
          ok = 1; for (j = 1, #d, if (j != i && d[j] % d[i] == 0, ok = 0));
          if (ok, pa = p))));
    if (!pb,
      ev = select(e -> e % 2 == 0, d);
      if (#ev == 1 && ev[1] == 2, pb = p)));
  [pa, pb, cnt, ncyc];
}

\\ ---------- families ----------
Bf(n) = t^n + 30*t^3 + 18*t^2 + 90;   \\ deg-3 tail: q = n - 3
A6(n) = t^n + 30*t^6 + 18*t^2 + 90;   \\ deg-6 tail: q = n - 6

print("== 1. Exponents n <= 200 certified by the three-prime lemma (primes 3, 2, 5) ==");
L = List(); forstep (n = 7, 200, 1, c = cert(Bf(n), 3, 2, 5); if (c[1] && c[2] && c[3], listput(L, n)));
print("B_n = t^n+30t^3+18t^2+90 certified S_n for n in ", Vec(L));
L = List(); forstep (n = 13, 200, 1, c = cert(A6(n), 3, 2, 5); if (c[1] && c[2] && c[3], listput(L, n)));
print("A_n = t^n+30t^6+18t^2+90 certified S_n for n in ", Vec(L));
\\ Predicted set for B_n: n - 3 prime >= 5 and 5 does not divide n - 2.
P = List(); forstep (n = 7, 200, 1, if (isprime(n - 3) && n - 3 >= 5 && (n - 2) % 5, listput(P, n)));
L2 = List(); forstep (n = 7, 200, 1, c = cert(Bf(n), 3, 2, 5); if (c[1] && c[2] && c[3], listput(L2, n)));
print("B_n predicted == certified: ", Vec(P) == Vec(L2));

print();
print("== 2. Independent checks at small n ==");
{
  foreach ([8, 10], n,
    f = Bf(n);
    print("B_", n, ": cert = ", cert(f, 3, 2, 5), "  polgalois = ", polgalois(f),
          "  real roots = ", polsturm(f), "  frob = ", frob(f, 3000)));
}
{
  foreach ([14, 16, 20, 26], n,
    f = Bf(n);
    print("B_", n, ": cert = ", cert(f, 3, 2, 5), "  irreducible = ", polisirreducible(f),
          "  real roots = ", polsturm(f), "  frob [prime-cycle p, transposition p, #p, #n-cycles] = ",
          frob(f, 20000)));
}
{
  foreach ([13, 19, 23], n,
    f = A6(n);
    print("A6_", n, ": cert = ", cert(f, 3, 2, 5), "  real roots = ", polsturm(f),
          "  frob = ", frob(f, 20000)));
}

print();
print("== 3. Controls ==");
\\ (C1) predicted failure: a decomposable polynomial g(t^4); the lemma must not certify it.
f = t^8 + 30*t^4 + 90;
print("C1 t^8+30t^4+90 (= g(t^4)): cert = ", cert(f, 3, 2, 5), "  polgalois = ", polgalois(f));
\\ (C2) hypothesis failure at p3: n = 22 has 5 | n - 2, so (P3) must fail.
print("C2 B_22 (5 | 20): cert = ", cert(Bf(22), 3, 2, 5));
\\ (C3) planted positive: Osada's x^n - x - 1 is S_n; the Frobenius search must find both witnesses.
f = t^10 - t - 1;
print("C3 t^10-t-1: polgalois = ", polgalois(f), "  frob = ", frob(f, 3000));
\\ (C4) the lemma's q-cycle claim tested directly: B_10 at p = 3 has a root valuation 1/7.
print("C4 newtonpoly(B_10, 3) = ", newtonpoly(Bf(10), 3));
print("   newtonpoly(B_10, 5) = ", newtonpoly(Bf(10), 5));

print();
print("== 4. Signs are invisible to the lemma: signature control ==");
\\ Valuations ignore signs, so every sign pattern on (30, 18, 90) carries the same certificate.
{
  foreach ([[8, 3], [10, 3], [13, 6], [19, 6]], nk,
    n = nk[1]; k = nk[2];
    forvec (e = vector(3, i, [0, 1]),
      f = t^n + (-1)^e[1]*30*t^k + (-1)^e[2]*18*t^2 + (-1)^e[3]*90;
      print("n=", n, " tail t^", k, " signs ", e, ": cert ", cert(f, 3, 2, 5),
            "  real roots ", polsturm(f))));
}

print();
print("== 5. The real root of A_n and its P-drawability ==");
\\ beta^n = -(30 beta^6 + 18 beta^2 + 90): power_law y = x^n against a sextic graph, i.e.
\\ powerLaw_root_Pconstructible (Pptc/Basic.lean:584) with a = 1, p = -(30t^6+18t^2+90).
{
  foreach ([13, 19, 23, 25], n,
    r = polrootsreal(A6(n));
    print("A_", n, " real roots: ", r));
}
quit;
