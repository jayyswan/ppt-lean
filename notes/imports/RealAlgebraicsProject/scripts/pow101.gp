\\ pow101.gp (session 101): generic groups of power curve x cubic Bezier rows, all coprime exponents up to 13.
\\ y^q = c x^p (p, q >= 1 coprime, p != q) and y^q x^p = c (negative exponent), general Bezier and Bezier through the origin.
\\ Dedekind S_n test as in gen101.gp. Run: gp -q pow101.gp
default(parisize, 4*10^8);
pat(f, p) = my(F = factormod(f, p)[,1]); vecsort(vector(#F, i, poldegree(F[i])));
snTest(f, B = 20000) = {
  if(!polisirreducible(f), return("reducible"));
  f = f / content(f); my(n = poldegree(f), d = poldisc(f) * pollead(f), a = 0, b = 0, c = 0);
  if(n <= 2, return("small"));
  forprime(p = 3, B, if(d % p == 0, next);
    my(v = pat(f, p));
    if(!a && #v == 1, a = p);
    if(!b && #v == 2 && v[1] == 1 && v[2] == n - 1, b = p);
    if(!c && #select(x -> x == 2, v) == 1 && #select(x -> x % 2 == 0, v) == 1, c = p);
    if(a && b && c, break));
  if(a && b && c, "S_n", Str("INCONCLUSIVE ", [a, b, c]));
}
Xb = x^3 - x/2 + 1/3; Yb = 2*x^3 + x^2 - 3/5*x + 1/4; X1 = x^2 - x/2 + 1/3; Y1 = 2*x^2 + x - 3/5;
cnt = 0; bad = 0;
{
for(p = 1, 13, for(q = 1, 13, if(p == q || gcd(p, q) > 1, next);
  my(L = List());
  listput(L, ["pos gen", Yb^q - 5/3*Xb^p]);
  my(g = (x*Y1)^q - 5/3*(x*X1)^p); listput(L, ["pos orig", g / x^valuation(g, x)]);
  listput(L, ["neg gen", Yb^q*Xb^p - 5/3]);
  for(i = 1, #L, my(f = L[i][2]); if(poldegree(f) < 3, next);
    my(r = if(poldegree(f) <= 11, my(G = polgalois(f/content(f))); if(G[1] == poldegree(f)!, "S_n", Str("group ", G)), snTest(f)));
    cnt++; if(r != "S_n", bad++; print("p=", p, " q=", q, " ", L[i][1], " deg ", poldegree(f), ": ", r)))));
}
print("rows tested: ", cnt, "; not shown S_n: ", bad);
quit
