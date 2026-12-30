\\ sx110.gp (session 110): sextic trinomials x^6 + a x + b over Q whose stem field contains a cyclic cubic field
\\ (block size 2, the even-block case of the parity lemma S110.3). Filter by Frobenius cycle types allowed in
\\ C2 wr C3 (no factor degree 4 or 5, and a factor of degree 3 only with pattern 3,3), then polgalois + nfsubfields.
ok(f) = {
  forprime(p = 7, 200,
    if (poldisc(f) % p == 0, next);
    my(d = vecsort(apply(poldegree, factormod(f, p)[,1]~)));
    if (vecmax(d) >= 4 && d != [6], return(0));
    if (#select(x -> x == 3, d) == 1, return(0));
    if (d == [1,2,3] || d == [1,1,1,3], return(0)));
  1 };
A = 300; B = 3000; found = List(); cnt = 0;
{
for (a = 1, A, for (b = -B, B,
  if (b == 0, next);
  my(f = x^6 + a*x + b);
  if (!polisirreducible(f), next);
  if (!ok(f), next);
  cnt++;
  my(G = polgalois(f));
  my(S = nfsubfields(f, 3));
  my(cyc = select(s -> issquare(poldisc(s[1])), S));
  if (#cyc, listput(found, [a, b, G[1], G[4], cyc[1][1], polsturm(f)])
)))};
print("passed filter: ", cnt);
for (i = 1, #found, print(found[i]));
quit
