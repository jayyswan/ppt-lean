\\ sg110.gp (session 110): test y^(2p) = c*(y + 1) for Sophie Germain pairs (p, q = 2p + 1) and c = q^k.
\\ Prints the factor-degree patterns mod small primes (allowed in S2 wr Cp: all degrees <= 2, or all in {p, 2p})
\\ and, when the pattern test passes, the subfields of degree p of the stem field.
pat(f, P) = { my(v = List()); forprime(l = 3, P, if (poldisc(f) % l == 0, next);
   my(d = vecsort(apply(poldegree, factormod(f, l)[,1]~))); listput(v, [l, d])); Vec(v) };
good(f, p, P) = { forprime(l = 3, P, if (poldisc(f) % l == 0, next);
   my(d = apply(poldegree, factormod(f, l)[,1]~));
   if (!(vecmax(d) <= 2 || #select(x -> x % p, d) == 0), return(0))); 1 };
{
foreach([[3,7],[5,11],[11,23]], pq, my(p = pq[1], q = pq[2]);
  for (k = 1, 4, foreach([1, -1], s, my(f = y^(2*p) - s*q^k*(y + 1));
    if (!polisirreducible(f), print([p, k, s], " reducible"); next);
    my(g = good(f, p, 400));
    print([p, k, s], "  real roots ", polsturm(f), "  pattern test ", g);
    if (g && p <= 5, print("   polgalois: ", polgalois(f)));
  )))
}
quit
