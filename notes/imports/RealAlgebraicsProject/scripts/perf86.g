# perf86.g: perfect subgroups of SL(2,p) for primes 5 <= p <= 61 (up to conjugacy).
# Expected (Dickson): trivial, SL(2,5) (2.A5, only when p = 5 or p = +-1 mod 10), SL(2,p).
for p in Filtered([5..61], IsPrime) do
  G := SL(2, p);
  R := RepresentativesPerfectSubgroups(G);
  Print(p, " (p mod 10 = ", p mod 10, "): ", List(R, Size), "  |SL(2,p)| = ", Size(G), "\n");
od;
QUIT;
