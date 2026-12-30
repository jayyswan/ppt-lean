\\ Session 102: real roots of T_n + a x + c inside / outside [-1,1], by exact Sturm counts.
\\ For each odd n, grid over a, c (wide ranges), tally r -> [#members with >=1 root in [-1,1], #with none].
{
foreach([9,11,13], n,
  T = polchebyshev(n);
  tally = Map();
  for(i = -40, 40, for(j = -40, 40,
    a = i^3/400; c = j^3/400;   \\ cubic grid: dense near 0, reaches |a|,|c| = 160
    f = T + a*x + c;
    if(poldisc(f) == 0, next);
    r = polsturm(f);
    ins = polsturm(f, [-1, 1]);
    key = [r, ins > 0];
    v = if(mapisdefined(tally, key), mapget(tally, key), 0);
    mapput(tally, key, v + 1)));
  M = Mat(tally);
  print("n = ", n, ": [r, has root in [-1,1]] -> count");
  for(k = 1, matsize(M)[1], print("   ", M[k,1], " -> ", M[k,2])));
}
\\ explicit members with no root in [-1,1]
f1 = polchebyshev(9) - 10; print("T9 - 10: r = ", polsturm(f1), ", in [-1,1]: ", polsturm(f1,[-1,1]), ", irreducible: ", polisirreducible(f1));
f3 = polchebyshev(9) - 30*x + 30; print("T9 - 30x + 30: r = ", polsturm(f3), ", in [-1,1]: ", polsturm(f3,[-1,1]), ", irreducible: ", polisirreducible(f3), ", roots: ", select(z->imag(z)==0, polroots(f3)));
quit
