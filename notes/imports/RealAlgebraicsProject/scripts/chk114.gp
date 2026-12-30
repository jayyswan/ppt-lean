\\ chk114.gp (session 114): Frobenius compatibility of the X_ns^+(11) fibre over j0 = 6912/31
\\ (test curve y^2 = x^3 + x + 1) with the degree-12 field of Phi_11(X, j0) (S112.3).
\\ Expected map of cycle types (cyc114.g): 12-type -> D24-coset type.
default(parisizemax, 2*10^9);
read("jlib114.gp");
f = x^12 + 22*x^10 - 220*x^9 - 165*x^8 + 528*x^7 - 2860*x^6 - 264*x^5 - 6105*x^4 + 20240*x^3 + 4246*x^2 - 2940*x - 237699;
F = fib(6912/31); F = subst(F, X, x); F = F/content(F);
print("deg F = ", poldegree(F), "  irreducible: ", polisirreducible(F));
print("real roots of F: ", polsturm(F));
ct(P, p) = my(v = vecsort(apply(poldegree, factormod(P, p)[,1]~), , 4)); v;
coll(v) = { my(w = vecsort(v), out = List(), i = 1); while(i <= #w, my(k = w[i], c = 0); while(i <= #w && w[i] == k, c++; i++); listput(out, [k, c])); Vec(out); }
expect = Map();
mapput(expect, [1,1,1,1,1,1,1,1,1,1,1,1], [[1,55]]);
mapput(expect, [2,2,2,2,2,2], [[1,7],[2,24]]);
mapput(expect, [2,2,2,2,2,1,1], [[1,5],[2,25]]);
mapput(expect, [5,5,1,1], [[5,11]]);
mapput(expect, [10,1,1], [[5,1],[10,5]]);
mapput(expect, [3,3,3,3], [[1,1],[3,18]]);
mapput(expect, [6,6], [[1,1],[3,2],[6,8]]);
mapput(expect, [4,4,4], [[1,1],[2,3],[4,12]]);
mapput(expect, [12], [[1,1],[6,1],[12,4]]);
mapput(expect, [11,1], [[11,5]]);
dF = poldisc(F); df = poldisc(f); lc = pollead(F);
{
ok = 0; bad = 0; skip = 0; types = Map();
forprime(p = 13, 3000,
  if(df % p == 0 || dF % p == 0 || lc % p == 0, skip++; next);
  my(t12 = ct(f, p), t55 = coll(ct(F, p)));
  if(mapisdefined(expect, t12) && mapget(expect, t12) == t55, ok++,
     bad++; print("MISMATCH p=", p, " ", t12, " ", t55)));
print("ok ", ok, " bad ", bad, " skipped ", skip);
}
quit;
