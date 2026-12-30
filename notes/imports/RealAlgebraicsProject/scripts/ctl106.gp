\\ ctl106.gp (session 106, S106.2): controls for the X_0(4) reduction.
default(parisize, 400000000);
default(realprecision, 120);
Phi = polmodular(11, , 'X, 'Y);
\\ (1) the X_0(4) map: E_u: y^2 = x(x^2 + u x + 1), P = (1, y) with 2P = (0,0)
E = ellinit([0, 7, 0, 1, 0]); print("u = 7: 2P = ", ellmul(E, [1, 3], 2), "  j = ", E.j, " = j(7): ", 256*(49-3)^3/(49-4));
\\ (2) ramification of j(u) = 256(u^2-3)^3/(u^2-4)
N = 256*('u^2-3)^3; Dn = 'u^2 - 4;
print("j - 0:    ", factor(N)); print("j - 1728: ", factor(N - 1728*Dn)); print("poles: ", factor(Dn), " and order ", poldegree(N) - poldegree(Dn), " at infinity");
\\ (3) real surjectivity: j decreasing from 1728 to -oo on [0, 2), increasing from 1728 to +oo on [3/sqrt2, oo)
print("min of j on (2, oo) at u^2 = 9/2: ", subst(N/Dn, 'u, 3/sqrt(2)), ";  j(0) = ", subst(N/Dn, 'u, 0));
\\ (4) the fibre over u0 = 7 (j = 24334336/45): real roots and Frobenius types (expected: PGL(2,11) on P^1(F_11))
f = subst(subst(Phi, 'Y, 256*(49-3)^3/(49-4)), 'X, 'x); f = f/content(f);
print("u0 = 7: irreducible ", polisirreducible(f), ", real roots ", polsturm(f));
T = Map(); ok = 1; allowed = [[1,1,1,1,1,1,1,1,1,1,1,1],[1,1,2,2,2,2,2],[2,2,2,2,2,2],[1,1,5,5],[3,3,3,3],[4,4,4],[6,6],[1,1,10],[1,11],[12]];
{forprime(p = 13, 1500, if(poldisc(f) % p == 0 || pollead(f) % p == 0, next);
  t = vecsort(apply(poldegree, factormod(f, p)[,1]~));
  if(!setsearch(Set(allowed), t), ok = 0; print("non-PGL type ", t, " at ", p));
  if(mapisdefined(T, t), mapput(T, t, mapget(T, t) + 1), mapput(T, t, 1)))};
print("all Frobenius types in PGL(2,11): ", ok, "  ", Mat(T));
\\ (5) control: the same tracker on the j-line itself gives 3^4 at j = 0 and 2^6 at j = 1728
rootsj(y) = polroots(subst(Phi, 'Y, y));
cyc(p) = { my(seen = vector(#p), L = List()); for(i = 1, #p, if(!seen[i], my(l = 0, j = i); while(!seen[j], seen[j] = 1; j = p[j]; l++); listput(L, l))); vecsort(Vec(L), , 4) };
permj(c, r, N) = {
  my(R0 = rootsj(c + r), R = R0, S, p, best, d, used);
  for(k = 1, N, S = rootsj(c + r*exp(2*Pi*I*k/N)); used = vector(12); p = vector(12);
    for(i = 1, 12, best = 0; d = 1e100; for(j = 1, 12, if(abs(S[j] - R[i]) < d, d = abs(S[j] - R[i]); best = j));
      if(used[best], error("clash")); used[best] = 1; p[i] = best); R = vector(12, i, S[p[i]]));
  vector(12, i, my(b = 0, d = 1e100); for(j = 1, 12, if(abs(R0[j] - R[i]) < d, d = abs(R0[j] - R[i]); b = j)); b) };
print("j-line control: j = 0: ", cyc(permj(0, 1/100, 400)), "   j = 1728: ", cyc(permj(1728, 1/100, 400)));
quit
