\\ mono106.gp (session 106, S106.2): local monodromy of the 12-point family Phi_11(X, j(u)),
\\ j(u) = 256(u^2-3)^3/(u^2-4) (the X_0(4) map), around u = +-2, infinity (cusps),
\\ u = +-sqrt(3) (j = 0), u = 0, +-3/sqrt(2) (j = 1728), and a CM control (j = 8000).
\\ Roots tracked by nearest-neighbour matching with polroots at 120 digits.
default(parisize, 400000000);
default(realprecision, 120);
Phi = polmodular(11, , 'X, 'Y);
ju(u) = 256*(u^2-3)^3/(u^2-4);
rootsat(u) = polroots(subst(Phi, 'Y, ju(u)));
perm(c, r, N) = {
  my(R0 = rootsat(c + r), R = R0, S, p, best, d, used);
  for(k = 1, N,
    S = rootsat(c + r*exp(2*Pi*I*k/N)); used = vector(12); p = vector(12);
    for(i = 1, 12, best = 0; d = 1e100;
      for(j = 1, 12, if(abs(S[j] - R[i]) < d, d = abs(S[j] - R[i]); best = j));
      if(used[best], error("matching clash at step ", k)); used[best] = 1; p[i] = best);
    R = vector(12, i, S[p[i]]));
  vector(12, i, my(b = 0, d = 1e100); for(j = 1, 12, if(abs(R0[j] - R[i]) < d, d = abs(R0[j] - R[i]); b = j)); b)
};
cyc(p) = { my(seen = vector(#p), L = List()); for(i = 1, #p, if(!seen[i], my(l = 0, j = i); while(!seen[j], seen[j] = 1; j = p[j]; l++); listput(L, l))); vecsort(Vec(L), , 4) };
pts = [[2, "u = 2 (cusp)"], [-2, "u = -2 (cusp)"], [sqrt(3), "u = sqrt3 (j = 0)"], [-sqrt(3), "u = -sqrt3 (j = 0)"], [0, "u = 0 (j = 1728)"], [3/sqrt(2), "u = 3/sqrt2 (j = 1728)"], [-3/sqrt(2), "u = -3/sqrt2 (j = 1728)"]];
for(i = 1, #pts, print(pts[i][2], ": ", cyc(perm(pts[i][1], 1/1000, 400))));
\\ infinity: u = 1/v around v = 0
rootsinf(v) = polroots(subst(Phi, 'Y, ju(1/v)));
{ my(N = 400, r = 1/20, R0 = rootsinf(r), R = R0, S, p, best, d, used);
  for(k = 1, N, S = rootsinf(r*exp(2*Pi*I*k/N)); used = vector(12); p = vector(12);
    for(i = 1, 12, best = 0; d = 1e100; for(j = 1, 12, if(abs(S[j] - R[i]) < d, d = abs(S[j] - R[i]); best = j));
      if(used[best], error("clash inf")); used[best] = 1; p[i] = best); R = vector(12, i, S[p[i]]));
  print("u = infinity (cusp): ", cyc(vector(12, i, my(b = 0, d = 1e100); for(j = 1, 12, if(abs(R0[j] - R[i]) < d, d = abs(R0[j] - R[i]); b = j)); b))) };
\\ CM control: j = 8000 (disc -8), a node of the Phi_11 model, not a branch point
uc = polroots(256*('u^2-3)^3 - 8000*('u^2-4));
print("u with j(u) = 8000 (CM control, first root ", uc[1], "): ", cyc(perm(uc[1], 1/1000, 400)));
quit
