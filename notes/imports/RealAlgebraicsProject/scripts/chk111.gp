default(parisizemax, 2*10^9);
read("tow111.gp");
\\ numerical check: roots of F are crossings of the line with the geometric tower (some sign choice)
base = [t, t^2]; As = [[2,1;0,1],[1,-1;1,3],[3,2;-1,5]]; ds = [1/3, 2/5, -3/7]; L = [1, -2/3, 5/4];
geo(tt, As, ds, sg) = {
  my(j = #ds, c = [tt, tt^2]~, cp = [1, 2*tt]~, z = As[1]*c, dirv = As[1]*cp, Jm = [0,-1;1,0]);
  for(k = 1, j, my(N = sg[k] * Jm*dirv/sqrt(dirv[1]^2+dirv[2]^2)); z = z + ds[k]*N;
     if(k < j, z = As[k+1]*z; dirv = As[k+1]*dirv));
  z;
}
{
for(j = 2, 3,
  my(R = towerF(base, As[1..j], ds[1..j], L), F = R[1]);
  print("depth ", j, ": deg F = ", poldegree(F), ", irreducible ", polisirreducible(F), ", squarefree ", issquarefree(F), ", real roots ", polsturm(F));
  my(rts = polroots(F), worst = 0.);
  for(i = 1, #rts, my(tt = rts[i], best = 10^9);
    forvec(s = vector(j, k, [0, 1]), my(sg = vector(j, k, 2*s[k] - 1), z = geo(tt, As[1..j], ds[1..j], sg));
      best = min(best, abs(L[1]*z[1] + L[2]*z[2] + L[3])));
    worst = max(worst, best));
  print("   max over roots of min over signs |E| = ", worst));
}
quit
