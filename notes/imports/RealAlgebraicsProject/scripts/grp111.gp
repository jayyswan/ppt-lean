\\ grp111.gp (session 111): generic groups of depth-j offset-tower readouts (line crossing). Run: gp -q grp111.gp
default(parisizemax, 2*10^9);
read("tow111.gp");
setrand(111);
rq() = (random(41) - 20) / (random(9) + 1);
rmat() = my(M); until(matdet(M) != 0, M = matrix(2, 2, i, j, rq())); M;
runs = [[[t, t^2], 2], [[t, t^2], 2], [[t, t^2], 3], [[t, t^2], 3], [[t^3 - t/2 + 1/3, 2*t^3 + t^2 - 3/5*t + 1/4], 2], [[t^3 - t/2 + 1/3, 2*t^3 + t^2 - 3/5*t + 1/4], 3]];
{
for(i = 1, #runs,
  my(base = runs[i][1], j = runs[i][2], As = vector(j, k, rmat()), ds = vector(j, k, rq()), L = [rq(), rq(), rq()], tm = getabstime());
  print("  (offsets ", ds, ")"); while(vecmin(abs(ds)) == 0, ds = vector(j, k, rq()));
  my(R = towerF(base, As, ds, L), F = R[1]);
  print("base ", base, " depth ", j, ": deg ", poldegree(F), ", real roots ", polsturm(F), ", ", snTest(F), "  [", getabstime() - tm, " ms]"));
}
quit
