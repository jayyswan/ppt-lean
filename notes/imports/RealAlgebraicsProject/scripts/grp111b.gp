\\ grp111b.gp (session 111): cubic Bezier base, depth 3 (degree 72), three more random members.  Run: gp -q grp111b.gp
default(parisizemax, 2*10^9);
read("tow111.gp");
rq() = (random(41) - 20) / (random(9) + 1);
rmat() = my(M); until(matdet(M) != 0, M = matrix(2, 2, i, j, rq())); M;
base = [t^3 - t/2 + 1/3, 2*t^3 + t^2 - 3/5*t + 1/4];
{
for(s = 1, 3, setrand(1000 + s);
  my(j = 3, As = vector(j, k, rmat()), ds = vector(j, k, rq()), L = [rq(), rq(), rq()]);
  my(F = towerF(base, As, ds, L)[1]);
  print("seed ", s, ": deg ", poldegree(F), ", ", snTest(F), "; real roots ", polsturm(F)));
}
quit
