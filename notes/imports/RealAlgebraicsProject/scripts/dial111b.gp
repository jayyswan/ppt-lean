\\ dial111b.gp (session 111): dial counts at several random points, with the base fixed or varying (all coefficients).
default(parisizemax, 2*10^9);
read("tow111.gp");
rq() = (random(41) - 20) / (random(9) + 1);
rmat() = my(M); until(matdet(M) != 0, M = matrix(2, 2, i, j, rq())); M;
cvec(f, D) = vector(D + 1, i, polcoef(f, i - 1, t));
dd(G) = subst(deriv(G, e), e, 0);
counts(base, j, As, ds, L) = {
  my(G0 = towerG(base, As, ds, L), D = poldegree(G0, t), rows = List([cvec(G0, D)]), brows = List());
  for(k = 1, j, for(a = 1, 2, for(b = 1, 2, my(As2 = As); As2[k] = As[k] + e * matrix(2, 2, x, y, (x == a) && (y == b));
    listput(rows, cvec(dd(towerG(base, As2, ds, L)), D)))));
  for(k = 1, j, my(ds2 = ds); ds2[k] = ds[k] + e; listput(rows, cvec(dd(towerG(base, As, ds2, L)), D)));
  for(k = 1, 3, my(L2 = L); L2[k] = L[k] + e; listput(rows, cvec(dd(towerG(base, As, ds, L2)), D)));
  for(c = 1, 2, for(m = 0, poldegree(base[c], t), my(b2 = base); b2[c] = base[c] + e * t^m; listput(brows, cvec(dd(towerG(b2, As, ds, L)), D))));
  my(Mf = Mat(Vec(rows)~), Mb = matconcat([Mf; Mat(Vec(brows)~)]), G0p = deriv(G0, t), orb = Mat([cvec(G0p, D), cvec(t * G0p, D), cvec(t^2 * G0p - D * t * G0, D)]~));
  [D, matrank(Mf) - 1, matrank(matconcat([Mf; orb])) - 4, matrank(Mb) - 1, matrank(matconcat([Mb; orb])) - 4];
}
{
foreach([[[t, t^2], 2], [[t, t^2], 3], [[t^3 - t/2 + 1/3, 2*t^3 + t^2 - 3/5*t + 1/4], 1], [[t^3 - t/2 + 1/3, 2*t^3 + t^2 - 3/5*t + 1/4], 2]], run,
  for(s = 1, 3, setrand(100 * s + run[2]);
    my(j = run[2], As = vector(j, k, rmat()), ds = vector(j, k, rq()), L = [rq(), rq(), rq()]);
    while(vecmin(abs(ds)) == 0, ds = vector(j, k, rq()));
    my(r = counts(run[1], j, As, ds, L));
    print(if(poldegree(run[1][1]) == 1, "parabola", "Bezier"), " j=", j, " seed ", s, ": deg ", r[1], "; base fixed: P^D ", r[2], ", mod Moebius ", r[3], "; base varying: P^D ", r[4], ", mod Moebius ", r[5])));
}
quit
