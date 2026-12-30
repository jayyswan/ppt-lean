\\ dial111.gp (session 111): exact dial count of depth-j offset-tower readouts (line crossing).
\\ Parameters: entries of A_0..A_{j-1}, offsets d_1..d_j, line (a, b, c). Exact derivative of the readout
\\ polynomial G in each parameter direction (p -> p + e, coefficient of e). Reports
\\   proj = rank{G, dG/dp_i} - 1           (dimension of the family in P^D)
\\   ess  = rank{G, dG/dp_i, sl2-orbit} - 4 (dimension modulo Moebius maps of t: the field invariants)
\\ Run: gp -q dial111.gp
default(parisizemax, 2*10^9);
read("tow111.gp");
rq() = (random(41) - 20) / (random(9) + 1);
rmat() = my(M); until(matdet(M) != 0, M = matrix(2, 2, i, j, rq())); M;
cvec(f, D) = vector(D + 1, i, polcoef(f, i - 1, t));
dialcount(base, j, extraL = 0) = {
  my(As = vector(j, k, rmat()), ds = vector(j, k, rq()), L = [rq(), rq(), rq()]);
  while(vecmin(abs(ds)) == 0, ds = vector(j, k, rq()));
  my(G0 = towerG(base, As, ds, L), D = poldegree(G0, t), rows = List([cvec(G0, D)]));
  \\ parameter directions
  for(k = 1, j, for(a = 1, 2, for(b = 1, 2,
    my(As2 = As); As2[k] = As[k] + e * matrix(2, 2, x, y, (x == a) && (y == b));
    my(G = towerG(base, As2, ds, L)); listput(rows, cvec(subst(deriv(G, e), e, 0), D)))));
  for(k = 1, j, my(ds2 = ds); ds2[k] = ds[k] + e; my(G = towerG(base, As, ds2, L)); listput(rows, cvec(subst(deriv(G, e), e, 0), D)));
  for(k = 1, 3, my(L2 = L); L2[k] = L[k] + e; my(G = towerG(base, As, ds, L2)); listput(rows, cvec(subst(deriv(G, e), e, 0), D)));
  my(Mf = Mat(Vec(rows)~), npar = #rows - 1);
  my(G0p = deriv(G0, t), orb = [cvec(G0p, D), cvec(t * G0p, D), cvec(t^2 * G0p - D * t * G0, D)]);
  my(Mo = matconcat([Mf; Mat(orb~)]));
  my(rf = matrank(Mf), ro = matrank(Mo), rorb = matrank(matconcat([Mat(cvec(G0, D)); Mat(orb~)])));
  [D, npar, rf - 1, ro - 4, rorb - 1];
}
{
setrand(7);
foreach([[[t, t^2], 1], [[t, t^2], 2], [[t, t^2], 3], [[t^3 - t/2 + 1/3, 2*t^3 + t^2 - 3/5*t + 1/4], 1], [[t^3 - t/2 + 1/3, 2*t^3 + t^2 - 3/5*t + 1/4], 2]], run,
  my(tm = getabstime(), r = dialcount(run[1], run[2]));
  print(if(poldegree(run[1][1]) == 1, "parabola", "cubic Bezier"), " depth ", run[2], ": deg ", r[1], ", raw parameters ", r[2], ", family dim in P^D = ", r[3], ", modulo Moebius in t = ", r[4], " (orbit dim ", r[5], ")  [", getabstime() - tm, " ms]"));
}
quit
