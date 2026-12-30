\\ spec111.gp (session 111): natural special subfamilies of depth-2/3 parabola towers (line readout).
\\ For each subfamily: 3 random members; report factor degrees, and for irreducible F the Dedekind S_D test;
\\ for even F (F(t) = G(t^2)) the test is applied to G.  Run: gp -q spec111.gp
default(parisizemax, 2*10^9);
read("tow111.gp");
rq() = (random(41) - 20) / (random(9) + 1);
rnz() = my(x = 0); while(x == 0, x = rq()); x;
rmat() = my(M); until(matdet(M) != 0, M = matrix(2, 2, i, j, rq())); M;
rdiag() = [rnz(), 0; 0, rnz()];
rot45() = [1, -1; 1, 1];              \\ similarity: 45-degree rotation times sqrt 2
report(name, F) = {
  my(fa = factor(F), degs = apply(poldegree, fa[,1]~), s);
  if(F == subst(F, t, -t), my(G = substpol(F, t^2, t)); s = Str("even: F = G(t^2) (blocks of size 2), irreducible ", polisirreducible(F), "; G ", snTest(G)),
    if(#degs == 1 && fa[1, 2] == 1, s = snTest(F), s = Str("factors ", degs, " mult ", fa[,2]~)));
  print("  ", name, ": deg ", poldegree(F), ", ", s);
}
base = [t, t^2];
{
for(j = 2, 3, print("depth ", j);
  for(s = 1, 3, setrand(1000 * j + s);
    my(ds = vector(j, k, rnz()));
    \\ (a) symmetric tower (all A_k diagonal: commute with the axis reflection) and a line perpendicular to the axis
    my(As = vector(j, k, rdiag()));
    report("(a) symmetric tower, line perpendicular to the axis", towerF(base, As, ds, [0, 1, rq()])[1]);
    \\ (b) symmetric tower, general line
    report("(b) symmetric tower, general line", towerF(base, As, ds, [rq(), rq(), rq()])[1]);
    \\ (c) general tower, line through the image of the focus (0, 1/4) of the base parabola
    my(Ag = vector(j, k, rmat()), Pj = Ag[1]); for(k = 2, j, Pj = Ag[k] * Pj);
    my(fo = Pj * [0, 1/4]~, a = rq(), b = rq());
    report("(c) line through the image of the focus", towerF(base, Ag, ds, [a, b, -(a * fo[1] + b * fo[2])])[1]);
    \\ (d) line parallel to the image of the axis direction (0,1)
    my(ax = Pj * [0, 1]~);
    report("(d) line parallel to the axis image", towerF(base, Ag, ds, [ax[2], -ax[1], rq()])[1]);
    \\ (e) a similarity between layers (A_1 = 45-degree rotation): metric of layer 1 proportional to layer 0
    my(Ae = Ag); Ae[2] = rot45();
    report("(e) A_1 a similarity (rotation 45 deg x sqrt2)", towerF(base, Ae, ds, [rq(), rq(), rq()])[1]);
    \\ (f) opposite offsets d_2 = -d_1
    my(df = ds); df[2] = -ds[1];
    report("(f) d_2 = -d_1", towerF(base, Ag, df, [rq(), rq(), rq()])[1])));
}
quit
