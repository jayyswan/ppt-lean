\\ Export specializations of level-11 modular polynomials for level11_egg.py.
\\ Each line: tag ; y0 ; integer coefficients of a degree-12 polynomial in x, ascending.
default(parisizemax, 2000000000);
out = "level11_inputs.txt";
write1(out, "");
invs = [0,1,2,3,4,5,6,8,9,10,14,15,21,23,24,26,27,28,35,39];
emit(tag, y0, f) = {
  my(c = Vec(f));
  write(out, tag, ";", y0, ";", strjoin(apply(t->Str(t), Vecrev(c)), ","));
}
{
for(k = 1, #invs,
  my(P = polmodular(11, invs[k]), n = 0);
  forstep(y0 = 3, 400, 7,
    my(f = substpol(P, 'y, y0));
    f = f / content(f);
    if(poldegree(f, 'x) == 12 && poldisc(f) != 0,
      emit(Str("inv", invs[k]), y0, f); n++);
    if(n == 3, break));
);
}
\\ Legendre lambda: factor Phi_11(j(l0), j(mu)) over Q into degree-12 factors in mu.
jl(l) = 256*(1 - l + l^2)^3 / (l^2*(1 - l)^2);
{
my(P = polmodular(11));
foreach([1/3, 2/7, 5/11], l0,
  my(j0 = jl(l0), N, F);
  N = numerator(substpol(subst(P, 'y, j0), 'x, jl('x)));
  F = factor(N)[,1];
  for(i = 1, #F, if(poldegree(F[i]) == 12,
     emit("lambda", l0, F[i]/content(F[i])); break));
  print("lambda ", l0, " factor degrees ", apply(poldegree, F~)));
}
\\ Square class of the discriminant of Phi_11(x, j0): PGL(2,11) vs PSL(2,11).
{
my(P = polmodular(11));
foreach([5, 13, 1000], j0, print("disc class j0=", j0, ": ", core(poldisc(subst(P, 'y, j0)))));
}
