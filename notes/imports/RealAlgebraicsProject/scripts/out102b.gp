\\ Session 102: explicit r = 3 members of T_n + a x + c with no root in [-1,1] (n = 9, 11, 13)
{
foreach([9,11,13], n,
  T = polchebyshev(n); found = 0;
  forstep(a = -2*n^2, -n^2, 1, for(j = -400, 400,
    c = j/4; f = T + a*x + c;
    if(poldisc(f) != 0 && polsturm(f) == 3 && polsturm(f, [-1,1]) == 0,
      print("n = ", n, ": a = ", a, ", c = ", c, ", real roots ", select(z->imag(z)==0, polroots(f)), ", irreducible ", polisirreducible(f));
      found = 1; break(2))));
  if(!found, print("n = ", n, ": none in the box")));
}
quit
