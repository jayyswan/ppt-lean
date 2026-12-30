\\ Session 102: the r = 3 members of T_9 + a x + c with no root in [-1,1] from the census grid (a = i^3/400, c = j^3/400)
{
T = polchebyshev(9);
for(i = -40, 40, for(j = -40, 40,
  a = i^3/400; c = j^3/400; f = T + a*x + c;
  if(poldisc(f) != 0 && polsturm(f) == 3 && polsturm(f, [-1,1]) == 0,
    print("a = ", a, ", c = ", c, ", real roots ", real(select(z->abs(imag(z))<1e-20, polroots(f))), ", irreducible ", polisirreducible(f)))));
}
quit
