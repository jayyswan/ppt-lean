\\ ex110b.gp (session 110): 2cos(2pi/7) as a polynomial in the real root alpha of y^6 + 49y - 49.
f = y^6 + 49*y - 49; nf = nfinit(f); k = x^3 + x^2 - 2*x - 1;
r = nfroots(nf, k); c = 2*cos(2*Pi/7); al = polrootsreal(f);
{ for (j = 1, #r, my(e = lift(nfbasistoalg(nf, r[j])));
   for (i = 1, #al, my(v = subst(e, y, al[i]));
     if (abs(v - c) < 1e-30, print("2cos(2pi/7) = ", e, "   at alpha = ", al[i])))) }
quit
