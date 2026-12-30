\\ plane94.gp (session 94, S94.2): Tr zeta = 0 on a general P-plane tau = a*t1 + b*t2 of K = Q[x]/g (t1 = x + 1/3, t2 = x^2 - 2x),
\\ compared with the plane <1, tau*> (de94.gp: 36). zeta = (1 + i tau)/(1 - i tau); Tr zeta = 2 F'(1)/F(1) - 10,
\\ F(s) = Res_x(g, s - i tau(x)). Real system Re, Im of 2F'(1) - 10F(1) in (a, b); resultant in b.
g = x^10 + x^3 - 3*x - 1;
h = a*(x + 1/3) + b*(x^2 - 2*x);
F = polresultant(g, s - I*h, x);
E = 2*subst(deriv(F,s),s,1) - 10*subst(F,s,1);
R = real(E); J = imag(E);
print("total degrees: ", poldegree(substvec(R,[a,b],[T*a,T*b]),T), " ", poldegree(substvec(J,[a,b],[T*a,T*b]),T));
res = polresultant(R, J, a); res = res/content(res); f = factor(res);
print("resultant in b: degree ", poldegree(res), ", factors [deg, mult]: ", vector(#f~, i, [poldegree(f[i,1]), f[i,2]]));
print("real roots: ", #polrootsreal(f[#f~,1]));
quit
