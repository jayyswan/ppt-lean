\\ spec112.gp (session 112, Main line G1, Phase A3): the test object of (T)_11.
\\ E: y^2 = x^3 + x + 1, j = 6912/31; Phi_11(X, j) and the u-family Phi_11(X, j(u)).
default(parisize, 10^9);
Phi = polmodular(11);                       \\ classical modular polynomial, variables x, y
print("Phi_11: deg_x = ", poldegree(Phi,x), ", deg_y = ", poldegree(Phi,y), ", log10 max|coeff| = ", round(log(vecmax(apply(abs, concat(apply(t->Vec(t), Vec(Phi))))))/log(10)));
j0 = 6912/31;
E = ellinit([0,0,0,1,1]); print("j(E) = ", E.j, "  disc(E) = ", factor(E.disc));
F = subst(Phi, y, j0); F = F/content(F);
print("F = Phi_11(X, 6912/31): degree ", poldegree(F), ", irreducible ", polisirreducible(F), ", real roots ", polsturm(F));
print("log10 height of F: ", round(log(vecmax(abs(Vec(F))))/log(10)));
print("sign disc(F) = ", sign(poldisc(F)));
G = polredbest(F); print("polredbest: ", G);
print("real roots of polredbest model: ", polroots(G)[1..2]);
\\ real 11-torsion: the 11-division polynomial's real roots and the real roots of F
dv = elldivpol(E, 11); print("division polynomial psi_11: degree ", poldegree(dv), ", real roots ", polsturm(dv));
\\ Frobenius cycle types of G mod p (consistency with PGL(2,11) on P^1(F_11))
cnt = Map(); forprime(p = 3, 3000, if(poldisc(G) % p == 0, next); f = factormod(G, p); t = vecsort(apply(poldegree, lift(f[,1]~)), , 4); k = Str(t); if(mapisdefined(cnt, k), mapput(cnt, k, mapget(cnt, k) + 1), mapput(cnt, k, 1)));
M = Mat(cnt); print("cycle types mod p < 3000:"); for(i = 1, matsize(M)[1], print("  ", M[i,1], "  ", M[i,2]));
quit;
