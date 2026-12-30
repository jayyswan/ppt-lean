default(parisize, 800000000);
Phi = polmodular(11, , 'X, 'Y);
D = poldisc(Phi, 'X);
F = factor(D);
for(i = 1, #F~, print(poldegree(F[i,1]), "  mult ", F[i,2], "  ", if(poldegree(F[i,1]) <= 2, F[i,1], "")));
quit
