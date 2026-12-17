read("DB5_field_513087549389.txt");
u = Mod(sum(j=1,#basis,[-2, 0, -1, 1, -2, 0, 1, 0, 2][j]*basis[j]), pol);
print("u = ", lift(u));
chi = charpoly(u, T); print("chi = ", chi);
r = vecsort(real(polroots(chi))); print("roots t_i: ", apply(t->round(t*10^6)/10^6*1., r));
\\ rational isolating intervals [l,r] with denominator 100
iv = vector(10, i, [floor(r[i]*100)/100, ceil(r[i]*100)/100]);
print("intervals: ", iv);
print("each interval isolates exactly one root and avoids 0: ", vector(10,i, #select(t->t>=iv[i][1]&&t<=iv[i][2], r)==1 && iv[i][1]*iv[i][2]>0));
M = matrix(n,n,i,j, polcoef(lift(u^(j-1)), i-1, x)); V = matsolve(M, vectorv(n,i,i==2));
Vp = sum(j=1,n,V[j]*T^(j-1)); print("V(T) = ", Vp);
print("denominator of V: ", factor(denominator(content(Vp))));
quit
