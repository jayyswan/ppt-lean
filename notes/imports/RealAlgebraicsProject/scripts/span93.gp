\\ Session 93: spanning check for the converse (a V_4 line of Laurent type forces P_j = n for |j| <= 4).
\\ Functions x^k on the line {(s-1)(alpha*s - beta)/s}: span (s-1)^k s^j, -k <= j <= 0, 1 <= k <= 4.
\\ Multiply by s^4: polynomials of degree <= 8 vanishing at s = 1; the full space has dimension 8.
v = [];
for(k=1,4, for(j=-k,0, v = concat(v, [Vecrev((s-1)^k*s^(j+4), 9)~])));
M = matconcat(v);
print("rank of the 14 functions: ", matrank(M), " (space of degree-8 polys vanishing at 1 has dim 8)");
\\ general n: lines in V_m of Laurent type <-> P_j = n for |j| <= m; rank check for m = 2..8
for(m=2,8, my(w=[]); for(k=1,m, for(j=-k,0, w=concat(w,[Vecrev((s-1)^k*s^(j+m),2*m+1)~]))); print("m=",m,": rank ", matrank(matconcat(w)), " of ", 2*m));
quit
