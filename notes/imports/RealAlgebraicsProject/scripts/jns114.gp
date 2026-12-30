\\ jns114.gp  (session 114) j-map of X_ns^+(11) on E: Y^2 + 11Y = X^3 + 11X^2 + 33X (121b1 shifted),
\\ formula of Schoof-Tzanakis (arXiv 1107.2776, from Halberstadt), checked here.
default(parisizemax, 2*10^9);
Ecur = Y^2 + 11*Y - (X^3 + 11*X^2 + 33*X);
A8 = 6750*X^8 + 337590*X^7 + 5159935*X^6 + 36807958*X^5 + 145636931*X^4 + 341425458*X^3 + 474292533*X^2 + 362189058*X + 117523307;
B9 = 51975*X^9 + 1746052*X^8 + 24440064*X^7 + 188870352*X^6 + 892661770*X^5 + 2692703508*X^4 + 5217583888*X^3 + 6299026712*X^2 + 4320837279*X + 1288408000;
g = A8*Y + B9;
h = (X^2 + 11*X + 22)^3 * ((11*X^2 + 88*X + 121)*Y + 2*X^4 + 55*X^3 + 451*X^2 + 1452*X + 1452)^3 * g;
den = (X*Y - 11)^11;
\\ fibre polynomial in X over j0: Res_Y(Ecur, h - j0*den)
fib(j0) = my(r = polresultant(Ecur, numerator(h - j0*den), Y)); r / content(r);
\\ degree check at random j
{
r = fib(3/7);
print("deg fibre poly in X at j=3/7: ", poldegree(r));
fa = factor(r); print("factor degrees: ", apply(poldegree, fa[,1]~), " mult ", fa[,2]~);
print("squarefree: ", issquarefree(r));
}
\\ over j = 0 and 1728 (ramification)
{
for(k=1,2, j0 = [0,1728][k];
  r = fib(j0); fa = factor(r);
  print("j=", j0, ": factor degrees ", apply(poldegree, fa[,1]~), " mult ", fa[,2]~));
}
quit;
