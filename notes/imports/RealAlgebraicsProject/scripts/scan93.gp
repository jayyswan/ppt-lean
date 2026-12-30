\\ Session 93: real-root census of the Laurent family G(x; e5, e10) (split type) and of the unitary type.
A = sum(k=0,4, (-1)^k*binomial(10,k)*x^(10-k));
As = sum(k=0,4, (-1)^k*binomial(10,k)*x^k);
G(a,b) = A - a*x^5 + b*As;
cnt = Map(); ex = [];
{
for(i=-60,60, for(j=-60,60, if(j==0, next);
  a = i*10; b = j/4;  \\ e5 in [-600,600], e10 in [-15,15]
  g = G(a,b); if(poldegree(g)<10, next);
  if(!issquarefree(g), next);
  r = polsturm(g);
  if(mapisdefined(cnt, r), mapput(cnt, r, mapget(cnt,r)+1), mapput(cnt, r, 1));
  if(r>0 && #ex<6 && polisirreducible(g), ex = concat(ex, [[a,b,r]]));
));
}
print("split type: real-root counts over grid: ", Mat(cnt));
print("examples with real roots (e5, e10, r): ", ex);
for(k=1,#ex, my(g=G(ex[k][1],ex[k][2])); print(ex[k], "  galois ", polgalois(g), "  real roots ", polroots(g)[1..2]));
\\ finer scan near the boundary of the region with real roots
best = 0;
{
for(i=-300,300, for(j=1,200,
  a = i; b = j/40; g = G(a,b); if(!issquarefree(g), next);
  r = polsturm(g); if(r>best, best=r); ));
}
print("max real roots on fine grid (e10>0): ", best);
{
best=0;
for(i=-300,300, for(j=1,200,
  a = i; b = -j/40; g = G(a,b); if(!issquarefree(g), next);
  r = polsturm(g); if(r>best, best=r); ));
}
print("max real roots on fine grid (e10<0): ", best);
quit
