\\ Session 93: ranking row "power curve y = x^5 x conic" (support {0,1,2,5,6,10}): real-root counts and groups.
setrand(93); cnt = vector(11); ex = [];
{
for(k=1,4000,
  my(c = vector(5, i, random(41)-20));
  my(f = x^10 + c[1]*x^6 + c[2]*x^5 + c[3]*x^2 + c[4]*x + c[5]);
  if(!issquarefree(f), next);
  my(r = polsturm(f)); cnt[r+1]++;
  if(r==2 && #ex<3 && polisirreducible(f), ex = concat(ex, [f])));
}
print("real-root counts r = 0..10: ", cnt);
for(i=1,#ex, print(ex[i], "  galois ", polgalois(ex[i])));
quit
