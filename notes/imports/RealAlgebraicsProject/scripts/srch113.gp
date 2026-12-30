\\ srch113.gp: search degree-12 engine members over Q for Galois group inside PGL(2,11) (cycle-type filter)
allowed = Set([[1,1,10],[1,1,5,5],[12],[1,11],[6,6],[3,3,3,3],[4,4,4],[1,1,2,2,2,2,2],[2,2,2,2,2,2],vector(12,i,1)]);
PR = primes([13,400]);
ok(f0) = {my(f=f0/content(f0), D=poldisc(f), L=pollead(f), c=0); if(D==0, return(0)); for(i=1,#PR, my(p=PR[i]); if(D%p==0 || L%p==0, next); my(F=factormod(f,p,1), v=vecsort(F[,1]~)); if(!setsearch(allowed,v), return(0)); c++; if(c>=25, break)); c>=25};
T12 = polchebyshev(12);
cnt=0; hits=List();
\\ trinomials x^12 + b x + b, b in Q (heights up to 300)
{
cnt=0; for(d=1,300, for(n=-300*1,300, if(n==0||gcd(n,d)!=1, next); my(b=n/d, g=x^12+b*x+b); cnt++;
   if(ok(g), print("HIT trinomial b=",b))));
print("trinomials tested ", cnt, " t=", getabstime()\1000);
}
\\ fact 7: T12 + a*Tq + c, a,c in Q of small height
H = 10;
fr = Set(concat(vector(H,d, vector(2*H*d+1, n, (n-1-H*d)/d))));
{
for(qi=1,4, my(q=[1,5,7,11][qi], Tq=polchebyshev(q));
  for(i=1,#fr, for(j=1,#fr, my(g = T12 + fr[i]*Tq + fr[j]); cnt++;
     if(ok(g), listput(hits,[q,fr[i],fr[j]]); print("HIT fact7 ",[q,fr[i],fr[j]]))); if(i%100==0, print("q=",q," i=",i,"/",#fr," t=",getabstime()\1000))));
print("fact7 tested ", cnt, " hits ", #hits);
}

quit;
