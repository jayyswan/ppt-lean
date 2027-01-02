\\ Step-2 data (rule 2(c)): do Codex's Sine Generators §4 inputs have
\\ squarefree field discriminant (the wall's target class)?
\\ Family (5)-(6): x_i = y_i^2 + lam*y_i, P_s(y_i)=0.
Ps(n,s)={my(B=n*(1+(n-1)*s),C=n*(n+1)*s,U=Mod(Y-w,w^2+2),V=Mod(Y+w,w^2+2),
  e1=lift(U^(n+1)+U^n*V), e2=lift(B*U^(n+1)+C*U^n*V), a1=polcoef(e1,0,w), b2=polcoef(e2,1,w));
  (a1+b2)/(2*Y)};
fam(n,s,lam)={my(P=Ps(n,s), f=polresultant(subst(P,Y,y), X-y^2-lam*y, y)); f/pollead(f)};
{
for(n=5,13, if(n%2==0,next);
 forprime(m=2*n+1, 2*n+40,
  forstep(lam=1,5,2,
   my(f=fam(n,1/m,lam), g, K, D, sq);
   if(!polisirreducible(f), print(n," m=",m," lam=",lam," reducible"); next);
   g=polredbest(f); D=nfdisc(g);
   sq=issquarefree(D);
   print(n," s=1/",m," lam=",lam,"  disc sqfree=",sq," odd=",D%2," |D| digits=",#Str(abs(D)),
     if(n<=11, Str("  gal=",polgalois(g)[1..3]), ""));
 )));
}
