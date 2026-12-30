default(parisizemax,1000000000);
setrand(518307);
getfields(p,n) = if(n==1,[[0,1]],if(n%p==0,read(Str("data",p,"_",n,".txt")),apply(t->Vecrev(t[1]),padicfields(p,n,1))));
tr(a,S,n)=sum(j=0,n-1,polcoef(a,j,x)*S[j+1]);
trace_data(fs)=apply(g->[Polrev(g,x),polsym(Polrev(g,x),5*#g+2),#g-1],fs);
test_plane(D,p,m,n)={
  my(T1=0,T2=0,T3=0,T5=0,u,u2,u3,u5,R,t,r,poly,w,pr,cn=0);
  for(i=1,#D,
    u=sum(j=0,D[i][3]-1,(random(11)-5+(random(11)-5)*z+if(m==9,(random(11)-5)*y,0))*x^j);
    u2=u^2 % D[i][1];u3=u2*u % D[i][1];
    T1+=tr(u,D[i][2],D[i][3]);T3+=tr(u3,D[i][2],D[i][3]);
    if(m==9,T5+=tr(u3*u2 % D[i][1],D[i][2],D[i][3]),T2+=tr(u2,D[i][2],D[i][3]))
  );
  if(m==9,
    T3-=T1^3;T5-=T1^5;
    if(poldegree(T3,y)!=3 || poldegree(T5,y)!=5,return(0));
    R=polresultant(T3,T5,y);if(poldegree(R,z)!=15,return(0)),
    R=64*T3-24*T1*T2+2*T1^3;if(poldegree(R,z)!=3,return(0))
  );
  R=R/content(R);
  if(poldegree(gcd(R,deriv(R,z)),z)>0,return(0));
  pr=deriv(R,z);
  w=polrootspadic(R,p,70);
  for(j=1,#w, t=lift(w[j]); if(denominator(t)==1 && subst(pr,z,t)!=0 && valuation(subst(R,z,t),p)>2*valuation(subst(pr,z,t),p),return(1)));
  return(0)
};
L=readvec("bad.txt");
for(i=1,#L, D=trace_data(L[i][2]); k=1;while(k<=4000 && !test_plane(D,L[i][1],sum(j=1,#D,D[j][3]),0),k++);print(i," ",k));
quit
