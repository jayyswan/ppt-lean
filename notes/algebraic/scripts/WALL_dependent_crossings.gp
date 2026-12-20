\\ PARI/GP 2.17.3. Independent checks for Wall-Dependent-Crossings.md.
\\ Run gp -f -q -s 128M WALL_dependent_crossings.gp
\\ No polgalois degree cutoff. Every witness prime is checked unramified.

require(ok, msg) = if(!ok, error(msg));

\\ Direct sum of CRT idempotents, instead of successive interpolation.
combine(moduli,values) = {
  my(m=prod(i=1,#moduli,moduli[i]),s=0,w);
  for(i=1,#moduli,
    w=m\moduli[i];
    s += w*lift(Mod(values[i],moduli[i])/w);
  );
  return(s%m);
};

makef(n,t0) = {
  my(T=polchebyshev(n,1,x), P=subst(T,x,u), odd=n%2);
  my(d=if(odd,(u*deriv(P,u)-P)\u^3,u-1));
  my(m=[u,u-2,u-3,(u-4)^2,d^2],D,A,B,v=t0^(2*n+1),f);
  D=combine(m,[1,1,1,1,d]);
  A=combine(m,[0,0,1,-n^2*(u-3),(u-3)*if(odd,-deriv(P,u),1)])/(u-3);
  B=combine(m,[0,1,0,(u-2)*(n^2-1+(u-4)),(u-2)*if(odd,1,-subst(P,u,0))])/(u-2);
  D=subst(D,u,v); A=subst(A,u,v); B=subst(B,u,v);
  require(D>1/2 && !issquare(D), "scale is trivial or outside test range");
  require(if(odd,abs(A)<1 && D*B^2<(1-abs(A))^2,abs(B)<1 && D*A^2<(1-abs(B))^2),"dials");
  f=lift(subst(T,x,Mod(z,z^2-D)*x)/Mod(z,z^2-D)^odd);
  f=sum(j=0,n,lift(polcoef(f,j,x))*x^j)+D^(1-odd)*A*x+B;
  require(poldegree(f,x)==n && poldegree(f,z)<=0,"parity descent");
  return(subst(f,z,0));
};

\\ Null for bad reduction. Return the distinct factor degrees with
\\ repetitions if different factors have the same degree.
cycles(f,p) = {
  my(a=f*Mod(1,p),l);
  if(poldegree(a)!=poldegree(f) || !issquarefree(a), return([]));
  l=factormod(a,p,1);
  return(vecsort(Vec(l[,1])));
};

\\ One 2-cycle and odd cycles elsewhere give a transposition on powering.
isolatedtwo(v) = (#select(j->j%2==0,v)==1 && #select(j->j==2,v)==1);

\\ For a two-level polynomial f(g(x)), certify the actions at a
\\ root and at a fixed parent, plus one pure bottom transposition.
certificate(f,g,limit) = {
  my(n=poldegree(f),w=vector(6),top,bot,L,H,a,b,r,d,p);
  top=f/content(f);
  bot=subst(f,x,g);
  bot=bot/content(bot);
  require(poldegree(g)==n && poldegree(bot)==n^2,"degree");
  forprime(p=3,limit,
    a=cycles(top,p); if(!#a,next);
    b=cycles(bot,p); if(!#b,next);
    if(!w[1] && a==[n],w[1]=p);
    if(!w[2] && a==[1,n-1],w[2]=p);
    if(!w[3] && isolatedtwo(a),w[3]=p);
    if(!w[6] && isolatedtwo(b),w[6]=p);
    if((!w[4] || !w[5]) && a[1]==1 && denominator(content(g))%p!=0,
      L=polrootsmod(top,p);
      for(i=1,#L,
        H=cycles(g-lift(L[i]),p);
        if(!w[4] && H==[n],w[4]=p);
        if(!w[5] && H==[1,n-1],w[5]=p);
      );
    );
    if(vecmin(w)>0,break);
  );
  if(!vecmin(w),print("partial certificate: ",w));
  require(vecmin(w)>0,"incomplete Frobenius certificate");
  print("witness primes [top n, top n-1, top 2, local n, local n-1, bottom 2] = ",w);
  print("bottom cycles at ",w[6],": ",cycles(bot,w[6]));
  return(w);
};

runchecks(n) = {
  my(f=makef(n,1/4),g=8*polchebyshev(n,1,x)+x+1,k=polsturm(f),w);
  require(k==n && polisirreducible(f),"real count or irreducibility");
  require(polsturm(g-2)==n && polsturm(g+2)==n,"next crossing");
  require(polsturm(f,-2,2)==n,"parent interval");
  require(polsturm(subst(f,x,g),-1,1)==n^2,"real leaves");
  print("n=",n,"  irreducible  real roots=",k,"  real leaves=",n^2);
  print("support=",select(j->polcoef(f,j)!=0,vector(n+1,j,j-1)));
  w=certificate(f,g,10000);
  return(w);
};

{
  for(i=1,3,runchecks([9,10,12][i]));
  print("All PARI checks passed.");
}
quit
