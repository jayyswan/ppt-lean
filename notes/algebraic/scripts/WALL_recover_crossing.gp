\\ Recover a scaled Chebyshev equation, with no root of f as input.
\\ PARI/GP 2.17.3. Run gp -f -q -s 128M WALL_recover_crossing.gp
\\ The polynomial variable must be x, with rational coefficients.
\\ Return [] on test failure. The finite pole routine requires a
\\ linear squarefree gcd. For the uniqueness guarantee see Theorem C.

need(ok,msg) = if(!ok,error(msg));

\\ Monic T_k(sqrt(D) x), without adjoining sqrt(D).
monicT(k,D) = {
  my(T=polchebyshev(k,1,x));
  return(sum(i=0,k\2,polcoef(T,k-2*i)*x^(k-2*i)/D^i)/pollead(T));
};

\\ Scale the centered polynomial by L^n so all coefficients stay
\\ polynomial in the unknown pole s. L is the leading coefficient.
finitepole(f,q) = {
  my(n=poldegree(f),L=subst(f,x,s),T=polchebyshev(n,1,x));
  my(m=-deriv(L,s)/n,p=L,U,g=0,bad,e,k,j,coeff=vector(n+1));
  \\ Match one coefficient at a time. Once a single simple candidate
  \\ remains, trydials checks the full equation at that value.
  for(k=0,n-q-1,
    coeff[k+1]=if(k==0,1,p*L^(k-1)/k!);
    p=deriv(p,s);
    if(k<2,next);
    e=sum(j=0,k,coeff[j+1]*binomial(n-j,k-j)*m^(k-j));
    if(k==2,U=-4*e/n; if(U==0,return([])); next);
    if(k%2==0,e-=polcoef(T,n-k)*U^(k/2)/pollead(T));
    g=gcd(g,e);
    if(g==0,next);
    if(poldegree(g,s)<=0,return([]));
    if(k==3 || poldegree(g,s)<5,
      g=g/gcd(g,deriv(g,s));
      g=g/gcd(g,U*L);
      if(poldegree(g,s)<=1,break);
    );
  );
  if(g==0,return([]));
  g=g/gcd(g,deriv(g,s));
  bad=gcd(g,U*L);
  g=g/bad;
  if(poldegree(g,s)!=1,return([]));
  return([-polcoef(g,0,s)/polcoef(g,1,s)]);
};

\\ Result [pole, center, D, c, b] where pole=[] denotes infinity.
\\ With y=x for infinity, else y=1/(x-pole), use Y=sqrt(D)*(y-center).
\\ The monic polynomial in y is monicT(n,D)(y-center)
\\ plus c*monicT(q,D)(y-center)+b. Thus a=c*2^(n-q)*D^((n-q)/2)
\\ and B=b*2^(n-1)*D^(n/2) in T_n(Y)+a*T_q(Y)+B.
trydials(f,q,pole) = {
  my(n=poldegree(f),g=f,center,D,r,c,b,aa,bb);
  if(#pole,g=simplify(x^n*subst(f,x,pole[1]+1/x)));
  if(poldegree(g)!=n,return([]));
  center=-polcoef(g,n-1)/(n*pollead(g));
  g=subst(g,x,x+center)/pollead(g);
  if(polcoef(g,n-2)>=0,return([]));
  D=-n/(4*polcoef(g,n-2));
  r=g-monicT(n,D);
  c=polcoef(r,q);
  b=r-c*monicT(q,D);
  if(poldegree(b,x)>0,return([]));
  b=polcoef(b,0,x);
  aa=c^2*4^(n-q)*D^(n-q);
  bb=b^2*4^(n-1)*D^n;
  if(aa+bb>=1 || (1-aa-bb)^2<=4*aa*bb,return([]));
  return([pole,center,D,c,b]);
};

crossing(f,q=1) = {
  my(n=poldegree(f),a,s0);
  need(q>=1 && n>=q+3,"bad degrees");
  a=trydials(f,q,[]);
  if(#a,return(a));
  s0=finitepole(f,q);
  if(!#s0,return([]));
  return(trydials(f,q,s0));
};

\\ Recover H=f(g(x)) with g monic, constant zero and degree d.
splitright(H,d) = {
  my(N=poldegree(H),k=N\d,g=x^d,r=H/pollead(H),a=0,c);
  if(d<2 || k<2 || N!=k*d,return([]));
  for(j=1,d-1,g+=polcoef(r-g^k,N-j)*x^(d-j)/k);
  forstep(j=k,0,-1,
    c=polcoef(r,d*j); r-=c*g^j; a+=c*x^j;
  );
  if(r!=0,return([]));
  return([a*pollead(H),g]);
};

\\ Finite poles for a hidden degree-d right factor, section 8.3.
\\ Test infinity first with splitright. Return the squarefree candidates.
treepoles(H,d) = {
  my(N=poldegree(H),k=N\d,B=1,P=deriv(H),W);
  need(k>=2 && k*d==N && issquarefree(H),"invalid composite input");
  for(j=0,d,B=k*H*deriv(B)+(1-j*k)*P*B);
  W=B;
  for(j=1,d-2,W=gcd(W,deriv(W)); if(poldegree(W)<=0,return(1)));
  W=W/gcd(W,deriv(W));
  return(W/pollead(W));
};

\\ Test complete decomposition in the finite candidate algebra.
\\ Return [] on failure, or [pole, outer, inner] with pole=[] for infinity.
untwist(H,d) = {
  my(p=splitright(H,d),N=poldegree(H),k=N\d,W,r,T,g=x^d,c,s0);
  if(#p,return([[],p[1],p[2]]));
  W=subst(treepoles(H,d),x,s);
  if(poldegree(W,s)<1,return([]));
  r=Mod(s,W);
  T=sum(j=0,N,polcoef(H,j)*(1+r*x)^j*x^(N-j));
  T=T/pollead(T,x);
  for(j=1,d-1,g+=polcoef(T-g^k,N-j,x)*x^(d-j)/k);
  forstep(j=k,0,-1,T-=polcoef(T,d*j,x)*g^j);
  for(j=0,N,W=gcd(W,lift(polcoef(T,j,x))));
  if(poldegree(W,s)!=1,return([]));
  s0=-polcoef(W,0,s)/polcoef(W,1,s);
  p=splitright(simplify(x^N*subst(H,x,s0+1/x)),d);
  need(#p,"spurious candidate");
  return([[s0],p[1],p[2]]);
};

checktree() = {
  my(g=8*polchebyshev(9,1,x)+x+1,f=monicT(9,2)+x/8^9+1/9^9);
  my(H=subst(f,x,g),J=Polrev(Vec(subst(H,x,x+2))),K,p);
  K=subst(J,x,x-3);
  p=untwist(K,9);
  need(#p && p[1]==[3] && #crossing(p[2]),"missing tree");
  need(subst(p[2],x,p[3])==subst(H,x,x+2),"wrong reconstructed chain");
  need(!#untwist(K+1,9),"false tree");
  print("recovered hidden tree pole 3, both factors and outer dials");
};
checkpole(n,q) = {
  my(y=1/(x-3)+2, g=monicT(n,2)+monicT(q,2)/8^n+1/9^n);
  my(f=simplify((x-3)^n*subst(g,x,y)),r=crossing(f,q));
  need(r==[[3],-2,2,1/8^n,1/9^n],"failed pole recovery");
  need(polsturm(f)==n,"bad real count");
  need(!#crossing(f+1,q),"false match");
  print("recovered n=",n," q=",q," pole=",r[1][1]," center=",r[2]," D=",r[3]);
};

checksplit() = {
  my(f=monicT(9,2)+x/8^9+1/9^9,g=8*polchebyshev(9,1,x)+x+1);
  my(H=subst(f,x,g),p=splitright(H,9),v=pollead(g));
  need(#p==2 && subst(p[1],x,p[2])==H,"split identity");
  need(#crossing(p[1]) && p[2]==(g-1)/v,"lost affine normalization");
  need(#crossing(p[2]+1/v) && !#splitright(H+x,9),"wrong inner equation");
  print("recovered two stages and rejected perturbed input");
};

{
  checkpole(17,1); checkpole(19,2); checkpole(22,3);
  checksplit();
  checktree();
  print("All recognition checks passed.");
}
