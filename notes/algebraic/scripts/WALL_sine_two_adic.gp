\\ Way-Around §9: the readout t = tan(th/2) and the prime 2.
\\ For real base fields F, test whether F(t)/F is unramified above 2,
\\ i.e. v_2(disc of F(t)) = 2p * v_2(disc F), using 2-maximal orders only.
default(parisizemax,"4G");
T(p,q,v)={my(cc(k)=real((1+I*x)^(p+k)*(1-I*x)^(p-k)), ss(k)=imag((1+I*x)^(p+k)*(1-I*x)^(p-k)));
  v[1]*cc(p)+v[2]*ss(p)+v[3]*cc(q)+v[4]*ss(q)+v[5]*(1+x^2)^p};
mon(f)={my(c=pollead(f),n=poldegree(f,x)); lift(c^(n-1)*subst(f,x,x/c))};
testF(Fpol,p,q,ntr)={my(nf=nfinit(Fpol), dF=valuation(nf.disc,2), e=poldegree(Fpol), tot=0, unr=0, vals=List());
  for(tr=1,ntr,
    my(v=vector(5,j,sum(k=0,e-1,(random(9)-4)*Mod(y,Fpol)^k)), f=lift(T(p,q,v)));
    if(poldegree(f,x)<2*p, next);
    if(#nffactor(nf,f)[,1]>1, next); tot++;
    my(g=rnfequation(nf,mon(f)), D=nfdisc([g,[2]]), r=valuation(D,2)-2*p*dF);
    listput(vals,r); unr+=(r==0));
  printf("F=%s (p,q)=(%d,%d): irreducible %d, unramified above 2: %d, excess v2 %s\n",Fpol,p,q,tot,unr,Vec(vals))};
setrand(3);
setrand(11); {foreach([y-1,y^2-2,y^2-5,y^2-6,y^2-10,y^2-17,y^4-2,y^2-3,y^2-7,y^2-11,y^2-19],F, testF(F,3,2,40));}
