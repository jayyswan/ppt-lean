\ Way-Around §9: 2-adic density of unramified sine settings over Q (random S in [-R,R]^5).
T(p,q,v)={my(cc(k)=real((1+I*x)^(p+k)*(1-I*x)^(p-k)), ss(k)=imag((1+I*x)^(p+k)*(1-I*x)^(p-k)));
  v[1]*cc(p)+v[2]*ss(p)+v[3]*cc(q)+v[4]*ss(q)+v[5]*(1+x^2)^p};
setrand(2);
srch(p,q,N,R)={my(tot=0,unr=0,ex=0);
 for(i=1,N, my(v=vector(5,j,random(2*R+1)-R), f=T(p,q,v)); if(poldegree(f)<2*p||!polisirreducible(f),next); tot++;
  my(D=nfdisc([f,[2]])); if(valuation(D,2)==0, unr++; if(!ex, ex=v)));
 print([p,q]," R=",R,": irreducible ",tot,", unramified at 2: ",unr," example ",ex)};
srch(1,0,300,20); srch(2,1,1500,64); srch(3,1,1500,64); srch(3,2,1500,64); srch(4,1,800,64);
\\ the squarefree S6 example of §9:
f=T(3,1,[23, 2, -7, -38, -32]); print(f); D=nfdisc(f); print(factor(D)); print(polsturm(f)); print(polgalois(polredbest(f)));
