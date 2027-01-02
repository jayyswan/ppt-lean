\\ Control for Way-Around §8: how often does a random integral sine
\\ equation  A cos p th + B sin p th + C cos q th + D sin q th + E = 0
\\ give, in t = tan(th/2), an irreducible polynomial with squarefree
\\ field discriminant? (rule 2(c), exploratory)
T(p,q,A,B,C,D,E)={my(z=Mod((1+I*t),1)); \\ e^{ik th} = ((1+it)/(1-it))^k
  my(c(k)=real(((1+I*t)^k*(1-I*t)^(2*p-k))), s(k)=imag(((1+I*t)^k*(1-I*t)^(2*p-k))));
  \\ (1+t^2)^p cos k th = Re((1+it)^{p+k}(1-it)^{p-k}) 
  my(cc(k)=real((1+I*t)^(p+k)*(1-I*t)^(p-k)), ss(k)=imag((1+I*t)^(p+k)*(1-I*t)^(p-k)));
  A*cc(p)+B*ss(p)+C*cc(q)+D*ss(q)+E*(1+t^2)^p};
{
setrand(1);
foreach([[3,1],[3,2],[4,1],[4,3],[5,2]],pq,
 my(p=pq[1],q=pq[2],tot=0,irr=0,sq=0,full=0,sqfull=0);
 for(trial=1,60,
  my(v=vector(5,i,random(41)-20), f);
  if(v[1]==0 && v[2]==0, next);
  f=T(p,q,v[1],v[2],v[3],v[4],v[5]); if(poldegree(f)<2*p, next);
  tot++; if(!polisirreducible(f), next); irr++;
  my(g=polredbest(f), D=nfdisc(g), s=issquarefree(D), G=if(2*p<=11,polgalois(g)[1],0));
  sq+=s; full+=(G==(2*p)!); sqfull+=(s && G==(2*p)!));
 print("(p,q)=",pq,": tried ",tot,", irreducible ",irr,", squarefree disc ",sq,", full group ",full,", both ",sqfull));
}
