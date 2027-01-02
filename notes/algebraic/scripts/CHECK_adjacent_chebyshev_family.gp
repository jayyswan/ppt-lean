# Independent check of Audit-Sine-Settings §5 (adjacent Chebyshev family): irreducible, totally real,
# odd squarefree field discriminant, S_n (polgalois, n<=7). Control: random A,B mostly fail. Run: gp -q FILE < /dev/null
C(j)=polchebyshev(j,1,x/2)*2;
\\ check C_j(z+1/z)=z^j+z^-j
if(subst(C(7),x,z+1/z)-(z^7+z^-7)!=0,print("BAD C"));
test(n,A,B)={my(H=A*C(n)+B*C(n-1),K,d,f,g,ok);
 if(!polisirreducible(H),return([n,A,B,"REDUCIBLE"]));
 d=nfdisc(H); f=factor(abs(d));
 ok=(d%2!=0)&&issquarefree(abs(d));
 g=if(n<=7,polgalois(H)[1],-1);
 [n,A,B,polsturm(H)==n,ok,g,n!]};
bad=0;cnt=0;
{for(n=5,12, my(m=2*n-1,P=factor(m)[,1]);
  for(li=1,#P, my(l=P[li],oth=prod(k=1,#P,if(P[k]==l,1,P[k])));
   for(r=1,3, my(A=l^r);
    forstep(B=oth,A-1,2*oth, if(B%2==0||gcd(B,n*l)!=1, next);
      my(t=test(n,A,B)); cnt++;
      if(t[4]!=1||t[5]!=1||(t[6]>0&&t[6]!=t[7]), bad++; print("FAIL ",t));
      if(cnt>400,break(3))))));
 print("sample ",test(7,13,1)," ",test(9,17,1));print("tested ",cnt," failures ",bad)}
\\ control: break a hypothesis (B even, or B not divisible by other primes)
{my(c=0,f=0); for(n=5,10, for(A=3,40, for(B=1,A-1, my(H=A*C(n)+B*C(n-1)); if(!polisirreducible(H),next); my(d=nfdisc(H)); c++; if(d%2==0||!issquarefree(abs(d)),f++)))); print("control random A,B: ",c," non-squarefree-or-even ",f)}
