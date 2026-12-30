\\ Session 105: fact-7 members T_9 + a T_q + c with a, c in Q(sqrt d), d = DD; Frobenius filter at split primes.
allowed = Set([[1,1,1,1,1,1,1,1,1],[1,1,1,3,3],[1,2,2,2,2],[1,2,6],[1,1,7],[3,3,3],[9]]);
PR = List(); forprime(p=11,700, if(kronecker(DD,p)==1, listput(PR,[p, lift(sqrt(Mod(DD,p)))])));
T9 = polchebyshev(9); Tq = vector(8,k,polchebyshev(k));
\\ f = T9 + (a1+a2 w) Tq + (c1+c2 w), w = sqrt(DD); test mod (p, w - s)
ok(a1,a2,c1,c2,q,D) = {
  my(nt=0);
  for(i=1,#PR, my(p=PR[i][1], s=PR[i][2]);
    if(D%p==0, next);
    my(A = Mod(a1+a2*s,p)/D, C = Mod(c1+c2*s,p)/D, g = T9*Mod(1,p) + A*Tq[q] + C);
    if(poldisc(g)==0, next);
    my(t = vecsort(apply(poldegree, factormod(lift(g),p)[,1]~)));
    if(!setsearch(allowed,t), return(0)); nt++);
  nt >= 25;
}
cnt=0; nh=0;
{
for(D=1,DM, R=3*D;
 for(a1=-R,R, for(a2=-R,R, for(c1=-R,R, for(c2=-R,R,
  if(a2==0 && c2==0, next);
  if(gcd([a1,a2,c1,c2,D])!=1, next);
  foreach([1,2,4,5,7,8], q, cnt++;
    if(ok(a1,a2,c1,c2,q,D), nh++; print([DD,D,a1,a2,c1,c2,q]))))))));
print("d=",DD," tested ",cnt," hits ",nh);
}
