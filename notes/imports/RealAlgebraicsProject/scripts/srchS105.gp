\\ Session 105: odd Engine S (5,q): A cos5θ + B sin5θ + C cos qθ + D sin qθ + E, E = A - (-1)^q C (root at θ = π),
\\ as a nonic in t = tan(θ/2). Search small integer (A,B,C,D) for Galois group inside PΓL(2,8).
allowed = Set([[1,1,1,1,1,1,1,1,1],[1,1,1,3,3],[1,2,2,2,2],[1,2,6],[1,1,7],[3,3,3],[9]]);
pr = primes([11,400]);
ok(f) = {
  my(g = f*denominator(content(f)), nt = 0);
  for(i=1,#pr, my(p=pr[i]);
    my(gp = g*Mod(1,p));
    if(poldegree(gp)<9 || poldisc(gp)==0, next);
    my(F = factormod(g,p)[,1], t = vecsort(apply(poldegree,F~)));
    if(!setsearch(allowed,t), return(0));
    nt++);
  nt >= 25;
}
w = 1 + I*t;
cs(k) = my(z = w^(2*k)); [real(z), imag(z)];
eng(A,B,C,D,q) = {
  my(z5 = cs(5), zq = cs(q), E = A - (-1)^q*C);
  my(f = A*z5[1] + B*z5[2] + (1+t^2)^(5-q)*(C*zq[1] + D*zq[2]) + E*(1+t^2)^5);
  subst(f, t, x);
}
\\ check degree
if(poldegree(eng(1,2,3,4,1))!=9, error("degree"));
cnt = 0; nh = 0;
{
for(A=-HMAX,HMAX, for(B=0,HMAX, for(C=-HMAX,HMAX, for(D=-HMAX,HMAX,
  if(gcd([A,B,C,D])!=1, next);
  for(q=1,4,
    f = eng(A,B,C,D,q);
    if(poldegree(f)!=9, next);
    cnt++;
    if(ok(f) && polisirreducible(f),
      G = polgalois(f); nh++;
      print([A,B,C,D,q,G,polsturm(f)])))))));
print("tested ", cnt, " hits ", nh);
}
