\\ tri107.gp (session 107 audit of S91.2 / S92.2): the twisted trinomial curve C_E.
\\ (1) Newton: roots of x^n + x + b have p_k = 0 (k <= n-2), p_{n-1} = -(n-1); (2) real-root counts;
\\ (3) Galois group S_n over Q for sample b; (4) genus of the S_n-closure of x^n + x by Riemann-Hurwitz.
for(n=9,12, b='b; v=polsym(x^n+x+b, n); \
  print("n=",n," power sums p_1..p_n: ", vector(n,k,v[k+1])));
for(n=9,12, cnt=Set(vector(401,i, polsturm(x^n+x+(i-201)/400))); \
  print("n=",n," real-root counts for b in [-1/2,1/2]: ", cnt, "  at b=0: x(x^(n-1)+1) -> ", polsturm(x^(n-1)+1)+1));
for(n=9,11, for(j=1,3, b=[1/7,3,-5/11][j]; f=x^n+x+b; \
  if(polisirreducible(f), print("n=",n," b=",b," group ", polgalois(f)[4]))));
g(n) = 1 + n!/2*((n-1)/2 + (n-1)/n - 2);
print("genus of S_n closure: n=9 ", g(9), ", n=10 ", g(10));
\\ critical values of -(x^n+x) distinct (simple branching)
for(n=9,12, c=polroots(n*x^(n-1)+1); cv=vector(#c,i,-(c[i]^n+c[i])); \
  m=vecmin(concat(vector(#cv,i,vector(#cv,j,if(i<j,abs(cv[i]-cv[j]),1e9))))); print("n=",n," min gap of critical values ", m));
quit
