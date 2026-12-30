import sympy as s
X,t=s.symbols('X t')
for prime in [11,13,17,23,29,31]:
 n=3*prime
 H=[s.S.One,2]
 while len(H)<n: H.append(s.expand(2*H[-1]-(1+t*t)*H[-2]))
 D=sum(H[j]*X**(n-2-j) for j in range(n-1))
 assert s.expand((X**2-2*X+1+t**2)*D-X**n+H[-1]*X-(1+t**2)*H[-2])==0
 assert s.binomial(n,prime)%prime==3
 assert all(s.binomial(n,j)%prime==0 for j in range(1,prime))
 print(n,'ok')
