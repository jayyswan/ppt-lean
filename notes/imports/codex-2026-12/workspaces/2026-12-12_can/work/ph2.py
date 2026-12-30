import sympy as S
t,c=S.symbols('t c')
D=1+t*t
X=t*((t*t-3)*D+3*c)
Y=t*t*D+c
B=[X**2,X*Y,Y**2,X*D,Y*D,D**2]
for k in [1,10,100,1000,10000,100000]:
 W=k*((X+50*Y-375*D)**2-625*D**2)+X**2
 P=S.Poly(W.subs(c,10),t)
 N=P.as_expr()
 if P.count_roots()==10:break
print('k',k,P)
print(S.nroots(P))
V=[z.subs(c,10) for z in B+[W.diff(c)]]+[N.diff(t),t*N.diff(t),t*t*N.diff(t)-10*t*N]
def row(p):return [S.Poly(p,t).nth(i) for i in range(11)]
M=S.Matrix([row(v) for v in V])
print('rank',M.rank())
R=S.symbols('R')
E=S.Poly(sum(b*(t**j-R**j)/(t-R) for j,b in enumerate(row(N))).cancel(),t)
print('det gcd',S.gcd(N,sum(x*y for x,y in zip(M.nullspace()[0],row(E.as_expr()))).subs(R,t)))
print(S.factorint(int(P.discriminant())))
