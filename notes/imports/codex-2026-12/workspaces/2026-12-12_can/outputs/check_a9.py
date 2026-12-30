"""Exact proof and drawing instructions for LMFDB 9.9.11729467378561.1.
Run with python check_a9.py. Requires only SymPy.
"""
from sympy import symbols, Matrix, Poly, Rational, eye, ZZ, resultant, QQ
X,T=symbols('X T')
f=Poly(X**9-16*X**7-8*X**6+69*X**5+57*X**4-61*X**3-61*X**2-8*X+1,X)
U=(251-540*X-5131*X**2+71*X**3+5045*X**4+414*X**5-1186*X**6-69*X**7+78*X**8)/25
E=X**5-1846*X**4+823997*X**3-119035908*X**2+3839687737*X-6597358650
a=-11639538
b=4041291835
def need(ok):
    if not ok: raise ArithmeticError("certificate failed")
need(f.is_irreducible and f.count_roots()==9)
need(f.discriminant()==5**10*11729467378561==(5**5*37*151*613)**2)
for p,want in [(3,[9]),(19,[1,1,7]),(53,[2,3,4])]:
    fac=f.set_modulus(p).factor_list()[1]
    need(sorted(g.degree() for g,m in fac if m==1)==want)
H=Poly(resultant(f.as_expr(),T-U,X),T,domain=ZZ)
need(H.is_irreducible and H.count_roots()==9)
G=H*Poly(T-18,T)
need(G.as_expr()==E.subs(X,T**2)+a*T**3+b*T)
M=eye(9)[:,1:].row_join(Matrix([-f.nth(i) for i in range(9)]))
A=sum((Poly(U,X).nth(j)*M**j for j in range(9)),Matrix.zeros(9))
need(A.trace()==-18 and (A**3).trace()==(-18)**3 and (A**5).trace()==(-18)**5)
W=Matrix.hstack(*[(A**j)[:,0] for j in range(9)])
inv=W.inv()*eye(9)[:,1]
V=sum(inv[j]*T**j for j in range(9))
need(Poly(V.subs(T,U)-X,X,domain=QQ).rem(f.set_domain(QQ)).is_zero)
need(Poly(f.as_expr().subs(X,V),T,domain=QQ).rem(H.set_domain(QQ)).is_zero)
print('Inverse polynomial V(T) =',V)
print('Graph of E(X) =',E)
windows=[]
for (l,r),mult in G.intervals(eps=Rational(1,10**14)):
    if l==r:
        need(l==18 and H.eval(l)!=0)
        continue
    need(mult==1 and l*r>0 and G.count_roots(l,r)==1)
    L=R=0
    for c in reversed(list(inv)):
        vals=[x*y+c for x in (L,R) for y in (l,r)]
        L,R=min(vals),max(vals)
    need(f.count_roots(L,R)==1)
    j=f.count_roots(None,L)+1
    def point(t):return Matrix([t**2,-a*t**3-b*t])
    def velocity(t):return Matrix([2*t,-3*a*t**2-b])
    Q=[point(l),point(l)+(r-l)*velocity(l)/3,point(r)-(r-l)*velocity(r)/3,point(r)]
    for h in map(Rational,['0','1/3','2/3','1']):
        need((1-h)**3*Q[0]+3*h*(1-h)**2*Q[1]+3*h*h*(1-h)*Q[2]+h**3*Q[3]==point(l+h*(r-l)))
    windows.append((j,(l,r),[tuple(v) for v in Q]))
need(sorted(j for j,_,_ in windows)==list(range(1,10)))
for j,w,ctrl in sorted(windows):
    print('Root',j,'t in',w,'Bezier',ctrl)
print("A9 certificate and all nine drawings verified.")
