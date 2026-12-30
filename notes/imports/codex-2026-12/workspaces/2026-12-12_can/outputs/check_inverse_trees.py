"""Finite input checks for inverse-trees.md. Requires Python 3 and SymPy."""
from sympy import Poly, Rational, symbols, discriminant, diff, isprime

x,Y,u=symbols('x Y u')
F=16*x**9-576*x**7+6264*x**5-20496*x**3+16641*x
G=x**9-64*x
tF=Rational(1036,229)
tG=Rational(2,67)
def verify(b):
    if not b: raise ArithmeticError('Check failed')
def rational_mod(t,p):
    return int(t.p)*pow(int(t.q),-1,p)%p
def shape(f,t,p,want):
    h=Poly(f-t,x,modulus=p)
    verify(h.degree()==9)
    L=h.factor_list()[1]
    verify(all(m==1 for _,m in L))
    verify(sorted(a.degree() for a,m in L)==want)
    print(p,t,want)
def fixed(f,t,p,a,want):
    verify(rational_mod(t,p)==a%p and (f.subs(x,a)-a)%p==0)
    shape(f,a,p,want)
def branch(f,p,a,b,want):
    verify((b-a)%p and (f.subs(x,b)-a)%p==0)
    shape(f,b,p,want)
def interval(f,points,B):
    vals=[f.subs(x,j) for j in points]
    verify(all(y*(-1)**(i+1)>B for i,y in enumerate(vals)))
    verify(points==sorted(points) and -B<=points[0] and points[-1]<=B)
    print(vals)
for f,t in [(F,tF),(G,tG)]:
    p=int(t.q)
    verify(isprime(p) and int(t.p)%p!=0 and Poly(f,x).LC()%p!=0)
    verify(0<t<(5 if f==F else 3))
Q=16*u**4-576*u**3+6264*u**2-20496*u+16641
verify((F-x*Q.subs(u,x*x)).expand()==0)
C=(Y**2-80000*Y+256*1749154)*(Y**2+80000*Y+256*1749154)
verify(
       (discriminant(F-Y,x)-(16**4*3**9*C)**2).expand()==0)
interval(F,[-5,-4,-3,-Rational(3,2),-1,1,Rational(3,2),3,4,5],5)
interval(G,[-3,-1,1,3],3)
verify(diff(G,x)==9*x**8-64)
fixed(F,tF,11,-1,[1,1,7])
fixed(F,tF,191,-23,[1,3,5])
fixed(F,tF,7,0,[1,1,1,3,3])
branch(F,7,0,3,[9])
fixed(G,tG,29,-3,[1,1,2,5])
branch(G,29,-3,-5,[1,2,6])
for k in (1,2):
    for f,t,count in [(F,tF,9),(G,tG,3)]:
        # Count the actual preimages for the first two levels via isolation.
        verify(Poly(f,x).degree()==9)
        poly=x
        for _ in range(k):poly=f.subs(x,poly).expand()
        verify(len(Poly(poly-t,x).intervals())==count**k)
print('All exact checks passed.')

