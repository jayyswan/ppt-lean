"""Run with Python 3.10+ and SymPy. No external inputs."""
from sympy import Poly, Matrix, symbols, eye, ZZ, Rational
from math import gcd
import sys
X,T=symbols('X T')
# Voight Table 5, rows with no cubic subfield. f coefficients descending, u ascending.
cases=[
(9685993193, [1,0,-9,0,24,-2,-20,3,5,-1],[2,-1,-15,-1,23,0,-9,0,1]),
(11779563529,[1,0,-9,-2,22,5,-17,-4,4,1],[11,12,-74,-30,120,14,-52,-3,6]),
(16898785417,[1,-2,-7,11,18,-17,-19,6,7,1],[-9,-29,32,66,-41,-40,19,7,-3]),
(18625670317,[1,0,-9,-1,23,4,-19,-3,4,1],[2,11,-13,-21,8,9,-1,-1,0]),
(18756753353,[1,-3,-4,15,4,-22,-1,10,0,-1],[-2,-10,24,31,-30,-21,13,4,-2]),
(20370652633,[1,-2,-8,12,15,-17,-8,8,1,-1],[-27,-25,243,136,-465,-175,226,37,-26])]
def need(ok):
    if not ok: raise ArithmeticError("certificate failed")
def drawings(f,G,H,inv,a,b):
    """Generate one isolated Bezier crossing per conjugate, indexed by ordered roots of f."""
    print("Inverse, coefficients from constant upwards:",list(inv))
    windows=[]
    for (l,r),mult in G.intervals(eps=Rational(1,10000)):
        if l==r:
            need(H.eval(l)!=0)
            continue
        need(mult==1 and l*r>0 and G.count_roots(l,r)==1)
        # Bound the inverse over the window by interval Horner arithmetic.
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
        print("Root",j,"t in",w,"Bezier",ctrl)
def verify(D,fc,uc):
    f=Poly.from_list(fc,X,domain=ZZ)
    need(f.is_irreducible and f.count_roots()==9 and f.discriminant()==D)
    M=eye(9)[:,1:].row_join(Matrix([-c for c in fc[:0:-1]]))
    need(M.charpoly().all_coeffs()==fc)
    U=sum((c*M**i for i,c in enumerate(uc)),Matrix.zeros(9))
    s=U.trace()
    need(all((U**k).trace()==s**k for k in (3,5)))
    H=Poly.from_list(U.charpoly().all_coeffs(),T,domain=ZZ)
    G=H*Poly(T+s,T)
    E=[int(G.nth(j)) for j in range(10,-1,-2)]
    a,b=int(G.nth(3)),int(G.nth(1))
    need(G.as_expr()==(Poly.from_list(E,X).as_expr().subs(X,T**2)+a*T**3+b*T))
    W=Matrix.hstack(*[(U**j)[:,0] for j in range(9)])
    need(W.det()!=0)
    inv=W.inv()*eye(9)[:,1]
    need(sum((v*U**j for j,v in enumerate(inv)),Matrix.zeros(9))==M)
    print(D,'trace',s,'E',E,'a,b',a,b)
    if '--draw' in sys.argv:drawings(f,G,H,inv,a,b)
    return E,a,b
if __name__=='__main__':
    discprod=1
    for case,p,q in zip(cases,[41,59,43,37,89,13],[11,7,7,5,11,5],strict=True):
        verify(*case)
        D,fc,_=case
        need(gcd(discprod,D)==1)
        discprod*=D
        for r,want in [(p,[1,8]),(q,[2,7])]:
            need(D%r!=0)
            fac=Poly.from_list(fc,X,modulus=r).factor_list()[1]
            need(sorted(g.degree() for g,m in fac for _ in range(m))==want)
    print("Six certificates verified.")
