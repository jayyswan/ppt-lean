from sympy import *
import sys
sys.path.insert(0,'work')
from d20 import eqs
from mpmath import mp
mp.dps=55
from random import Random
x,y,t=symbols('x y t')
f=Poly(t**9-4*t**8-148*t**7+461*t**6+6268*t**5-13296*t**4-81715*t**3+88440*t**2+151202*t+1,t)
W=[[1,-4,3],[4,-3,4],[-2,0,-1],[-1,-3,0],[3,2,-4],[-4,0,1],[3,-4,-4],[2,-1,-4],[-6,13,5]]
def matrix_eqs(w):
 M=eye(9)[:,1:].row_join(Matrix([-f.nth(i) for i in range(9)]))
 U=[sum((w[i][j]*M**i for i in range(9)),zeros(9)) for j in range(3)]
 bases=[9*a-a.trace()*eye(9) for a in U]
 powers=[[eye(9)] for _ in range(3)]
 for i in range(3):
    for j in range(5):powers[i].append(powers[i][-1]*bases[i])
 def mom(n):
    return sum(binomial(n,i)*binomial(n-i,j)*x**i*y**j*(powers[1][i]*powers[2][j]*powers[0][n-i-j]).trace() for i in range(n+1) for j in range(n+1-i))
 a,b,c,d=map(mom,[2,3,4,5])
 return Poly(6*c-a*a,x,y).primitive()[1].as_expr(),Poly(18*d-5*a*b,x,y).primitive()[1].as_expr()
if __name__=='__main__':
 roots=[mp.mpf(str(a)) for a in nroots(f,n=50,maxsteps=200)]
 mat=mp.matrix([[a**i for i in range(9)] for a in roots])**-1*mp.matrix(W)
 for k in [9,10,11,12,13]:
    w=[[int(mp.nint(10**k*mat[i,j])) for j in range(3)] for i in range(9)]
    q,g=matrix_eqs(w)
    r=Poly(resultant(q,g,y),x).primitive()[1]
    print('k',k,'deg',r.degree(),'height',len(str(r.LC())),flush=True)
    if r.degree()!=20 or not r.is_sqf:continue
    print(r.count_roots(),r.intervals(),flush=True)
    if r.count_roots()==2:
        print(w)
        kinds={}
        for p in primerange(7,1200):
            if r.LC()%p==0:continue
            fa=r.set_modulus(p).factor_list()[1]
            if any(m>1 for _,m in fa):continue
            shape=tuple(sorted(a.degree() for a,m in fa))
            if shape in [(20,),(1,19)] or 2 in shape and len([a for a in shape if a%2==0])==1:kinds.setdefault(shape,p)
            if (20,) in kinds and (1,19) in kinds and len(kinds)>2:break
        print(kinds)
        break
