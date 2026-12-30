from sympy import *
from itertools import combinations
from math import comb
t,h,r,c=symbols('t h r c')
fc=[4077,-53271,-18095,113892,3899,-29942,-839,1996,90,1]
def cols(fc,h):
    z=[sum(fc[i]*comb(i,j)*h**(i-j) for i in range(j,10)) for j in range(10)]
    def rel(a):
        E,D,C,B,A=a[1::2]
        def e(j):return sum(a[2*i]*comb(i,j)*(-r)**(i-j) for i in range(j,6))
        return [C-4*A*c+6*A*r*r+B*r,D-4*A*c*r+8*A*r**3-3*B*c+5*B*r*r,E-3*A*(c*c-r**4)-3*B*r*(c-r*r),e(0)-c*c*e(4),e(1)-c*(e(3)+3*c*e(5))]
    return rel([0]+z),rel(z+[0])
def minors(a,b):
    return [a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(5),2)]
if __name__=='__main__':
 p=31
 for H in [1,0]:
    a,b=cols([0]*9+[1],H)
    print('infty',H,groebner(minors(a,b),r,c,modulus=p,order='grevlex'),flush=True)
 a,b=cols(fc,h)
 print('start',flush=True)
 pol=[Poly(x,h,r,c,modulus=p).as_expr() for x in minors(a,b)]
 print([len(f.as_ordered_terms()) for f in pol],flush=True)
 G=groebner(pol,c,r,h,modulus=p,order='grevlex',method='f5b')
 print(len(G),str(G)[:500],flush=True)
