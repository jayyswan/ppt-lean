import sympy as S
from itertools import combinations
import numpy as np
from math import cos,pi
def mul(a,b):
 z=0
 while b:
    if b&1:z^=a
    b>>=1
    a<<=1
    if a&8:a^=11
 return z
def pw(a,n):
 z=1
 for _ in range(n):z=mul(z,a)
 return z
def tr(x):return x^pw(x,2)^pw(x,4)
def char(x):
 if x==0:return -1
 if x==1:return -2
 if not tr(pw(x,6)):return 0
 return 1
U=range(1,8)
D=np.array([[(-1)**tr(mul(a,b)) for a in U] for b in range(8)],dtype=int)
def matrix(chars):
 d=D.T@np.array(chars)
 return np.array([[d[pw(mul(a,b),4)-1] for a in U] for b in U])/8
M=matrix(list(map(char,range(8))))
lines=[(a-1,b-1,c-1) for a,b,c in combinations(U,3) if a^b==c]
def F(x):return sum(x[a]*x[b]*x[c] for a,b,c in lines)
def cov(x):return [F(x)]+[F(M@(x*v)) for v in D]
if __name__=='__main__':
 print(M,M@M)
 x=np.array(S.symbols('x:7'))
 y=cov(x)
 print(S.expand(sum(y)))
 for a in range(1,7):
    z=[S.expand(512*g.subs({v:0 for v in x[a:]})) for g in y]
    z=[S.Poly(g,*x[:a]).clear_denoms()[1].as_expr() for g in z]
    print('rank',a,z[:2])
    m=[sum(j**k for j in z) for k in range(2,6)]
    for g in [6*m[2]-m[0]**2,18*m[3]-5*m[0]*m[1]]:
        print(str(S.factor(g))[:155])
    if a==3:break
