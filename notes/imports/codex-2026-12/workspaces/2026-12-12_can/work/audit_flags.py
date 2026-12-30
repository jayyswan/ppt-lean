import sympy as s
from check_seven import equations, matrices
from math import comb
a,w,p,y,v,u,r,h,t,z,b=s.symbols('a w p y v u r h t z b')
E=equations(a,w,p,y,v,u)
M,T,N=matrices(a,w,p,y,v,u)
def H(m,X):
 return sum(comb(m,2*k)*a**(m-2*k)*X**k for k in range(m//2+1))
def eq(x,y):
 assert s.expand(x-y)==0, (x,y)
for i in range(7):eq(E[i],H(i+1,w))
J=H(5,w+r)/5
C=H(7,w+r)/7
def pol(A,i):
 return s.expand(A).coeff(r,i)/comb(s.degree(A,r),i)
j=pol(J,1)
f=3*pol(C,2)
c=3*pol(C,1)
eq(pol(J,2),a);eq(pol(C,3),a)
l=E[7:]
for d in [p,y]:
 for e in [d,a*d,j*d,c*d]:eq(l.pop(0),e)
for d in [p*p,p*y,y*y]:
 for e in [a*d,f*d]:eq(l.pop(0),e)
for d in [p**3,p*p*y,p*y*y,y**3]:eq(l.pop(0),a*d)
for d in [v,u]:
 for e in [d,a*d,j*d,f*p*d,a*p*d,a*y*d,a*p*p*d,a*p*y*d,a*y*y*d]:eq(l.pop(0),e)
for d in [v*v,v*u,u*u]:
 for e in [a*d,a*p*d]:eq(l.pop(0),e)
assert not l
q=s.diff(H(4,w),w)/2
g=s.diff(H(6,w),w)/3
for x,b in zip([1,a,a*p,a*y,a*p*p,a*p*y,a*y*y,a*v,a*p*v,a*u,a*p*u,j,f*p]+[v*f*y,u*f*y,v*c,u*c]+[p*q,y*q,p*g,y*g],M+T+N,strict=True):eq(x,b)
print("All 49 trace/flag terms and 21 matrix entries agree with direct polarization.")
