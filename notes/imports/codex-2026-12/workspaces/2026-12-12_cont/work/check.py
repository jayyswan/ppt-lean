from itertools import product
from fractions import Fraction as Q
# Track multiplication by theta or 1+theta via the companion matrix.
def power26(c):
    x,y,z=1,0,0
    for _ in range(26):
        x,y,z=c*x+z, x+c*y-2*z, y+c*z
    return tuple(t%9 for t in (x,y,z))
assert power26(0)==(1,6,0) and power26(1)==(7,6,3)
assert all((n**3+2*n-1)%3 for n in range(3))
assert all(((2*i+2*j)%3,j%3)!=(0,0) for i,j in product(range(3),repeat=2) if i or j)
print("Two unit tests mod 9",power26(0),power26(1))
S=[(i+3)%27 for i in range(27)]
A=[(i+1)%3 if i<3 else i for i in range(27)]
def comp(f,g): return [f[i] for i in g]
def cube(f): return comp(comp(f,f),f)
x,y=cube(S),cube(comp(A,S))
assert comp(x,y)!=comp(y,x)
i=next(i for i in range(27) if comp(x,y)[i]!=comp(y,x)[i])
print("Distinct images",i,comp(x,y)[i],comp(y,x)[i])
# Enumerate the two-coordinate character group by explicit multiplication.
from collections import deque
start=tuple(range(27))
seen={start}; todo=deque(seen)
while todo:
    f=todo.popleft()
    for g in (S,A):
        h=tuple(comp(f,g))
        if h not in seen: seen.add(h);todo.append(h)
assert len(seen)==3**9*9
print("Permutation group order",len(seen))
for p in [3,5,7,11,13]:
    for a in range(2,13):
        def psi(h):return min(a-r+p**r*h for r in range(a+1))
        for k in range(2,a+1):
            d=Q(1,p**(k-1)*(p-1))
            upper=p*d
            assert psi(upper)-upper>psi(d)
            b=d+d/(p**(k-1)-1)
            assert b<2*d and b<min(p*d,1+d)
            assert psi(b)-b==psi(d)
print("Breakpoint checks passed")
