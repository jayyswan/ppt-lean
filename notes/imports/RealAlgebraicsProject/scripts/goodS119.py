from sympy import factorint
from fractions import Fraction as Fr
from math import gcd
def isnorm(n):  # positive integer, norm from Q(sqrt-3) iff v_p even for p = 2 mod 3
    if n<=0: return False
    return all(e%2==0 for p,e in factorint(n).items() if p%3==2)
good=[]
for b in range(1,40):
    for a in range(1,b):
        if gcd(a,b)!=1 or Fr(a,b)>=Fr(859,1000): continue
        q=7*a**4+14*a**3*b+12*a**2*b**2+2*a*b**3+b**4
        if isnorm(q*(2*a+b)*b): good.append(Fr(a,b))
print(len(good),[str(x) for x in good[:40]])
