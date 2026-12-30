from sympy import *
from random import Random
x,y=symbols('x y')
rng=Random(427)
def eqs(W):
 z = [a+x*b+y*c for a,b,c in W]
 m = [sum(u**i for u in z).expand() for i in range(2,6)]
 a,b,c,d=m
 return (6*c-a**2).expand(),(18*d-5*a*b).expand()
def gen():
 for _ in range(500):
    w=[[rng.randrange(-4,5) for i in range(3)] for j in range(8)]
    w.append([-sum(a) for a in zip(*w)])
    q,g=eqs(w)
    r=Poly(resultant(q,g,y),x).primitive()[1]
    if r.degree()!=20 or not r.is_sqf:continue
    if r.count_roots()%4==0:
        print(w,r.count_roots(),flush=True);return
        print('intervals',r.intervals())
        print('galois')
        kinds={}
        for p in primerange(7,1000):
            if r.LC()%p==0:continue
            fa=r.set_modulus(p).factor_list()[1]
            if any(m>1 for _,m in fa):continue
            shape=tuple(sorted(a.degree() for a,m in fa))
            if shape in [(20,),(1,19)] or 2 in shape and len([a for a in shape if a%2==0])==1:
                kinds.setdefault(shape,p)
            if (20,) in kinds and (1,19) in kinds and len(kinds)>2:break
        print(kinds)
        return
if __name__=='__main__':gen()
