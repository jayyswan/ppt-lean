"""Independent check of the sparse disk bound (6) in Audit-Sine-Settings §4.1:
v_l of divided differences of binom(X,j) on <=5 nodes is >= -L_l(j); and the caps 34 (l=2), 14 (l=3)."""
import random, sys
from fractions import Fraction as Q
from math import comb
def v(x,l):
    if x==0: return 10**9
    x=Q(x); n,d=x.numerator,x.denominator; k=0
    while n%l==0: n//=l;k+=1
    while d%l==0: d//=l;k-=1
    return k
def L(j,l):
    s=0;M=l
    while M<=j: s+=min(4,j//M); M*=l
    return s
def dd(nodes,f):
    # divided differences f[m1..m_{d+1}] for d=0..len-1
    vals=[Q(f(m)) for m in nodes]; out=[vals[0]]; cur=vals
    for d in range(1,len(nodes)):
        cur=[(cur[i+1]-cur[i])/(nodes[i+d]-nodes[i]) for i in range(len(cur)-1)]
        out.append(cur[0])
    return out
random.seed(1); worst={}
viol=0; tests=0
for trial in range(6000):
    l=random.choice([2,3,5])
    kind=random.random()
    if kind<0.4: nodes=random.sample(range(0,200),5)
    else:
        e=random.randint(3,25); nodes=sorted(set([random.randint(-3,3)*l**e+random.randint(0,3)*l**random.randint(0,e) for _ in range(5)]))
        if len(nodes)<5: continue
    random.shuffle(nodes)
    for j in range(0,80):
        f=lambda m:comb(m,j) if m>=0 else (-1)**j*comb(j-m-1,j)
        for d,c in enumerate(dd(nodes,f)):
            tests+=1
            if v(c,l)< -L(j,l):
                viol+=1
                if viol<5: print("VIOL",l,nodes,j,d,v(c,l),-L(j,l))
            worst[(l,j)]=min(worst.get((l,j),0),v(c,l))
print("tests",tests,"violations",viol)
for l in (2,3,5,7):
    bad=[j for j in range(0,200000) if j/2-L(j,l)<=2]
    print(l,"max j with j/2-L<=2:",max(bad))
