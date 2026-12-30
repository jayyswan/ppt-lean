# Cycle types of PGammaL(2,8) acting on P^1(F_8) (exact, brute force).
from itertools import product
# F_8 = F_2[w]/(w^3+w+1), elements as ints 0..7 (bit i = coeff of w^i)
def mul(a,b):
    r=0
    for i in range(3):
        if b>>i&1: r^=a<<i
    for i in (4,3):
        if r>>i&1: r^=0b1011<<(i-3)
    return r
inv={a:[b for b in range(1,8) if mul(a,b)==1][0] for a in range(1,8)}
INF=8
def mob(m,x,frob):
    a,b,c,d=m
    if frob and x!=INF: x=mul(x,x) if frob==1 else mul(mul(x,x),mul(x,x))
    if x==INF: num,den=a,c
    else: num,den=mul(a,x)^b, mul(c,x)^d
    if den==0: return INF
    return mul(num,inv[den])
types={}
for m in product(range(8),repeat=4):
    a,b,c,d=m
    if mul(a,d)^mul(b,c)==0: continue
    for f in (0,1,2):
        perm=[mob(m,x,f) for x in range(9)]
        seen=set(); ct=[]
        for s in range(9):
            if s in seen: continue
            l=0;y=s
            while y not in seen: seen.add(y); y=perm[y]; l+=1
            ct.append(l)
        key=(f,tuple(sorted(ct,reverse=True)))
        types[key]=types.get(key,0)+1
for k in sorted(types): print(k, types[k])
