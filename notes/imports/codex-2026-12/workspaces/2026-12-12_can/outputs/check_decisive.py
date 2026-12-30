"""Checks for decisive-curves.md, standard Python 3.10+, run without -O."""
from math import factorial as f, gcd
from itertools import permutations


def inv_match(length,r):
    # Match the first cycle internally if it is even, or to another cycle.
    if r==0:return 1
    return (inv_match(length,r-1) if length%2==0 else 0)+(length*(r-1)*inv_match(length,r-2) if r>=2 else 0)

def genus(m,labelled):
    n=2*m
    D=f(n)//(2**m) if labelled else f(n)//(2**m*f(m))
    fixed=D//(n-1)
    if labelled: S=D+f(m)
    else:
        S=sum(inv_match(n//gcd(n,i),gcd(n,i)) for i in range(n))
    assert S%n==0 and fixed*(n-1)==D
    cycles=[S//n,fixed,(D+fixed)//2]
    assert (D-sum(cycles))%2==0
    return D,cycles,1+(D-sum(cycles))//2

def real(m):
    # Labels at t<0, transported through infinity and the critical value.
    def flip(a,c):return tuple(a[(c-i)%m] for i in range(m))
    seen=set()
    count=0
    for a in permutations(range(m)):
        if a in seen:continue
        count+=1
        stack=[a]
        group=set()
        while stack:
            b=stack.pop()
            if b in group:continue
            group.add(b)
            stack.extend((flip(b,0),flip(b,1)))
        assert len(group)==2*m and len(set(b[0] for b in group))==m
        assert not group.intersection(seen)
        seen.update(group)
    return count

def shapes(q):
    return [(q,r,list(range(q*r,31))) for r in range(2,30//q+1,2)]
for m in [5,9]:
    print('m',m)
    for labelled in (True,False):print('labelled',labelled,genus(m,labelled))
    print('real components',real(m))
    print('gonality bounds labelled and unlabelled',*[(f(2*m-2)+2*2**m*d-1)//(2*2**m*d) for d in (1,f(m))])
    for q in ([5,6,10,12,15] if m==5 else [9]):
        print('q, block size, allowed exponents by size only',shapes(q))
assert genus(5,True)[2]==13225 and genus(5,False)[2]==106
print('N satisfying bad-prime test through 24218', [N for N in range(2,24219) if N*(N-1)%24217==0])

