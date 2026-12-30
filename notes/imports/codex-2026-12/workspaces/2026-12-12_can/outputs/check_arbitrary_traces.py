"""Finite checks for arbitrary-traces.md. Run without -O. No dependencies."""
from math import comb
from collections import Counter

def dimension(k,b):
    # The second-child path dominates all children by multiplicity.
    counts=[0]+[1]*k
    high=0
    steps=0
    while True:
        high=max(high,sum((i+1)*c for i,c in enumerate(counts)))
        d=len(counts)-1
        if d==1:break
        counts[d]-=1
        for j in range(d-1,0,-1):
            counts[j]+=counts[j+1]
        if d>b:
            for j in range(1,d-1):
                counts[j]+=1
        if not counts[-1]:counts.pop()
        steps+=1
    return steps,high,1+k*comb(high+1,2)

def verify_tree(k,b,N):
    stats=Counter()
    def node(data):
        assert len(set(a for d,a in data))==len(data)
        assert all(0<a<N for d,a in data)
        data=sorted(data)
        stats["nodes"]+=1
        stats["max_width"]=max(stats["max_width"],sum(1+d for d,a in data))
        if not data or data[-1][0]==1:return
        d,a=data[-1]
        stats[d]+=1
        # Insist on distinct nonzero residues for the entire list (5).
        for s in range(1,N):
            weights=[(p+j*s)%N for m,p in data for j in range(m+1)]
            if 0 not in weights and len(set(weights))==len(weights):break
        else:raise ArithmeticError("no greedy shift at N="+str(N))
        first=[(m,(p+m*s)%N) for m,p in data[:-1]]
        second=[(m-j,(p+j*s)%N) for m,p in data[:-1] for j in range(m)]
        if d>b:second.extend((d-j,(a+j*s)%N) for j in range(2,d))
        node(first)
        node(second)
    node([(j,j) for j in range(1,k+1)])
    assert stats["max_width"]==dimension(k,b)[1]
    return stats

if __name__=="__main__":
    for k in range(4,8):
        for b in [4,8]:
            print("k,b",k,b,"steps, width, sufficient N",dimension(k,b))
    for k,b,N in [(5,4,4095),(5,8,511)]:
        print("k,b,N",k,b,N,verify_tree(k,b,N))

