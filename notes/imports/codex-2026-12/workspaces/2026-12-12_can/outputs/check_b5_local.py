"""Check the B5 local certificates using only Python integers. Run without -O.
Field-list completeness uses PARI/GP padicfields, see b5-generate.gp.
"""
from itertools import product
from collections import Counter
from pathlib import Path
import json
assert __debug__
base = Path(__file__).resolve().parent
counts = {2:[1,7,2,59,2,47,2,1823,3], 3:[1,3,10,5,2,75,2,8,795],
          5:[1,3,2,7,26,7,2,11,3], 7:[1,3,4,5,2,12,50,8,7]}
types = [(8,), (7,1), (5,3), (4,4), (4,3,1), (9,), (6,3), (5,4), (3,3,3)]
def table(name):
    with (base/name).open() as f:
        for line in f:
            if line.strip(): yield json.loads(line)

def moments(f):
    # Power sums of the roots by Newton's identities.
    n = len(f)-1
    a = [n]
    for i in range(1,n):
        a.append(-i*f[n-i]-sum(a[j]*f[n-i+j] for j in range(1,i)))
    return a

def mul(a,b,f):
    n = len(f)-1
    c = [0]*(2*n-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j] += u*v
    for i in range(n-2,-1,-1):
        for j in range(n):
            c[i+j] -= c[i+n]*f[j]
    return c[:n]

def trace(a,s):
    return sum(x*y for x,y in zip(a,s))

def eval_forms(data,z,y,degree):
    t1=t2=t3=t5=0
    for f,s,c in data:
        a = [r[0]+r[1]*z+(r[2]*y if degree==9 else 0) for r in c]
        a2=mul(a,a,f)
        a3=mul(a2,a,f)
        t1+=trace(a,s)
        t3+=trace(a3,s)
        if degree==9: t5+=trace(mul(a2,a3,f),s)
        else: t2+=trace(a2,s)
    if degree==8:return 64*t3-24*t1*t2+2*t1**3
    return t3-t1**3,t5-t1**5

def interpolate(samples):
    # Convert forward differences to ascending coefficients.
    a=[0]*len(samples)
    basis=[1]
    d=1
    for i in range(len(samples)):
        c,r=divmod(samples[0],d)
        assert r==0
        for j,b in enumerate(basis):a[j]+=b*c
        basis=[x-i*y for x,y in zip([0]+basis,basis+[0])]
        d*=i+1
        samples=[v-u for u,v in zip(samples,samples[1:])]
    return a

def det(A):
    # Fraction-free elimination
    n=len(A)
    prev=sign=1
    for i in range(n-1):
        if not A[i][i]:
            j=next((j for j in range(i+1,n) if A[j][i]),None)
            if j is None:return 0
            A[i],A[j]=A[j],A[i]
            sign=-sign
        p=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                A[j][k],r=divmod(A[j][k]*p-A[j][i]*A[i][k],prev)
                assert r==0
        prev=p
    return sign*A[-1][-1]

def evaluate(data,z,degree):
    if degree==8:return eval_forms(data,z,0,8)
    f,g=zip(*(eval_forms(data,z,y,9) for y in range(6)))
    f=interpolate(f[:4])
    g=interpolate(g)
    assert f[-1]*g[-1]!=0
    return det([[0]*i+a+[0]*(8-len(a)-i) for a in (f,g) for i in range(9-len(a))])

def check():
    fields=dict(table("b5-fields.jsonl"))
    missing=set()
    for p,ct in counts.items():
        assert list(map(len,fields[p]))==ct
        for n,fs in enumerate(fields[p],1):
            assert all(len(f)==n+1 and f[-1]==1 for f in fs)
            assert len(set(map(tuple,fs)))==len(fs)
        for ns in types:
            for ix in product(*(range(1,ct[n-1]+1) for n in ns)):
                if all(ns[i]!=ns[i+1] or ix[i]<=ix[i+1] for i in range(len(ns)-1)):
                    missing.add((p,ns,ix))
    summary=Counter()
    maxm=0
    for p,ns,ix,(coords,t,m) in table("b5-certs.jsonl"):
        missing.remove((p,tuple(ns),tuple(ix)))
        size=sum(ns)
        assert size in (8,9) and m>=0 and len(coords)==len(ns)
        data=[]
        for n,i,c in zip(ns,ix,coords):
            f=fields[p][n-1][i-1]
            assert len(c)==n and all(len(r)==size-6 for r in c)
            data.append((f,moments(f),c))
        R=evaluate(data,t,size)
        assert R%p**(2*m+1)==0
        step=p**(m+1)
        delta=evaluate(data,t+step,size)-R
        # delta / step = R'(t) mod p^(m+1)
        assert delta%p**(2*m+1)==0 and delta%p**(2*m+2)!=0
        summary[p,size]+=1
        maxm=max(m,maxm)
    assert not missing
    print('Checked (p,dimension):',sorted(summary.items()))
    print('Total',sum(summary.values()),'max derivative valuation',maxm)
if __name__=="__main__":check()
