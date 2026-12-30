"""Degree-105 odd-trace sections attached to the critical squares."""

from math import prod, factorial
from itertools import product
from functools import lru_cache
from flint import nmod_mat, nmod_poly
from legendre_shears import critical, sp
from odd_traces import triples
from power_inversion import factor_pattern


@lru_cache(None)
def mon(k):
    return [(*q, i) for i in range(k+1) for q in triples(k-i)]


def data(f,kind,p):
    x = nmod_poly([0,1],p)
    fp = f.derivative()
    def trace(a):
        return int(((a*fp)%f)[10])
    if kind == "quartic":
        coords = [11*x**i-trace(x**i) for i in range(1,5)]
    if kind == "padded":
        coords = [x,x*x,x**3,x**0]
    if kind == "weights":
        w = fp.xgcd(f)[1]
        coords = [(w*x**i)%f for i in range(4)]
    tail = [-trace(a) for a in coords]
    assert kind == "padded" or not any(tail)
    powers = [[a.pow_mod(i,f) for i in range(8)] for a in coords]
    for k in (3,5,7):
        eq = {}
        for e in mon(k):
            v = trace(prod(P[i] for P,i in zip(powers,e)))
            v += prod(pow(a,i,p) for a,i in zip(tail,e))
            v *= factorial(k)//prod(factorial(j) for j in e)
            eq[e] = v%p
        yield k,eq


def section(f,kind,p,col=0,chart=3):
    idx = {v:i for i,v in enumerate(mon(13))}
    rows = []
    for k,eq in data(f,kind,p):
        if chart!=3:
            def swap(e):
                a = list(e)
                a[chart],a[3] = a[3],a[chart]
                return tuple(a)
            eq = {swap(e):v for e,v in eq.items()}
        for m in mon(13-k):
            row = [0]*560
            for a,t in eq.items():
                row[idx[tuple(x+y for x,y in zip(a,m))]] = t
            rows.append(row)
    A = nmod_mat(rows,p)
    R,rank = A.rref()
    if rank != 455:
        return []
    piv = {}
    c = 0
    for i in range(rank):
        while not R[i,c]:
            c += 1
        piv[c] = i
        c += 1
    free = [i for i in range(560) if i not in piv]
    if free[0]<105:
        return []
    red = [[0]*105 for _ in range(560)]
    for j,i in enumerate(free):
        red[i][j] = 1
    for j,i in piv.items():
        red[j] = [(-int(R[i,k]))%p for k in free]
    assert not bool(A*nmod_mat(red,p))
    def shift(v):
        a = list(mon(13)[v])
        a[3] -= 1
        a[col] += 1
        return red[idx[tuple(a)]]
    M = nmod_mat([shift(v) for v in free],p)
    return factor_pattern(M.charpoly())


def test(n,kind,primes):
    h = critical(n)
    choices,large,odd = set(range(106)),False,False
    log = []
    for p in primes:
        f = nmod_poly([int(a.p)*pow(int(a.q),-1,p)%p
                       for a in reversed(h.all_coeffs())],p)
        assert sp.isprime(p) and f.gcd(f.derivative()).degree()==0
        pat = section(f,kind,p)
        if not pat:
            continue
        sizes = {0}
        for v in pat:
            sizes |= {t+v for t in sizes}
        after = (choices & sizes,large or any(52<q<=102 and sp.isprime(q) for q in pat),
                 odd or len(pat)%2==0)
        if after != (choices,large,odd):
            choices,large,odd = after
            log.append((p,pat))
        if choices=={0,105} and large and odd:
            break
    print(n,kind,log,"orbits",choices,"large",large,"odd",odd,flush=True)
    assert choices=={0,105} and large and odd and len(log)>=2


def inertia_test(n,kind):
    p = 107
    h = critical(n)
    f = nmod_poly([int(a.p)*pow(int(a.q),-1,p)%p
                   for a in reversed(h.all_coeffs())],p)
    assert sp.isprime(p) and f.gcd(f.derivative()).degree()==0
    for chart,col in [(3,0),(2,0),(1,0),(0,0),(3,1),(2,1),(1,1),(0,1)]:
        pat = section(f,kind,p,col,chart)
        if pat:
            print("prime 107",n,kind,"chart",chart,"coordinate",col,pat)
            return pat
    raise AssertionError("nonseparating place")


if __name__=="__main__":
    seen = set()
    for n,kind in product((23,24), ("quartic","padded","weights")):
        test(n,kind,sp.primerange(5003,5500))
        pat = tuple(inertia_test(n,kind))
        assert pat not in seen
        seen.add(pat)
