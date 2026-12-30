"""Exact determinantal test for shifted powers plus linear terms."""

import sys
from functools import lru_cache
from math import comb, ceil
from flint import nmod_mpoly_ctx, nmod_poly
import sympy as sp
from legendre_shears import critical

def columns(n,d,p,C):
    a,b = C.gens()
    one,zero = C.constant(1),C.constant(0)
    f = critical(n).clear_denoms()[1].primitive()[1]
    lead = int(f.LC()) % p
    assert lead
    coeff = [int(t)%p for t in f.all_coeffs()[::-1]]
    reduced = nmod_poly(coeff,p)
    assert reduced.gcd(reduced.derivative()).degree()==0
    G = [zero,b]+[comb(d,j)*(-a)**(d-j) for j in range(2,d+1)]
    g = [one]+[zero]*10
    out = []
    for k in range(1,7):
        v = [zero]*(11+d)
        for i,x in enumerate(g):
            for j,y in enumerate(G):
                v[i+j] += x*y
        for j in reversed(range(11,11+d)):
            if not v[j]:
                continue
            v[:j] = [x*lead for x in v[:j]]
            for i in range(11):
                v[i+j-11] -= v[j]*coeff[i]
        g = v[:11]
        out.append(g)
    return out


def solve(n,d,p):
    C = nmod_mpoly_ctx.get(("a","b"),p)
    one,zero = C.constant(1),C.constant(0)
    mat = columns(n,d,p,C)
    @lru_cache(None)
    def det(indices):
        if not indices:
            return one
        col = mat[len(indices)-1]
        return sum(((-1)**r*col[i]*det(indices[:r]+indices[r+1:])
                    for r,i in enumerate(indices)),zero)
    rows = [(2,3,4,5,6,7),(2,3,5,7,8,9),(2,4,6,7,8,10),
            (2,3,4,6,9,10),(2,3,5,7,8,10),(3,5,6,7,9,10)]
    minors = [det(I) for I in rows]
    assert any(minors)
    if d==2:
        common = zero
        for m in minors:
            common = common.gcd(m)
        assert common == one
        print("[exact mod p]",p,n,d,"univariate gcd 1")
        return
    common = zero
    degree_log = []
    for i,j in [(0,1),(2,3),(4,5)]:
        r = minors[i].resultant(minors[j],1)
        common = common.gcd(r)
        degree_log.append((r.degrees()[0],common.degrees()[0]))
        if common==one:
            break
    if d == 5:
        assert common == C.gens()[0]
        common = zero
        for f in minors:
            common = common.gcd(f.compose(zero,C.gens()[1]))
    assert common == one
    print("[exact mod p]",p,n,d,"resultant and gcd degrees",degree_log)


def boundary(n,p):
    # U(X)=(X-a)^6 with constant and linear terms deleted.
    # Vanishing of [7..10] U U' mod f already fails in rows 10,9.
    f = critical(n)
    def rat(t):
        return int(t.p)*pow(int(t.q),-1,p) % p
    a = -rat(f.nth(10))*pow(11,-1,p) % p
    X = nmod_poly([0,1],p)
    U = (X-a)**6
    U -= U[0]+X*int(U[1])
    r = (U*U.derivative()) % nmod_poly([rat(t) for t in f.all_coeffs()[::-1]],p)
    assert not r[10] and r[9]
    print("[exact mod p]",p,n,"bounded-centre row 9",int(r[9]))
    for d in range(2,7):
        # Lagrange reversion of X+l*((X-1)^d-(-1)^d-d*(-1)^(d-1)*X)
        D = (X-1)**d
        D = (D-int(D[0])-X*int(D[1]))//X
        common = X*0
        for k in range(7,11):
            h = nmod_poly([(-1)**i*comb(k+i-1,i)*int((D**i)[k-1])
                           for i in range(k)],p)*pow(k,-1,p)
            common = common.gcd(h)
        m = ceil(6/(d-1))
        assert common == X**m
        print("[exact mod p] boundary d",d,"inverse gcd exponent",m)


if __name__=="__main__":
    for p in (10009,10037):
        assert sp.isprime(p)
        for n in (23,24):
            boundary(n,p)
            for d in map(int,sys.argv[1:] or [2,3,4,5,6]):
                solve(n,d,p)
