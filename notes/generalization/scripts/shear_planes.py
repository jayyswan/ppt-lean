"""Tangent tests on planes in the twelve-slot cubic trace."""
from flint import fmpz_mat, fmpz_poly, fmpq_poly
from itertools import combinations, combinations_with_replacement
from math import gcd
import sympy as sp
import random
import sys


def signs(k):
    return [1]*(6-k)+[-1]*k


def tangent(L,k):
    rows = []
    for i in range(3):
        rows.append([int(j==i) for l in L for j in range(3)])
    for I in combinations_with_replacement(range(3),3):
        rows.append([s*sum(l[I[(r+1)%3]]*l[I[(r+2)%3]]
                           for r in range(3) if I[r]==j)
                     for l,s in zip(L,signs(k)) for j in range(3)])
    return fmpz_mat(rows)


def sample(rng,k):
    L = [[rng.randint(-4,4) for j in range(3)] for i in range(6)]
    K, d = tangent(L,k).nullspace()
    if d != 5:
        return None
    w = [rng.randint(-20,20) for i in range(5)]
    m = [int(sum(K[i,j]*w[j] for j in range(5))) for i in range(18)]
    g = gcd(*m)
    return L,[[v//g for v in m[j:j+3]] for j in range(0,18,3)]


def interpolate(D):
    r = fmpq_poly([])
    basis = fmpq_poly([1])
    for j in range(len(D)):
        r += D[0]*basis
        basis = basis*fmpq_poly([-j,1])/(j+1)
        D = [b-a for a,b in zip(D,D[1:])]
    return r.numer()


def resultant(L,M,k):
    def value(t):
        A = [fmpz_poly([x*t+z,y]) for x,y,z in L]
        B = [fmpz_poly([x*t+z,y]) for x,y,z in M]
        f = sum(a**4*b for a,b in zip(A,B))
        g = sum(s*a**6*b for a,b,s in zip(A,B,signs(k)))
        if f.degree()!=5 or g.degree()!=7:
            return 0
        return f.resultant(g)
    return interpolate([value(t) for t in range(36)])


def support(L,M,k,r):
    values = [[] for _ in range(7)]
    for t in range(56):
        A = [fmpz_poly([x*t+z,y]) for x,y,z in L]
        B = [fmpz_poly([x*t+z,y]) for x,y,z in M]
        f = sum(a**4*b for a,b in zip(A,B))
        E = [fmpz_poly([1])]+[fmpz_poly([]) for _ in range(6)]
        for s,a in zip(signs(k),A):
            for j in range(6,0,-1):
                E[j] -= s*a**2*E[j-1]
        h = sum(a**8*b for a,b in zip(A,B))
        g = E[1]*h+sum(s*a**10*b for s,a,b in zip(signs(k),A,B))
        for row,p,d in zip(values,E[1:6]+[h,g],[2,4,6,8,10,9,11]):
            row.append(f.resultant(p)*f[5]**(d-p.degree()))
    for row in values:
        assert r.gcd(interpolate(row)).degree()==0
    print('[exact] crossing support 12 10 8 6 4 3 2 1 0')


def search(n,k):
    rng = random.Random(236)
    record = 36
    for i in range(n):
        pair = sample(rng,k)
        if not pair:
            continue
        r = resultant(*pair,k)
        if r.degree()!=35 or r.gcd(r.derivative()).degree()>0:
            continue
        count = sum(z.imag==0 for z,m in r.complex_roots())
        if count<record:
            print(i,count,flush=True)
            record = count
        if count==1 and extend(*pair,k,sp.eye(3)):
            print('FOUND',k,i,pair,flush=True)
            break


L = [[-1, 2, -2], [0, -2, 1], [4, -1, -3], [-3, -1, -3], [3, -1, -2], [-2, 3, -4]]
M = [[-15581175869, 1459331671, -17538628576], [12142836615, 3999066001, 12038958190],
     [-809719921, -491959472, -657817614], [766363818, -3781391337, 2710078944],
     [1542527763, 861852264, 1292778396], [1939167594, -2046899127, 2154630660]]


def realcount(f):
    p = fmpq_poly(f)
    q = p.derivative()
    signs = []
    while p:
        d = p.degree()
        e = 1 if p[d]>0 else -1
        signs.append((e*(-1)**d,e))
        if not q:
            break
        p,q = q, -(p%q)
        q = fmpq_poly(q.numer())
    assert signs and p.degree()==0
    return sum((a!=c)-(b!=d) for (a,b),(c,d) in zip(signs,signs[1:]))


def distinct(L,M,k):
    # The only possible real-parameter collisions between real and
    # imaginary slots are at zero. Within a group test both signs.
    bad = L.copy()
    for group in [L[:6-k], L[6-k:]]:
        for u,v in combinations(group,2):
            for sign in [-1,1]:
                bad.append([x+sign*y for x,y in zip(u,v)])
    for line in bad:
        a,b,c = line
        if not a and not b:
            assert c
        elif not b:
            assert not resultant_at_zero_of_line(L,M,k,a,c)
        else:
            A = [fmpz_poly([b*z-c*y,b*x-a*y]) for x,y,z in L]
            B = [fmpz_poly([b*z-c*y,b*x-a*y]) for x,y,z in M]
            f = sum(l**4*m for l,m in zip(A,B))
            g = sum(s*l**6*m for l,m,s in zip(A,B,signs(k)))
            assert f.resultant(g)!=0


def resultant_at_zero_of_line(L,M,k,a,c):
    # Require no root with aX+cZ=0. If a=0 the line is at infinity.
    A = [fmpz_poly([a*z-c*x,a*y]) for x,y,z in L]
    B = [fmpz_poly([a*z-c*x,a*y]) for x,y,z in M]
    f = sum(l**4*m for l,m in zip(A,B))
    g = sum(s*l**6*m for l,m,s in zip(A,B,signs(k)))
    return f.resultant(g)==0


def extend(L,M,k,C):
    x,y,z = (sp.Matrix(L)*C).columnspace()
    a,b,c = (sp.Matrix(M)*C).columnspace()
    S = sp.diag(*signs(k))
    def mul(x,y):
        return S*x.multiply_elementwise(y)
    A = sp.Matrix.hstack(sp.ones(6,1),mul(x,x),mul(x,y),mul(y,y),mul(x,z),mul(y,z))
    if not A.det():
        return
    U,V = sp.symbols('U V')
    B = sp.Matrix.hstack(x,y,z)
    for j in range(6):
        h = B.row_join(sp.eye(6)[:,j])
        if h.rank()>B.cols:
            B = h
    v = B[:,3:]*sp.Matrix([U,V,1])
    D = sp.Matrix.hstack(sp.zeros(6,1),2*mul(a,x),mul(a,y)+mul(x,b),2*mul(b,y),
                         mul(a,z)+mul(x,c),mul(b,z)+mul(y,c))
    w = -A.T.inv()*D.T*v
    def P(f):
        return sp.Poly(f,V,U).clear_denoms(convert=True)[1].as_expr()
    f = P(a.dot(mul(v,v))+2*x.dot(mul(v,w)))
    g = P(b.dot(mul(v,v))+2*y.dot(mul(v,w)))
    d = P(w.dot(mul(z,z))+2*v.dot(mul(z,c)))
    if sp.degree(f,V)!=2 or sp.degree(g,V)!=2 or sp.degree(d,V)!=1:
        return
    R = sp.Poly(sp.resultant(f,g,V),U)
    if R.degree()!=4 or R.discriminant()==0 or not R.count_roots():
        return
    if sp.gcd(R,sp.Poly(sp.resultant(f,d,V),U)).degree()!=0:
        return
    print('[exact] basis',C.tolist(),'det',A.det(),'real transverse directions',R.count_roots())
    return True


def verify(L,M,k):
    A = tangent(L,k)
    assert A.rank()==13 and (A*fmpz_mat([[v] for m in M for v in m])).entries().count(0)==13
    r = resultant(L,M,k)
    assert r.degree()==35 and realcount(r)==1
    H = 35*r*r.derivative().derivative()-34*r.derivative()**2
    assert H.degree()==66 and H.gcd(H.derivative()).degree()==0
    print('[exact] Hessian squarefree, degree 66')
    distinct(L,M,k)
    support(L,M,k,r)
    print('[exact] pairs',k,'tangent rank 13, degree 35, one real, distinct slots')
    if extend(L,M,k,sp.eye(3)):
        return
    rng = random.Random(1123)
    for _ in range(50):
        C = sp.Matrix(3,3,lambda i,j:rng.randint(-3,3))
        if C.det() and extend(L,M,k,C):
            return
    raise ArithmeticError('no extension found')


def examples():
    yield L,M,0
    for k,index in enumerate([72,61,67,57,6],1):
        rng = random.Random(236)
        for j in range(index+1):
            pair = sample(rng,k)
        yield *pair,k


if __name__=="__main__":
    if len(sys.argv)>1:
        search(int(sys.argv[1]),int(sys.argv[2]))
    else:
        for pair in examples():
            verify(*pair)
