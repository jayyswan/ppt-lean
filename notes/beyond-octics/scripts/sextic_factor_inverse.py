"""Proof-step tests for Sextic-offset-inverse §6. Run with python-flint."""
from math import prod

from flint import nmod_mat, nmod_poly

from sextic_offset_inverse import (basis, inverse, kernel, polynomial_and_radicals,
                                   rows, shifts)


def fixture(m, k, p, degrees=None):
    x = nmod_poly([0, 1], p)
    q = x**m + sum((i+1)*x**i for i in range(1, m))
    a = [3,-2,5,8,-7][:k]
    b = [7,5,4,6,3][:k]
    r = [q-t for t in [2,3,5,7,11][:k]]
    D = [t*t+h for t,h in zip(r,b)]
    f, w = polynomial_and_radicals(x,13,r,D,a)
    assert f.degree() == (m*k+1)*2**k
    z = [t**3 % f for t in w]
    L = [x**0]+shifts(z,4*m,f)
    assert rows(L,f).rank() == len(L)
    if degrees is None:
        print('base', p, 'm,k', m, k, 'full rank', len(L))
        return
    factors = sorted((v.degree(), i, v) for i,(v,e) in enumerate(f.factor()[1]))
    assert prod(v for _,_,v in factors) == f
    g = x**0
    for d in degrees:
        j = next(i for i,(e,_,_) in enumerate(factors) if d==e)
        g *= factors.pop(j)[2]
    assert f % g == 0 and g.degree() == 1+(3*m+2)*k
    z = [v%g for v in z]
    h = [t*u for t,u in zip(r,D)]
    small = [x**0]+shifts(z,2*m,g)+shifts([u*v for u,v in zip(z,h)],m,g)
    assert rows(small,g).rank() == len(small) == g.degree()
    assert rows([q**j % g for j in range(13)],g).rank() == 13
    Z = sum(i*j*t for i,j,t in zip(a,b,z))
    U = g.derivative()*inverse(1+q.derivative()*Z,g) % g
    T = [x**0]+z+[u*v for u,v in zip(r,z)]+[u*v for u,v in zip(h,z)]
    T += [x**j*Z for j in range(1,m)]
    return g,basis([U*v%g for v in T],g)


def solve(cols, target, g):
    rel = kernel(cols+[target],g)
    assert len(rel) == 1 and rel[0][-1]
    return [-a*pow(rel[0][-1],-1,g.modulus()) % g.modulus() for a in rel[0][:-1]]


def recover(g,T,m,k):
    """Input is the monic factor and its unlabelled tangent space."""
    p = g.modulus()
    x = nmod_poly([0,1],p)
    span = basis(shifts(T,m-1,g),g)
    W = T
    for j in range(m,2*m):
        rel = kernel([x**j*v % g for v in W]+span,g)
        W = [sum(a*v for a,v in zip(row,W)) for row in rel]
    assert len(W) == k
    rel = kernel(shifts(W,3*m,g)+T,g)
    def coeff(row,d):
        return [row[i*(3*m+1)+d] for i in range(k)]

    # Choose a section of the top-degree projection.
    selected = []
    for row in rel:
        L = selected+[row]
        if nmod_mat([coeff(t,3*m) for t in L],p).rank() == len(L):
            selected = L
    assert len(selected) == k
    def mat(d):
        return nmod_mat([coeff(t,d) for t in selected],p).transpose()
    top = mat(3*m).inv()
    q = x**m
    for j in range(1,m):
        M = mat(3*m-j)*top
        assert M == nmod_mat([[int(M[0,0])*(u==v) for u in range(k)]
                              for v in range(k)],p)
        q += x**(m-j)*int((M[0,0]-(q**3)[3*m-j])/3)
    P = mat(2*m)*top
    centers,d = [],[]
    for ev,e in P.charpoly().roots():
        assert e == 1
        v,dim = (P-nmod_mat([[int(ev)*(i==j) for j in range(k)]
                             for i in range(k)],p)).nullspace()
        assert dim == 1
        centers.append(int(((q**3)[2*m]-ev)/3))
        d.append(sum(int(v[i,0])*W[i] for i in range(k)))
    assert len(d) == k
    r = [q-a for a in centers]
    b = [None]*k
    for i in range(1,k):
        rel = kernel([d[j]**2*r[j]**(2*t)%g for j in (0,i) for t in range(4)],g)
        assert len(rel) == 1
        for t,j in enumerate([0,i]):
            val = rel[0][4*t+2]*pow(3*rel[0][4*t+3],-1,p)%p
            assert b[j] in (None,val)
            b[j] = val
    D = [t*t+u for t,u in zip(r,b)]
    # Solve (x-c)g' + sum lambda_i (r_i D_i - (x-c) q' b_i) d_i = 0.
    gp = g.derivative()
    A = [(t*h-x*q.derivative()*v)*u%g for t,h,v,u in zip(r,D,b,d)]
    B = [q.derivative()*v*u%g for v,u in zip(b,d)]
    vals = solve([-gp]+A+B,-x*gp%g,g)
    c = vals[0]
    lam = vals[1:k+1]
    assert [c*l%p for l in lam] == vals[k+1:]
    U = (gp-sum(l*v for l,v in zip(lam,B)))%g
    Ui = inverse(U,g)
    z = [l*v*Ui%g for l,v in zip(lam,d)]
    squares = [v*v*h**3%g for v,h in zip(z,D)]
    assert all(v.degree() == 0 for v in squares)
    assert (x-c+sum(v*t*h for v,t,h in zip(z,r,D)))%g == 0
    return q,c,sorted(zip(centers,b,[int(v[0]) for v in squares]))


def projection_test():
    """Full differential of (14), with zero, one and two frozen power sums."""
    p,k = 10009,4
    x = nmod_poly([0,1],p)
    q = x**5+5*x**4+4*x**3+3*x*x+2*x
    centers = [2,3,5,7]
    r = [q-t for t in centers]
    b,a = [7,5,4,6],[3,-2,5,8]
    D = [t*t+u for t,u in zip(r,b)]
    f,w = polynomial_and_radicals(x,13,r,D,a)
    factors = sorted((v.degree(), i, v) for i,(v,e) in enumerate(f.factor()[1]))
    assert prod(v for _,_,v in factors)==f
    assert [i for i,_,_ in factors[:3]] == [1,1,11]
    g = factors[2][2]
    for n in range(11,14):
        if n>11:
            g *= factors[n-12][2]
        assert g.degree()==n and f%g==0 and rows(shifts([x**0],n-1,g),g).rank()==n
        assert rows([q**j%g for j in range(n)],g).rank()==n
        # Signed derivatives ordered c, weights, b's, centres.
        z = [v**3%g for v in w]
        cols = [-x**0]+[t*v%g for t,v in zip(r,w)]
        cols += [-t*v*u*pow(2,-1,p)%g for t,v,u in zip(r,z,a)]
        cols += [-v*u*h%g for v,u,h in zip(z,a,b)]
        # Multiplication by the common unit of the full norm converts
        # derivatives of the signed factor to derivatives of f mod g.
        Z = sum(v*u*h for v,u,h in zip(z,a,b))
        common = f.derivative()*inverse(1+q.derivative()*Z,g)%g
        assert common.gcd(g)==1
        jac = rows([common*v%g for v in cols],g).transpose().tolist()
        jac += [[0]*(1+2*k)+[j*t**(j-1) for t in centers] for j in range(1,14-n)]
        J = nmod_mat(jac,p)
        assert J.rank()==J.ncols()==J.nrows()==13
        print('system (14) n',n,'frozen sums',13-n,'determinant',J.det(),'mod',p)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    projection_test()
    for p in (1000003,1000033):
        for m in range(2,6):
            for k in (2,3):
                fixture(m,k,p)
    for k,degrees in [(2,[34,1]),(3,[45,3,2,2]),(5,[41,39,3,3])]:
        g,T = fixture(5,k,1000003,degrees)
        q,c,data = recover(g,T,5,k)
        assert q == nmod_poly([0,2,3,4,5,1],1000003)
        assert c == 13 and data == [(2,7,9),(3,5,4),(5,4,25),(7,6,64),(11,3,49)][:k]
        print('Recovered from',g.degree(),'of',(5*k+1)*2**k,':',q,c,data)
