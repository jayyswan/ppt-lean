"""Finite field replay of the plane inverse in Sextic-interactions §4.2."""
from itertools import product
from math import comb, prod

from flint import nmod_mat, nmod_poly

p = 2003
x = nmod_poly([0,1],p)
one = x**0


def fixture(m,k):
    q = x**m+2*x
    E = q.integral()+5
    shapes = [(3,1,2),(7,4,5)][:k]
    D = 2**k*(m+1+m*k)
    B = prod((q-u)**2+b for u,b,_ in shapes)
    assert B.gcd(B.derivative()) == one
    points = set()
    squares = {a*a%p:a for a in range(1,p)}
    for t in range(p):
        s = int(q(t))
        rad = [squares.get(((s-u)**2+b)%p) for u,b,a in shapes]
        if not all(rad):
            continue
        for eps in product([-1,1],repeat=k):
            X,Y = t,int(E(t))
            for e,w,(u,b,a) in zip(eps,rad,shapes):
                z = e*a*pow(w,-1,p)
                X += z*(s-u)
                Y += z*(u*(s-u)-b)
            points.add((X%p,Y%p))
    assert len(points) > D*D
    powers = [(i,j) for i in range(D+1) for j in range(D+1-i)]
    mat = nmod_mat([[pow(u,i,p)*pow(v,j,p)%p for i,j in powers]
                    for u,v in sorted(points)],p)
    V,nullity = mat.nullspace()
    assert nullity == 1
    F = {t:int(V[i,0]) for i,t in enumerate(powers) if V[i,0]}
    assert max(i+j for i,j in F)==D
    return F


def partial(F, axis):
    return {(i-(axis==0),j-(axis==1)):a*(i,j)[axis]%p
            for (i,j),a in F.items() if (i,j)[axis]}


def eval_rows(F,axis):
    # Polynomial in the retained coordinate at each power of the eliminated one.
    M = max(t[1-axis] for t in F)
    return [nmod_poly([F.get((i,j) if axis==0 else (j,i),0)
                       for i in range(max(t[axis] for t in F)+1)],p)
            for j in range(M+1)]


def projections(F,axis,slopes):
    # Eliminate from F=0 and F_X+s F_Y=0. Remove the fixed resultant factor.
    D = max(sum(t) for t in F)
    N = D*(D-1)+1
    U,V,W = [eval_rows(g,axis) for g in (F,partial(F,0),partial(F,1))]
    pts = []
    for i in range(p):
        us,vs,ws = (nmod_poly([int(t(i)) for t in L],p) for L in (U,V,W))
        if us.degree()==len(U)-1 and all((vs+s*ws).degree()==max(len(V),len(W))-1
                                         for s in slopes):
            pts.append((i,us,vs,ws))
        if len(pts)==N+3:
            break
    assert len(pts)==N+3
    B = prod(x-i for i,*_ in pts[:N])
    db = B.derivative()
    L = [(B//(x-i))*pow(int(db(i)),-1,p) for i,*_ in pts[:N]]
    results = []
    for s in slopes:
        R = sum(v*int(a.resultant(b+s*c)) for v,(_,a,b,c) in zip(L,pts))
        assert all(R(i)==a.resultant(b+s*c) for i,a,b,c in pts[N:])
        results.append(R)
    fixed = results[0]
    for r in results:
        fixed = fixed.gcd(r)
    return [(r//fixed)*pow(int(r.leading_coefficient()),-1,p) for r in results]


def moments(f,m):
    n = f.degree()
    a = [n]
    for j in range(1,m+1):
        a.append(-sum(int(f[n-i])*(j if i==j else a[j-i]) for i in range(1,j+1))%p)
    return [v*pow(n,-1,p)%p for v in a]


def recover(F,m,k):
    slopes = list(range(11,11+4*k+5))
    px = projections(F,0,slopes)
    py = projections(F,1,slopes)
    assert all(g.degree()==m*2**k for g in px+py)
    values = [moments(g,m+1) for g in px]
    variance = [(v[2]-v[1]**2)%p for v in values]
    mat = nmod_mat([[pow(s,j,p) for j in range(2*k+2)]
                    + [-v*pow(s,j,p)%p for j in range(2*k+1)]
                    for s,v in zip(slopes,variance)],p)
    a,d = mat.nullspace()
    assert d==1
    coeff = [int(a[i,0]) for i in range(mat.ncols())]
    num,den = nmod_poly(coeff[:2*k+2],p),nmod_poly(coeff[2*k+2:],p)
    # In this fixture the Q's are irreducible mod p, so the denominator
    # factorization supplies the conjugate pairs.
    shapes = []
    for g,e in den.factor()[1]:
        assert e==1 and g.degree()==2
        u = -int(g[1])*pow(2,-1,p)%p
        b = (int(g[0])-u*u)%p
        h,inv,_ = (den//g).xgcd(g)
        assert h==one
        z = num*inv%g
        assert z.degree()==0
        A = -int(z[0])*pow(b,-1,p)%p
        shapes.append((u,b,A))
    assert len(shapes)==k
    solutions = []
    for s,M,Y in zip(slopes,values,py):
        disp = [1]+[0]*(m+1)
        for u,b,A in shapes:
            val = A*(s-u)**2*pow(((s-u)**2+b)%p,-1,p)%p
            disp = [sum(comb(j,i)*disp[j-i]*pow(val,i//2,p)
                        for i in range(0,j+1,2))%p for j in range(m+2)]
        t = [1]
        for j in range(1,m+2):
            t.append((M[j]-sum(comb(j,i)*disp[i]*t[j-i] for i in range(1,j+1)))%p)
        coeff = [1]
        for j in range(1,m+1):
            coeff.append(-sum(coeff[j-i]*m*t[i] for i in range(1,j+1))*pow(j,-1,p)%p)
        h = nmod_poly(coeff[::-1],p)
        solutions.append((s,h,t,moments(Y,1)[1]))
    s0,h0,*_ = solutions[0]
    s1,h1,*_ = solutions[1]
    lc = (s1-s0)*pow(int(h0[0]-h1[0]),-1,p)%p
    q = lc*h0+s0
    G = q.integral()
    constants = set()
    for s,h,t,y in solutions:
        assert q-s==lc*h
        constants.add((y-sum(int(G[i])*t[i] for i in range(m+2)))%p)
    assert len(constants)==1
    return G+constants.pop(),sorted(shapes)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for m,k in [(5,1),(2,2)]:
        F = fixture(m,k)
        E,data = recover(F,m,k)
        print('plane degree',max(map(sum,F)),'recovered',E,data,'mod',p)
        assert E==(x**m+2*x).integral()+5
        assert data==[(3,1,4),(7,4,25)][:k]
