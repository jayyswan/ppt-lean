"""Arithmetic certificate for seven-traces.md. Python 3.10+, standard library.

Decimal only proposes approximate matrix inverses. All inequalities in the
certificate are checked by integers or fractions, including inverse errors.
Run without -O, with seven-seed.json, seven-14.json and seven-15.json alongside.
"""
from pathlib import Path
from decimal import Decimal, localcontext
from fractions import Fraction as Fr
from math import comb, prod
import json


def equations(a, w, p, y, v, u):
    """One coordinate's contribution. All products have degree at most 7."""
    j = a*w + a**3
    f = 3*a*w + 5*a**3
    c = 3*a*w*w + 10*a**3*w + 3*a**5
    rows = [sum(comb(k, 2*i)*a**(k-2*i)*w**i
                for i in range(k//2+1)) for k in range(1,8)]
    for d in (p,y):
        rows.extend([d, a*d, j*d, c*d])
    for d in (p*p, p*y, y*y):
        rows.extend([a*d, f*d])
    rows.extend([a*p**3, a*p*p*y, a*p*y*y, a*y**3])
    for d in (v,u):
        rows.extend([d, a*d, j*d, f*p*d, a*p*d, a*y*d,
                     a*p*p*d, a*p*y*d, a*y*y*d])
    for d in (v*v, v*u, u*u):
        rows.extend([a*d, a*p*d])
    return rows


def equations14(a,w,p,v,u):
    y=p*p-1
    j=a*w+a**3
    f=3*a*w+5*a**3
    c=3*a*w*w+10*a**3*w+3*a**5
    rows=equations(a,w,p,y,v,u)[:7]+[p,y]+[a*p**i for i in range(1,7)]
    rows += [j*p,j*y,c*p,c*y,f*p*p,f*p*y,f*y*y]
    for d in (v,u):
        rows.extend([d,a*d,a*p*d,a*p*p*d,a*p**3*d,a*p**4*d,j*d,f*p*d])
    for d in (v*v,v*u,u*u):
        rows.extend([a*d,a*p*d])
    return rows

def matrices(a, w, p, y, v, u):
    j = a*w + a**3
    f = 3*a*w + 5*a**3
    c = 3*a*w*w + 10*a**3*w + 3*a**5
    q = w + 3*a*a
    g = w*w + 10*a*a*w + 5*a**4
    return ([1,a,a*p,a*y,a*p*p,a*p*y,a*y*y,a*v,a*p*v,a*u,a*p*u,j,f*p],
            [v*f*y,u*f*y,v*c,u*c], [p*q,y*q,p*g,y*g])


def basis(x, degree=7):
    """Lagrange basis at x for the nodes 0,...,degree, with derivatives."""
    r = []
    for i in range(degree+1):
        others = [j for j in range(degree+1) if j != i]
        den = prod(i-j for j in others)
        val = prod(x-j for j in others)/den
        der = sum(prod(x-j for j in others if j != k) for k in others)/den
        r.append((val,der))
    return r


def jacobian(seed, fun=equations):
    """Exact polynomial differentiation by interpolation in each variable."""
    cols = []
    for row in seed:
        for j in range(len(row)):
            values = [fun(*row[:j],i,*row[j+1:]) for i in range(8)]
            weights = [der for _,der in basis(row[j])]
            cols.append([sum(w*v for w,v in zip(weights,vs)) for vs in zip(*values)])
    return list(zip(*cols))


def norm(mat):
    return max(sum(map(abs,row)) for row in mat)


def inverse_bound(mat):
    """Return a rigorous upper bound for the infinity norm of the inverse."""
    n = len(mat)
    assert all(len(row)==n for row in mat)
    with localcontext() as ctx:
        ctx.prec = 60
        def approx(x):
            return Decimal(x.numerator)/Decimal(x.denominator)
        m = [[approx(Fr(x)) for x in row] + [Decimal(int(i==j)) for j in range(n)]
             for i,row in enumerate(mat)]
        for j in range(n):
            h = max(range(j,n), key=lambda i: abs(m[i][j]))
            m[h],m[j] = m[j],m[h]
            m[j] = [x/m[j][j] for x in m[j]]
            for i in range(n):
                if i!=j:
                    m[i] = [x-m[i][j]*y for x,y in zip(m[i],m[j])]
        scale = 10**20
        inv = [[int(x*scale) for x in row[n:]] for row in m]
    err = norm([[sum(a*b for a,b in zip(row,col))-scale*(i==j)
                 for j,col in enumerate(zip(*mat))] for i,row in enumerate(inv)])
    assert err*2 < scale
    return Fr(2*norm(inv),scale)


def submatrix(mat, cols):
    return [[row[i] for i in cols] for row in mat]


def det_int(mat):
    """Bareiss elimination, exact divisions only."""
    m = [list(row) for row in mat]
    n = len(m)
    sign = prev = 1
    for i in range(n-1):
        k = next(j for j in range(i,n) if m[j][i])
        if k!=i:
            m[k],m[i]=m[i],m[k]
            sign = -sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                a,r = divmod(m[j][k]*m[i][i]-m[j][i]*m[i][k],prev)
                assert r==0
                m[j][k]=a
        prev=m[i][i]
    return sign*m[-1][-1]


def pencil_check(seed):
    """Certify the 7-dimensional restricted pencil by a bordered determinant."""
    a,w,p,y,v,u=map(list,zip(*seed))
    r=list(zip(*(matrices(*row)[0] for row in seed)))
    L = [list(row)+[0] for row in r[:7]] + [p+[0],y+[0]]
    n=len(seed)
    if n==14:
        L=[[1]*n+[0]]+[[x*z**i for x,z in zip(a,p)]+[0] for i in range(5)]
        L+=[p+[0],y+[0]]
    size=n+1+len(L)
    def bordered(t):
        m=[[0]*size for _ in range(size)]
        for i in range(n):
            m[i][i]=a[i]*(3*p[i]-t)
            m[i][n]=m[n][i]=r[12][i]-t*r[11][i]
        for i,row in enumerate(L):
            for j,x in enumerate(row):
                m[i+n+1][j]=m[j][i+n+1]=x
        return m
    vals=[]
    scale=10**48 if n==15 else 10**55
    for t in range(8):
        approx=[[int(x*scale) for x in row] for row in bordered(t)]
        M=[[Fr(x,scale) for x in row] for row in approx]
        assert inverse_bound(M)<(10**8 if n==15 else 10**12)
        vals.append(det_int(approx))
    # Normalize the eight samples by a single nonzero constant.
    peak=max(map(abs,vals))
    vals=[Fr(x,peak) for x in vals]
    vdm=[[j**k for k in range(8)] for j in range(8)]
    assert inverse_bound(vdm)<10**4
    poly=[Fr(0) for _ in range(8)]
    for i,x in enumerate(vals):
        coeff=[1]
        for j in range(8):
            if i==j:
                continue
            x/=i-j
            coeff=[a-j*b for a,b in zip([0]+coeff,coeff+[0])]
        for j,b in enumerate(coeff):
            poly[j]+=x*b
    assert all(sum(c*j**k for k,c in enumerate(poly))==v for j,v in enumerate(vals))
    assert abs(poly[-1])>Fr(1,10**20)
    deriv=[j*poly[j] for j in range(1,8)]
    syl=[[0]*j+f+[0]*(13-len(f)-j) for f in (poly,deriv) for j in range(14-len(f))]
    assert inverse_bound(syl)<10**18
    print("Degree-seven pencil: certified leading term and nonsingular Sylvester matrix.")


def check(n):
    if not __debug__:
        raise RuntimeError("Run without -O")
    slim=n<=15
    neq,width,fun=(44,5,equations14) if n==14 else (49,6,equations)
    data = json.loads(Path(__file__).with_name(f'seven-{n}.json' if slim else 'seven-seed.json').read_text())
    seed = [[Fr(z) for z in row] for row in data['coordinates']]
    assert len(seed)==n and all(len(row)==width for row in seed)
    assert max(abs(x) for row in seed for x in row)<(Fr(7,2) if n==14 else Fr(3,2))
    assert seed[0][1]>Fr(1,1000)
    assert all(row[1]<-Fr(1,1000) for row in seed[1:])
    assert min(abs(row[0]-seed[i][0]) for j,row in enumerate(seed)
               for i in range(j)) > Fr(1,10**6)
    residual = max(abs(sum(t)) for t in zip(*(fun(*row) for row in seed)))
    jac = jacobian(seed,fun)
    assert len(jac)==neq
    assert len(data['minor'])==neq and len(set(data['minor']))==neq
    assert all(0<=i<width*n for i in data['minor'])
    jac_bound = inverse_bound(submatrix(jac,data['minor']))
    if n==14:
        seed=[[a,w,p,p*p-1,v,u] for a,w,p,v,u in seed]
    M, T, N = zip(*(matrices(*row) for row in seed))
    def summed(mat):
        a,b,c,d = [sum(t) for t in zip(*mat)]
        return [[a,b],[c,d]]
    if n==14:
        M=[[1,p,p*p,p**3,p**4,p**5,p**6,a*a*(p*p+1)] for a,w,p,y,v,u in seed]
    size=8 if n==14 else 9 if slim else 13
    assert len(set(data['rank']))==size and all(0<=i<n for i in data['rank'])
    bounds = [jac_bound, inverse_bound(submatrix(list(zip(*M))[:size],data['rank'])),
              inverse_bound(summed(T)), inverse_bound(summed(N))]
    rad, tol = (70,82) if n==14 else (60,72) if slim else (24,40)
    radius = Fr(1,10**rad)
    assert max(bounds) < 10**8 and residual < Fr(1,10**tol)
    assert jac_bound*residual < radius/2
    assert max(bounds)*(10**13 if n==14 else 10**10)*radius < Fr(1,2)
    print(f"{n} slots. Seed residual < 10^-{tol}.")
    print("Inverse norm upper bounds (rounded up):", [int(x)+1 for x in bounds])
    print(f"Certified radius 10^-{rad}, {neq} independent equations, ranks {size}, 2, 2.")
    if slim:
        pencil_check(seed)


if __name__ == "__main__":
    check(17)
    check(15)
    check(14)
