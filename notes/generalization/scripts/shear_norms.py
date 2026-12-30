"""Modular signed products via the exponential generating function of sign sums."""
import numpy as np
from flint import nmod_poly, nmod_mat
from functools import lru_cache
from legendre_shears import critical, sp

POLES = {23:[18,19]+[29]*7,24:[22,22,24]+[33]*6}
D = 512


@lru_cache(None)
def constants(p):
    assert 1024<p<100000 and sp.isprime(p)
    inv = np.array([0]+[pow(i,-1,p) for i in range(1,D+1)],dtype=np.int64)
    fac = [1]
    for i in range(1,D+1):
        fac.append(fac[-1]*(2*i-1)*(2*i)%p)
    ch = nmod_poly([pow(t,-1,p) for t in fac],p)
    L = ch.derivative()*ch.inverse_series_trunc(D)
    # [z^k] z (log cosh(sqrt z))'
    logs = np.array([0]+[int(L[i]) for i in range(D)],dtype=np.int64)
    basis = nmod_poly([1],p)
    newton = []
    for i in range(D+1):
        newton.append(basis)
        if i<D:
            basis = basis*nmod_poly([-i,1],p)*int(inv[i+1])
    return inv, np.array(fac,dtype=np.int64), logs, newton


def expseries(B,p,inv):
    """Solve z A'=B A with A(0)=1, B(0)=0, all specializations together."""
    A = np.ones_like(B)
    for i in range(1,D+1):
        A[i] = (np.einsum('ij,ij->j',B[1:i+1],A[i-1::-1])%p)*inv[i]%p
    return A


def norm(p,mat0,mat1,c0,c1):
    inv,fac,logs,newton = constants(p)
    ts = np.arange(D+2,dtype=np.int64)
    a = (c0+ts*c1)%p
    sums = np.zeros((D+1,len(ts)),dtype=np.int64)
    for i,u in enumerate(ts):
        char = (mat0+mat1*int(u)).charpoly()
        z,r = divmod(char,nmod_poly([-int(a[i]),1],p))
        assert not r and z.degree()==10
        e = z.reverse()
        L = (-e.derivative()*e.inverse_series_trunc(D)).truncate(D)
        sums[1:1+len(L),i] = [int(v) for v in L.coeffs()]
    E = expseries(sums*logs[:,None]%p,p,inv)
    B = (E*fac[:,None]%p)*(-D)%p
    B[0] = 0
    G = expseries(B,p,inv)
    vals = np.zeros_like(ts)
    for row in G:
        vals = (vals*a+row)%p
    assert vals[0]==0
    N = nmod_poly([],p)
    for poly in newton:
        N += poly*int(vals[0])
        vals = np.diff(vals)%p
    assert not vals[0] and not N[0]
    return N//nmod_poly([0,1],p)


def direct_control():
    """Compare to all 1024 signs for split radicands at u=1."""
    from itertools import product
    p = 10009
    C = list(range(1,11))+[-55]
    r = list(range(7,18))
    M = nmod_mat(11,11,p)
    B = nmod_mat(11,11,p)
    for j in range(11):
        M[j,j] = C[j]**2
        B[j,j] = C[j]**2*(r[j]**2-1)
    expected = 1
    for signs in product([-1,1],repeat=10):
        expected = expected*sum(v*w*s for v,w,s in zip(C,r,(1,)+signs))%p
    actual = norm(p,M,B,int(M[0,0]),int(B[0,0]))
    assert expected and actual(1)==expected
    print('[exact] direct sign control',expected)


@lru_cache(None)
def data(n,p):
    f = nmod_poly([int(v.p)*pow(int(v.q),-1,p)%p
                   for v in reversed(critical(n).all_coeffs())],p)
    roots = f.roots()
    if not roots or f.gcd(f.derivative()).degree():
        return None
    x = int(roots[0][0])
    X = nmod_mat(11,11,p)
    I = nmod_mat(11,11,p)
    for j in range(11):
        I[j,j]=1
        if j:
            X[j,j-1]=1
        X[j,10]=-int(f[j])
    return X,I,x


def reduction(n,k,p):
    X,I,x = data(n,p)
    b = POLES[n][k-1]*pow(100,-1,p)%p
    def T(Z):
        return int(sum(Z[j,j] for j in range(11)))
    A = (X-I*b).inv()
    A = A*A
    H = (X+I*k).inv()
    P = H*H
    d = 11*pow(T(A),-1,p)%p
    t = T(P)*pow(11,-1,p)%p
    V = I-A*d
    U = P-I*t
    r = (pow(10**6,-1,p)-T(V*P))*pow(T(U*P),-1,p)%p
    C = V+U*r
    assert T(C)==0 and T(C*P)==pow(10**6,-1,p)
    v = pow(x+k,-2,p)
    c = (1-d*pow(x-b,-2,p)+r*(v-t))**2%p
    return norm(p,C*C,C*C*P,c,c*v%p)


def test(n,k,limit=28):
    mask = (1<<512)-1
    good = []
    prime = None
    odd = None
    for p in sp.primerange(1031,2000):
        if not data(n,p):
            continue
        try:
            R = reduction(n,k,p)
        except (ValueError,ZeroDivisionError):
            continue
        if R.degree()!=511 or R.gcd(R.derivative()).degree():
            continue
        deg = sorted(f.degree() for f,e in R.factor()[1])
        bits = 1
        for j in deg:
            bits |= bits<<j
        mask &= bits
        good.append((p,deg))
        if len(deg)%2==0 and not odd:
            odd = p
        for j in deg:
            if 73<j<=508 and sp.isprime(j) and sum(x%j==0 for x in deg)==1 and not prime:
                prime = (p,j)
        if (len(good)>=2 and mask==1+(1<<511) and prime and odd) or len(good)>=limit:
            break
    print(n,k,'last prime',good[-1][0],'cycle',prime,'odd',odd,'patterns',len(good),flush=True)
    assert mask==1+(1<<511) and prime and odd
    return dict(good)


if __name__=='__main__':
    direct_control()
    rows = []
    for n in (23,24):
        for k in range(1,10):
            row = test(n,k)
            for old in rows:
                assert any(old[p]!=row[p] for p in old.keys() & row.keys())
            rows.append(row)
    print('[exact mod p] all pairs distinguished')
