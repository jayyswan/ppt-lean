"""Resultant of the three necessary denominator curves for a conic line."""
import numpy as np
from math import comb
from flint import nmod_mat, nmod_poly
from shear_quadratic import interp, push, modpoly, critical, sp, factor_pattern, circle
import sys


def matrix(a):
    return np.array([[int(v) for v in row] for row in a.tolist()],dtype=np.int64)


def vinv(values,p):
    return matrix(nmod_mat([[pow(int(a),j,p) for j in range(len(values))]
                            for a in values],p).inv())


def norm(f,u,v):
    """Res(f,X^2+uX+v) via f(X) = a+bX modulo the quadratic."""
    p = f.modulus()
    a,b = 0*u,0*v
    for c in reversed(f.coeffs()):
        a,b = (int(c)-v*b)%p,(a-u*b)%p
    return (a*a-b*((u*a-v*b)%p))%p


def grid(f):
    """Evaluate the three homogeneous resultants on the same Cartesian grid."""
    p = f.modulus()
    assert sp.isprime(p) and 65536<=p<15000000
    # Integer dot products below have at most 193 terms. All
    # operands reduced mod p, so 193*p^2 < 2^63. Other products
    # have at most two residues and small multipliers (<6000).
    N = 193
    x = np.arange(N)
    for j in range(20):
        y = x+1000*j
        u,v = np.meshgrid(x,y,indexing='ij')
        u,v = u.flatten(),v.flatten()
        D = norm(f,u,v)
        if D.min()>0:
            break
    else:
        raise ArithmeticError
    i12 = vinv(range(12),p)
    i9 = vinv(range(9),p)
    Js = (3,5,6,8)
    vals = {j:[] for j in Js}
    for w in range(9):
        # Numerator h=1+wX. Coefficients of prod(B_i+T h_i).
        L = i12@np.stack([norm(f,u+k*w,v+k) for k in range(12)])%p
        assert np.all(L[0]==D)
        A = [0*D+1]
        c = [0*D+1]
        for j in range(1,9):
            c.append((-c[-1]*L[1])%p)
            A.append((11*A[-1]*D)%p)
        for j in Js:
            # e_j(11 D h_i/B_i - L1)
            z = c[j]*comb(11,j)
            for r in range(1,j+1):
                z += (11*comb(11-r,j-r)*((A[r-1]*L[r])%p)*c[j-r])%p
            vals[j].append(z%p)
    polys = {}
    for j in Js:
        H = i9@np.stack(vals[j])%p
        assert not H[j+1:].any()
        polys[j] = [nmod_poly(row,p) for row in H[:j+1].T.tolist()]
    U,V = vinv(x,p),vinv(y,p)
    result = {}
    for j in Js[1:]:
        val = []
        for d,a,b in zip(D,polys[3],polys[j]):
            if a.degree()<3 and b.degree()<j:
                val.append(0)
            else:
                q = int(a.resultant(b))
                if a.degree()<3:
                    q *= pow(-int(b[j]),3-a.degree(),p) if j%2 else pow(int(b[j]),3-a.degree(),p)
                if b.degree()<j:
                    q *= pow(int(a[3]),j-b.degree(),p)
                val.append(q*pow(int(d),-3*j,p)%p)
        C = ((U @ np.array(val).reshape(N,N))%p) @ V.T % p
        n = 24*j
        assert max(sum(a) for a in zip(*np.nonzero(C)))==n
        assert C[0,n]!=0
        result[j] = C[:n+1,:n+1]
    return result


def transform(A,n,w,p):
    """Evaluate columns at all powers of w via radix-two butterflies."""
    if n==1:
        return A
    if len(A)==1:
        return np.broadcast_to(A,(n,A.shape[1]))
    even = transform(A[::2],n//2,w*w%p,p)
    odd = transform(A[1::2],n//2,w*w%p,p)
    r = np.fromiter((pow(w,i,p) for i in range(n//2)),np.int64)
    odd = odd*r[:,None]%p
    return np.vstack((even+odd,even-odd))%p


def projection(f):
    p = f.modulus()
    C = grid(f)
    n = 32768
    w = pow(int(sp.primitive_root(p)),(p-1)//n,p)
    assert pow(w,n//2,p)==p-1
    def block(K,k):
        r = np.array([pow(w,i*k,p) for i in range(len(K))])
        return transform(K*r[:,None]%p,n//16,pow(w,16,p),p)
    out = {j:np.empty(n,dtype=np.int64) for j in (6,8)}
    for k in range(16):
        U = [nmod_poly(a.tolist(),p) for a in block(C[5],k)]
        for j in (6,8):
            V = block(C[j],k)
            assert np.all(V[:,-1]==C[j][0,-1])
            out[j][k::16] = [int(a.resultant(nmod_poly(b.tolist(),p))) for a,b in zip(U,V)]
    G = nmod_poly([],p)
    for j in (6,8):
        Y = out[j]
        coef = (transform(Y[:,None],n,pow(w,-1,p),p)*pow(n,-1,p))%p
        R = nmod_poly(coef[:,0].tolist(),p)
        assert R.degree()==120*24*j
        G = G.gcd(R)
        print('projection',j,R.degree(), 'gcd',G.degree(),flush=True)
    disc = interp([a.resultant(a.derivative()) for a in (push(f,b) for b in range(111))],p)
    delta = disc.gcd(disc.derivative())
    assert delta.degree()==55 and disc==delta**2*int(disc[110])
    H,r = divmod(G,delta**12)
    print('residual',H.degree(),'remainder',r.degree(),flush=True)
    assert not r
    if H.degree()==2:
        x = nmod_poly([0,1],p)
        assert H==x*x+1
        for root,_ in H.factor()[1]:
            assert root.degree()==1
            u = -int(root[0])%p
            g = nmod_poly([],p)
            for K in C.values():
                pol = nmod_poly([],p)
                for a in reversed(K):
                    pol = u*pol+nmod_poly(a.tolist(),p)
                g = g.gcd(pol)
            assert g==x+100-u
    return H


def lifted(p):
    # Lift y = (x^2-100)/(x+1) in a degree-eleven residue field.
    h = modpoly(circle(12,5,1,2,3,1),p)
    assert factor_pattern(h)==[11]
    y = nmod_poly([0,1],p)
    d = y*y+4*y+400
    a = int(sp.sqrt_mod(int(h.resultant(d)),p))
    r = d.pow_mod(((p**11-1)//(p-1)+1)//2,h)*pow(a,-1,p)
    assert r*r%h==d
    b = (r+y)*pow(2,-1,p)
    assert (b*b-100-(b+1)*y)%h==0
    f = interp([h.resultant(j-b) for j in range(12)],p)
    assert factor_pattern(f)==[11]
    print('rational lift',p,a,flush=True)
    assert projection(f).degree()==2


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for p in (4423681,4620289):
        lifted(p)
    if '--lift-only' not in sys.argv:
        for n in (23,24):
            for p in (1376257,2424833):
                f = modpoly(critical(n),p)
                print('critical',n,p,factor_pattern(f),flush=True)
                H = projection(f)
                assert H.degree()==0
