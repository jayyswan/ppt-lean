"""Exact checks for Wall-Affine-Readout.md, Python 3.12 and SymPy."""
from itertools import combinations, permutations
from functools import reduce
from math import comb, prod
from itertools import combinations_with_replacement
import sympy as sp


def structures():
    # Number the affine space by bit vectors. Fix the origin since translations are even.
    planes = [c for c in combinations(range(8),4) if not reduce(int.__xor__,c)]
    orbits = [set(),set()]
    for t in permutations(range(1,8)):
        p = (0,)+t
        parity = sum(x>y for i,x in enumerate(t) for y in t[i+1:])%2
        orbits[parity].add(tuple(sorted(tuple(sorted(p[i] for i in c)) for c in planes)))
    assert len(orbits[0]) == len(orbits[1]) == 15 and not orbits[0]&orbits[1]
    return [sorted(o) for o in orbits]


# Z[z,a]/(z^8+1, a^9), flattened by increasing a-degree.
def mono(k,j,c):
    v = [0]*72
    v[8*j+k%8] = (-1)**((k//8)%2)*c
    return v

def plus(*vs):
    return list(map(sum,zip(*vs)))

def times(u,v):
    w = [0]*72
    for i,x in enumerate(u):
        if not x: continue
        for j,y in enumerate(v[:72-i//8*8]):
            if y:
                if i%8+j%8>=8: w[i+j-8]-=x*y
                else: w[i+j]+=x*y
    return w

one = mono(0,0,1)
zero = [0]*72

def trinomial(orbits):
    # x^8 + 16 a x + 1, x=z^(2k+1) at a=0.
    cs = (1,2,-10,64,-418,2496,-11220,0,871286)
    roots = [plus(*(mono((2*k+1)*(j+1),j,c) for j,c in enumerate(cs))) for k in range(8)]
    for r in roots:
        assert plus(one,times(mono(0,1,16),r),reduce(times,[r]*8))==zero
    prods = {c:reduce(times,[roots[i] for i in c]) for c in combinations(range(8),4)}
    assert plus(*prods.values())==zero
    R = []
    for o in orbits:
        p = [one]
        for S in o:
            minus_h = [-v for v in plus(*(prods[c] for c in S))]
            p = [one]+[plus(t,times(minus_h,u)) for t,u in zip(p[1:]+[zero],p)]
        assert all(all(not x or i%32==0 for i,x in enumerate(v)) for v in p)
        R.append([v[::32] for v in p])
    return R




def cheb(n,x,p):
    y,z=1,x
    for k in range(1,n):
        y,z=z,(2*x*z-y)%p
    return z
def codes(n,p,orbits):
    # a=0. Discard first k roots in odd-power order, any marking suffices.
    assert sp.isprime(p) and (p-1)%(4*n)==0
    z = pow(int(sp.primitive_root(p)), (p-1)//(4*n),p)
    im = pow(z,n,p)
    x = [(pow(z,j,p)+pow(z,-j,p))*pow(2*im,-1,p)%p for j in range(1,2*n,2)]
    assert len(set(x))==n
    assert all(not cheb(n,v*im,p) for v in x)
    x=x[-8:]
    def f(v,a,M):
        # Hensel lift the fourth root so that multiplication by i is exact
        i=im
        for _ in range(4):
            i=(i-(i*i+1)*pow(2*i,-1,M))%M
        assert (i*i+1)%M==0
        return (cheb(n,i*v,M)-(a*i*(1+2*v*v) if n%2 else a*v))%M
    def lift(v):
        w=v
        for j in range(1,5):
            q=p**j
            e=f(w,p,q*p)
            assert e%q==0
            der=(f(w+q,p,q*p)-e)//q%p
            w+=q*(-(e//q)*pow(der,-1,p)%p)
        assert not f(w,p,p**5)
        return w
    x=list(map(lift,x))
    M=p**5
    U = {c: prod(x[j] for j in c)%M for c in combinations(range(8),4)}
    e = sum(U.values())*pow(5,-1,M)
    for o in orbits:
        C = [(sum(U[c] for c in S)-e)%M for S in o]
        assert len(set(C))==15
        r = [1]
        for h in C:
            r = [(b-h*a)%p for a,b in zip(r+[0],[0]+r)]
        yield r

def cols(mode,q,p):
    D = 15 if mode=="C15" else 16
    rows = range(int(mode!="S"),D)
    columns = []
    for h in range(D-14):
        if mode=="S":
            def Q(z):
                return z*(z-8+q)*(z-8)*(z-8-q)*(z-16)
            for i in range(6):
                # (u+b) d/du. Translate into monomials, apply Q and translate back.
                def a(k):
                    return comb(k+i,i)*sum((-1)**(i-j)*comb(i,j)*Q(k+j) for j in range(i+1))
                columns.append((i-h, [a(k)%p for k in rows]))
        else:
            def A(j,r):
                return [r*r,r*(2*r-1)*pow(2,-1,p),r*(r-1)][j]
            for i,j in combinations_with_replacement(range(3),2):
                def a(k):
                    # the right-hand operator lowers by j
                    r = k+i+j
                    y = (A(i,k+i)-D**2*(i==0))*(A(j,r)-q*q*(j==0))
                    if i!=j:
                        y += (A(j,k+j)-D**2*(j==0))*(A(i,r)-q*q*(i==0))
                    return y
                columns.append((i+j-h, [a(k)%p for k in rows]))
    return rows,columns

def mat(r,rows,C,p):
    return [[v[k-rows.start]*r[k+i]%p if 0<=k+i<=15 else 0 for i,v in C] for k in rows]

def pivots(M,p):
    # greedy increasing row indices
    ps = {}
    ix = []
    det = 1
    for i,row in enumerate(M):
        for j in ps:
            if (v:=row[j]):
                row=[(x-v*y)%p for x,y in zip(row,ps[j])]
        if any(row):
            j=next(j for j,x in enumerate(row) if x)
            det=det*row[j]*(-1)**sum(l>j for l in ps)%p
            ps[j]=[v*pow(row[j],-1,p)%p for v in row]
            ix.append(i)
            if len(ps)==len(row):return ix,det
    return ix,0

MODES = [(m,q) for m,d in [('S',8),('C15',15),('C16',16)] for q in range(1,d)]

def reciprocal(r,s,p):
    return [sum(comb(j,k)*r[j]*pow(s,j-k,p) for j in range(k,16))%p for k in range(15,-1,-1)]

def interp(values,p):
    # ordinary Newton forward differences, ascending coefficients
    z=[0]*len(values)
    f=[1]
    for j in range(len(values)):
        t=values[0]
        if t:
            for k,x in enumerate(f):z[k]=(z[k]+t*x)%p
        values=[(x-y)%p for y,x in zip(values,values[1:])]
        inv=pow(j+1,-1,p)
        f=[(x-j*y)*inv%p for x,y in zip([0]+f,f+[0])]
    return z
def rem(g,f,p):
    g=g[:]
    inv=pow(f[-1],-1,p)
    while len(g)>=len(f):
        c=g[-1]*inv%p
        if c:
            for i in range(len(f)):g[i-len(f)]=(g[i-len(f)]-c*f[i])%p
        while g and not g[-1]:g.pop()
    return g
def gcd(g,f,p):
    while f and not f[-1]:f.pop()
    while f:g,f=f,rem(g,f,p)
    return g
def check(R,mode,q,p,full):
    rows,C = cols(mode,q,p)
    N=len(C)
    assert pivots(mat(R,rows,C,p),p)[1]
    deg=sum(rows[-N:])+sum(i for i,v in C)
    assert deg+1 < p and len(full)>deg
    mats=[mat(r,rows,C,p) for r in full[:deg+1]]
    g=[]
    for omitted in [(),*[(j,) for j in range(len(rows))], *[(i,j) for i,j in combinations(range(len(rows)),2)]]:
        ix,_=pivots([r for j,r in enumerate(mats[0]) if j not in omitted],p)
        if len(ix)<N:continue
        idx=[j for j in range(len(rows)) if j not in omitted]
        ix=[idx[i] for i in ix]
        bound=sum(rows[j] for j in ix)+sum(i for i,v in C)
        f=interp([pivots([M[j] for j in ix],p)[1] for M in mats[:bound+1]],p)
        # Check a separate evaluation using SymPy's integer determinant.
        s=p-1
        A=mat(reciprocal(R,s,p),rows,C,p)
        assert (sum(x*(-1)**j for j,x in enumerate(f))-sp.Matrix([A[j] for j in ix]).det(method="domain-ge"))%p==0
        g=gcd(g,f,p)
        if len(g)==1:return True
    print(mode,q,'gcd',len(g)-1,g)
    return False


def rank_checks(O):
    for n in (9,10):
        for p in (1801,2161):
            r=next(codes(n,p,O))
            full=[reciprocal(r,s,p) for s in range(180)]
            assert all(check(r,m,q,p,full) for m,q in MODES)
            print(f"n={n} p={p}: separated mod p^5, {len(MODES)} rank certificates, support {[i for i,c in enumerate(r) if c]}",flush=True)

def trinomial_checks(O):
    x,v,w,a=sp.symbols('x v w a')
    U=x*(x**14-42*x**12+679*x**10-5432*x**8+22575*x**6-45458*x**4+31017*x**2+9204)
    V=x**8-14*x**6+60*x**4-58*x**2-5
    W=15*x**8-238*x**6+1176*x**4-1834*x**2-63
    F=U+784*v*V-46592*v**2*x-16*w*(W+1568*v*x)
    for sign,P in zip((1,-1),trinomial(O)):
        b=16*7**3*a**4
        expr=F.subs({v:b,w:sign*(1-7*b**2/2)}).expand()
        for j,r in enumerate(P):
            assert [expr.coeff(x,15-j).coeff(a,4*i)*2**j for i in range(3)]==r
    print('Two exact plane resolvents of x^8+16ax+1 verified through a^8')
    coeff=sp.Poly(F.subs({v:sp.Rational(4,29),w:sp.Rational(-27,29)}),x).all_coeffs()[::-1]
    for p in (1801,2161):
        r=[int(z.p)*pow(int(z.q),-1,p)%p for z in coeff]
        assert sp.Poly.from_list(r[::-1],x,modulus=p).is_sqf
        full=[reciprocal(r,s,p) for s in range(180)]
        assert all(check(r,m,q,p,full) for m,q in MODES)
        print(f"Trinomial p={p}: squarefree, {len(MODES)} rank certificates, support {[i for i,c in enumerate(r) if c]}",flush=True)

def controls():
    """Positive controls. Affine changes of genuine engine polynomials must give kernels."""
    p=1801
    for mode,q in MODES:
        D=15 if mode=='C15' else 16
        if mode=='S':
            f=[sum(comb(j,k)*3**(j-k) for j in [0,8-q,8,8+q,16] if j>=k)%p
               for k in range(17)]
            v=[3**i for i in range(6)]
        else:
            def cheb_poly(n):
                x,y=[1],[3,2]
                for _ in range(1,n):
                    z=[(6*a+4*b-c)%p for a,b,c in zip(y+[0],[0]+y,x+[0,0])]
                    x,y=y,z
                return y
            f=cheb_poly(D)
            for i,b in enumerate(cheb_poly(q)): f[i]=(f[i]+b)%p
            # v=2u+3, so b=3 and c=2
            v=[1,3,2,9,6,4]
        # Change the free constant to zero if a spare factor u is needed.
        r=f[D-15:]
        v=[0]*(6*(D-15))+v
        A=mat(r,*cols(mode,q,p),p)
        assert all(sum(a*b for a,b in zip(row,v))%p==0 for row in A)
    print("36 positive controls: translated engine inputs give explicit kernels")


def plane_checks(O):
    from fractions import Fraction as Q
    faces=list(combinations(range(8),4))
    triples=list(combinations(range(8),3))
    incidence=[[int(set(t)<=set(f)) for f in faces] for t in triples]
    assert len(pivots(incidence,1801)[0])==56
    for orbit in O:
        V=[[5*int(f in S)-1 for f in faces] for S in orbit]
        assert all(sum(a*b for a,b in zip(row,v))==0 for v in V for row in incidence)
        assert len(pivots(V,1801)[0])==14
        assert not any(map(sum,zip(*V)))
        x=range(2,10)
        y=[Q(2*t+1,3*t+5) for t in x]
        u=[prod(x[i] for i in f) for f in faces]
        w=[prod(y[i] for i in f) for f in faces]
        for v in V:
            assert sum(a*b for a,b in zip(v,w))*prod(3*t+5 for t in x)==7**4*sum(a*b for a,b in zip(v,u))
    print("Both affine orbits: triple rank 56, centered rank 14, fractional linear identity")

def main():
    O=structures()
    plane_checks(O)
    controls()
    trinomial_checks(O)
    rank_checks(O)
if __name__=="__main__":
    main()
