"""SHEAR-BYPASS. Exact finite fields, degree/readout, and rational real certificates."""
from fractions import Fraction as Q
from math import comb

from flint import nmod_poly, nmod_mat, fmpz_poly
from sympy import nextprime
from sympy.ntheory.modular import crt


def residue(a, p):
    return a.numerator*pow(a.denominator, -1, p) % p


def red(seq, p):
    return nmod_poly([residue(c, p) for c in seq], p)


def primes(n):
    while True:
        n = int(nextprime(n))
        yield n


def pattern(f):
    if f.gcd(f.derivative()).degree():
        return ()
    lead, fac = f.factor()
    product = f*0+lead
    for g, e in fac:
        product *= g**e
    assert product == f
    return tuple(sorted(g.degree() for g, e in fac))


def transposition(a):
    return [j for j in a if j % 2 == 0] == [2]


def charpoly(f, numerator, denominator):
    d = f.degree()
    p = f.modulus()
    g, u, _ = denominator.xgcd(f)
    assert g == 1
    z = (u*numerator) % f
    assert (z*denominator-numerator) % f == 0
    rows = []
    x = nmod_poly([0, 1], p)
    for _ in range(d):
        rows.extend(int(z[i]) for i in range(d))
        z = (x*z) % f
    return nmod_mat(d, d, rows, p).charpoly()


def two_levels(n, a, h, vertical_cut):
    """Eliminate the leaf directly in degree 2304 or 2500, independent of cycle tests."""
    degree = (2*n+2)**2
    for p in (1000003, 1000033):
        x = nmod_poly([0, 1], p)
        one = x*0+1
        shift, root = residue(a, p), residue(h, p)
        if vertical_cut:
            c = shift - pow(2, 2*n+2, p)
            B = (1+x)**2
            A = x**(2*n)*(1+B)+c*B
            # f=A/B, then clear (A+B)^2 B^(2n).
            M = A**(2*n)*((A+B)**2+B**2)+(c-root)*(A+B)**2*B**(2*n)
            assert M.gcd(B*(A+B)).degree()==0
            U = x**n*((1+x)*(1+x*residue(Q(n,n+1),p))+1)
            V = 1+x
        else:
            m = n-1
            b = 8*m
            f = 4*x**(2*m)*(m+1+m*x)**2*(1+b*b*(1+x)**2)-8+shift
            M = f.compose(f)-root
            U = x**m*(1+b*b*(1+x)*(1+x*residue(Q(m,m+1),p)))
            V = one
        assert M.degree()==degree and M.gcd(M.derivative()).degree()==0
        M = M*pow(int(M[degree]),-1,p)
        norm_v = int(M.resultant(V))
        assert norm_v
        inv = pow(norm_v,-1,p)
        def at(i):
            return int(M.resultant(i*V-U))*inv % p
        # Interpolate at consecutive nodes via incremental Newton products.
        C = one*0
        B = one
        fact = 1
        for i in range(degree+1):
            if i:
                fact = fact*i % p
            C += B*((at(i)-int(C(i)))*pow(fact,-1,p) % p)
            B *= x-i
        assert C.degree()==degree and C[degree]==1 and C(-1)==at(-1)
        assert C.gcd(C.derivative()).degree()==0
        if vertical_cut:
            s, t = 2, -2
            for _ in range(n):
                s, t = t, -2*t-2*s
            assert int(-C[degree-1]) == (-2*t) % p
        print("two levels", "vertical" if vertical_cut else "horizontal",
              "degree",degree,"prime",p,"trace",int(-C[degree-1]),"norm",int(C[0]))


def certificate(name, d, data, den=1):
    single, long, swap = [], 0, 0
    for p in primes(2*d):
        if p > 5000:
            raise AssertionError("missing modular witness below 5000")
        if den%p==0:
            continue
        f, u, v = data(p)
        assert f.degree() == d
        a = pattern(f)
        if a == (d,) and len(single)<2:
            c = charpoly(f, u, v)
            assert c.degree() == d and pattern(c) == (d,)
            single.append((p, int(-c[d-1]), int(c[0])))
        if not long and a == (1, d-1):
            long = p
        if not swap and transposition(a):
            swap = p
        if len(single)==2 and long and swap:
            break
    print(name, 'D',d,'irreducible (prime, readout trace, norm)',single,
          'long',long,'swap',swap)


def vertical(n, scale):
    d = 2*n+2
    h = scale*2**(2*n)
    # G(-2)=2*2**(2*n), and there is just one minimum left of -1.
    assert h > 2*2**(2*n)
    z = fmpz_poly([0, 1])
    V = (1+z)**2
    eq = z**(2*n)*(1+V)-h*V
    assert [i for i in range(d+1) if eq[i]] == [0, 1, 2, d-2, d-1, d]
    def data(p):
        t = nmod_poly([0, 1], p)
        v = 1+t
        x = t**n
        y = x*(1+t*residue(Q(n,n+1), p))
        assert y.derivative() == v*x.derivative()
        f = x*x*(1+v*v)-v*v*(h%p)
        return f, v*y+x, v
    certificate('vertical scale '+str(scale), d, data)


def rational_tower(n):
    d = 2*n+2
    base = 4*2**(2*n)
    assert 2*2**(2*n) < base-4 and base+3 < Q(5,4)*3**(2*n)
    x = fmpz_poly([0, 1])
    V = (x+1)**2
    U = x**(2*n)*(1+V)
    J = n*(x+1)**3+(n-1)*(x+1)+1
    assert U.derivative()*V-U*V.derivative() == 2*x**(2*n-1)*(x+1)*J
    long, swap = None, None
    for p in primes(2*d):
        if p > 2000:
            raise AssertionError("missing returning place")
        u, v = red(map(int,U.coeffs()),p), red(map(int,V.coeffs()),p)
        for r in range(p-1):
            y = int(u(r)/v(r))
            shape = pattern(u-v*y)
            if (not long and shape == (1,d-1)) or (not swap and transposition(shape)):
                entry = (p,r,(r+base-y)%p,shape)
                if shape == (1,d-1):
                    long = entry
                else:
                    swap = entry
                break
        if long and swap:
            break
    mods = [long[0],swap[0]]
    M = mods[0]*mods[1]
    ell = next(j for j in primes(1) if n%j == 0)
    q = int(nextprime(M*ell+1))
    a = Q(int(crt(mods+[ell], [long[2],swap[2],base])[0]),M*ell+1)
    h = Q(int(crt(mods, [q*long[1],q*swap[1]])[0]),q)
    assert 0 <= a < 1 and 0 < h < 1 and h.denominator == q
    assert residue(a-base,ell) == 0
    def data(p):
        t = nmod_poly([0,1], p)
        u, v = red(map(int,U.coeffs()),p), red(map(int,V.coeffs()),p)
        y = t**n*(1+t*residue(Q(n,n+1),p))
        return u+v*residue(a-base-h,p), (t+1)*y+t**n, t+1
    j = red(map(int,J.coeffs()),q)
    assert j.degree()==3 and j.gcd(j.derivative()).degree()==0 and j(-1) and j(0)
    for p, r, c, shape in (long, swap):
        eq = data(p)[0]
        assert residue(a,p)==c and residue(h,p)==r and not eq(r)
        assert eq.derivative()(r) and pattern(eq)==shape
    print('vertical tower',d,'q',q,'a',a,'h',h,'places',long,swap)
    certificate('vertical tower',d,data,a.denominator*q)
    two_levels(n,a,h,True)


def returning_places(F, d):
    long, swap = None, None
    for p in primes(2*d):
        poly = red(F,p)
        if poly.degree()!=d:
            continue
        for r in range(p):
            u = int(poly(r))
            a = pattern(poly-u)
            if (not long and a == (1,d-1)) or (not swap and transposition(a)):
                assert poly.derivative()(r)
                entry = (p, r, (r-4*(u-2))%p, a)
                if a == (1,d-1):
                    long = entry
                else:
                    swap = entry
                break
        if long and swap:
            return long, swap


def horizontal(n):
    d = 2*n+2
    m = n-1
    b = 8*m
    x = fmpz_poly([0,1])
    v = b*(1+x)
    L = m+1+m*x
    F = x**(2*m)*L**2*(1+v*v)
    assert F.degree()==d
    assert [i for i in range(d+1) if F[i]] == list(range(d-4, d+1))
    assert F.derivative()==2*x**(2*m-1)*L*(1+x)*(
        m*(m+1)*(1+v*v)+b*b*x*L)
    def value(t):
        return t**(2*m)*(m+1+m*t)**2*(1+b*b*(1+t)**2)
    points = [-3,-Q(m+1,m),-1-Q(1,2*m),-1,-1+Q(1,m),0,1]
    assert all((value(x)>Q(9,4) if i%2==0 else value(x)<=1)
               for i,x in enumerate(points))
    seq = list(map(int, F.coeffs()))
    tests = returning_places(seq, d)
    mods = [e[0] for e in tests]
    M = mods[0]*mods[1]
    q = int(nextprime(M))
    h = Q(int(crt(mods, [q*e[1] for e in tests])[0]), q)
    a = Q(int(crt(mods, [e[2] for e in tests])[0]), M+1)
    assert 0 <= a < 1 and 0 < h < 1 and h.denominator==q
    assert (4*seq[-1]) % q and (a.denominator%q)
    for p, r, c, shape in tests:
        poly = 4*(red(seq,p)-2)+residue(a,p)
        assert r == residue(h,p) == int(poly(r)) and poly.derivative()(r)
        assert residue(a,p)==c and pattern(poly-r)==shape
    print('horizontal',d,'q',q,'h',h,'a',a,'places',tests)
    def data(p):
        t = nmod_poly([0,1], p)
        y = b*t**m*(1+t*residue(Q(m,m+1),p))
        assert y.derivative() == b*(1+t)*(t**m).derivative()
        f = 4*(red(seq,p)-2)+residue(a-h,p)
        return f,t**m+b*(1+t)*y,t*0+1
    certificate('horizontal',d,data,a.denominator*h.denominator)
    two_levels(n,a,h,False)


def length(n):
    m = n+1
    assert m%2==0
    d = 2*m
    seq = [Q(0)]*(d+2)
    for j in range(m):
        seq[2*j+3]=Q((-1)**(m-1-j)*comb(m-1,j), 2*j+3)
    a = Q(1,2)
    g_a = sum(c*a**i for i,c in enumerate(seq))
    assert sum(seq)<g_a<0
    original = list(seq)
    for i in range(d,0,-1):
        seq[i]+=seq[i+1]*a
    assert seq[0]-g_a==-a*seq[1]
    assert all(seq[j]-a*seq[j+1]==original[j] for j in range(1,d+1))
    assert all(seq[1:])
    def data(p):
        z = nmod_poly([0,1],p)
        return red(seq[1:],p), (z*z-1)**m, z*0+1
    certificate('zero-shear length',d,data)


if __name__ == '__main__':
    for n in (23,24):
        assert n>=3
        for scale in (4, 5):
            vertical(n, scale)
        rational_tower(n)
        horizontal(n)
        if n%2:
            length(n)
