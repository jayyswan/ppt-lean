"""Exact tests for rational lines on the first three odd traces."""
from math import comb
from itertools import permutations, product
from flint import nmod_poly, nmod_mat, fmpz_poly, fmpq_poly
from legendre_shears import critical, sp
from odd_traces import forms, macaulay
from power_inversion import factor_pattern


def centered(f, n):
    # Roots 1/(a-z) for f(a)=0. Translate by minus their mean.
    p = f.modulus()
    h = [f]
    for j in range(n):
        h.append(h[-1].derivative() * pow(j+1, -1, p))
    c = [h[j] * f**(j-1) for j in range(1,n+1)]
    c.insert(0,f**0)
    s = c[1]*pow(n,-1,p)
    def e(j):
        b = sum(c[k]*(-s)**(j-k)*comb(n-k,j-k) for k in range(j+1))
        assert b.degree() <= (n-2)*j
        return b
    return e(3),e(5)


def modpoly(h,p):
    return nmod_poly([int(a.p)*pow(int(a.q),-1,p) % p
                      for a in reversed(h.monic().all_coeffs())],p)


def gcd_poles(h,p):
    f = modpoly(h,p)
    assert sp.isprime(p) and f.gcd(f.derivative()).degree()==0
    a,b = centered(f,11)
    assert a.degree()==27
    g = a.gcd(b)
    print('pole gcd',p,g)
    return g


def circle(a,b,c,d,e,f):
    x = sp.Symbol('x', real=True)
    u,v = x+sp.I,x-sp.I
    r = sum(z*u**j*v**(11-j) for z,j in
            [(a+b*sp.I,11),(c+d*sp.I,9),(e+f*sp.I,7)])
    h = sp.Poly(sp.expand(r+sp.conjugate(r))/2,x,domain=sp.QQ)
    return h.monic()


PRIMES = (1000003,1000033)


def other_tests(h,leg=False):
    for p in PRIMES:
        f = modpoly(h,p)
        assert nmod_mat(macaulay(forms([int(f[k]) for k in range(11,-1,-1)]),13),p).rank()==105
    print('centered cubic rank 105')
    # Center the original pole reciprocal and clear f. Then allow
    # a common independent shift d and the compensating spare -11d.
    f = fmpz_poly([int(x) for x in reversed(h.clear_denoms()[1].all_coeffs())])
    def padded(z):
        t = f(fmpz_poly([z,1]))
        coeff = [1]+[t[j]*t[0]**(j-1) for j in range(1,8)]
        sums = [11]
        for j in range(1,8):
            sums.append(-j*coeff[j]-sum(coeff[i]*sums[j-i] for i in range(1,j)))
        v = fmpz_poly([-sums[1],1])
        def eq(j):
            return sum(comb(j,i)*11**i*sums[i]*v**(j-i) for i in range(j+1))+fmpz_poly([0,-11])**j
        a = eq(3)
        return [a.resultant(eq(j)) for j in (5,7)]
    def interp(values):
        g,b = fmpq_poly([]),fmpq_poly([1])
        for j in range(len(values)):
            g += values[0]*b
            b = b*fmpq_poly([-j,1])/(j+1)
            values = [v-u for u,v in zip(values,values[1:])]
        return g.numer()
    a,b = (interp(row) for row in zip(*(padded(z) for z in range(191))))
    print('padded resultant degrees',a.degree(),b.degree())
    assert a.degree()<=135 and b.degree()==189
    g = a.gcd(b)
    print('padded pole gcd degree',g.degree())
    while g.degree()>0:
        d = g.gcd(f)
        assert d.degree()>0
        g = g//d
    if a.degree()<135 or leg:
        assert a.degree()==(135 if leg else 134)
        for p in PRIMES:
            contact_test(f,a,p)


def contact_test(f,a,p):
    # All finite poles at once over the product of residue fields.
    while (g:=a.gcd(f)).degree()>0:
        a = a//g
    m = nmod_poly(list(a),p)
    f = nmod_poly(list(f),p)
    assert m.degree()==a.degree() and m.gcd(f).degree()==0
    pat = factor_pattern(m)
    assert pat
    print('saturated degree',m.degree(),'p',p,pat)
    def inv(v):
        g,w,_ = v.xgcd(m)
        assert g==1
        return w
    def trim(u):
        while u and not u[-1]:
            u.pop()
        return u
    def pgcd(u,v):
        u,v = trim(u[:]),trim(v[:])
        while v:
            iv = inv(v[-1])
            while len(u)>=len(v):
                t = u[-1]*iv % m
                j = len(u)-len(v)
                for l,w in enumerate(v):
                    u[j+l] = (u[j+l]-w*t)%m
                trim(u)
            u,v = v,u
        return u
    one = f**0
    coeff = [one]
    v = f
    for j in range(1,12):
        v = v.derivative()*pow(j,-1,p)
        coeff.append((v*f.pow_mod(j-1,m))%m)
    # t_i=11*f(z)/(x_i-z)+u, spare=-11*(u-coeff[1]).
    def shifted(j):
        return [coeff[j-r]*(11**(j-r)*comb(11-j+r,r)*(-1)**r%p)
                for r in range(j+1)] if j<=11 else [0*one]*13
    def full(j):
        w = shifted(j)
        for k,b in enumerate(shifted(j-1)):
            w[k] = (w[k]-11*coeff[1]*b)%m
            w[k+1] += 11*b
        return w
    assert not any(full(1))
    g = pgcd(full(3),full(5))
    assert len(g)==2
    u = -g[0]*inv(g[1])%m
    def ev(h):
        c = 0*one
        for v in reversed(h):
            c = (c*u+v)%m
        return c
    chi = [ev(full(j)) for j in range(13)][::-1]
    assert chi[11]==chi[9]==chi[7]==0
    E,B = chi[::2],chi[1:6:2]
    # W(s) for E(t^2)/(t B(t^2)).
    W = [0*one for i in range(9)]
    for j,c in enumerate(E):
        for k,b in enumerate(B):
            W[j+k] = (W[j+k]+(2*j-2*k-1)*c*b)%m
    assert W[8].gcd(m)==1
    assert len(pgcd(W,[j*W[j] for j in range(1,9)]))==1
    print('all critical polynomials squarefree')


def group(h):
    n = h.degree()
    tests = [0,0,0]
    for p in sp.primerange(17,1500):
        if any(a.q%p==0 for a in h.all_coeffs()):
            continue
        pat = factor_pattern(modpoly(h,p))
        if not pat:
            continue
        for j,flag in enumerate([pat==[n],pat==[1,n-1],sum(d%2==0 for d in pat)==1 and 2 in pat]):
            if flag and not tests[j]:
                tests[j] = p,pat
        if all(tests):
            break
    print('S'+str(n),tests)
    assert all(tests) and h.count_roots()==n


def hermite(m,pad):
    p,q,t,w = sp.symbols('p q t w')
    c = [sp.binomial(sp.Rational(5,2),j)+p*sp.binomial(sp.Rational(3,2),j)
         +q*sp.binomial(sp.Rational(1,2),j) for j in range(6)]
    ans = sp.solve([m*c[4]-6*c[3],m**2*c[5]-11*c[3]],(p,q))
    c.append(6*c[3]/m**3)
    E = sum(a*w**j for j,a in enumerate(c)).subs(ans).subs(w,-1-t*t)
    B = (t*(t**4-p*t**2+q)).subs(ans)
    lam = -E.subs(t,1)/B.subs(t,1) if pad else sp.Rational(1,m)
    print('m',m,'pad',pad,ans,'lambda',lam)
    F = sp.Poly(E+lam*B,t,domain=sp.QQ).monic()
    f = F.exquo(sp.Poly(t-1,t)) if pad else F
    print('real',f.count_roots())
    return F,f


def endpoint(h):
    x, = h.gens
    k,t = sp.symbols('k t')
    D = x*x+1
    A = x*x-1+2*k*x
    chi = sp.Poly(sp.resultant(h.as_expr(),D*t-A,x)/sp.resultant(h.as_expr(),D,x),t)
    assert chi.degree()==11 and chi.LC()==1
    assert all(chi.nth(i)==0 for i in (10,8,6))
    septic = sp.Poly(chi.nth(4),k,domain=sp.QQ).monic()
    print('septic',septic)
    assert septic.degree()==7 and septic.count_roots()==7
    assert septic.gcd(septic.diff()).degree()==0
    support = []
    for j in range(11,-1,-1):
        b = sp.Poly(chi.nth(j),k,domain=sp.QQ).rem(septic)
        if b:
            assert septic.gcd(b).degree()==0
            support.append(j+1)
    assert support==[12,10,8,6,4,3,2,1]
    print('crossing degrees',support)
    assert sp.gcd(sp.discriminant(chi.as_expr(),t),septic.as_expr())==1


def cubic_endpoint(F):
    t, = F.gens
    z,k = sp.symbols('z k')
    D = 1+t*t
    A = k*t*D+t
    chi = sp.Poly(sp.resultant(F.as_expr(),D*z-A,t)/sp.resultant(F.as_expr(),D,t),z)
    assert chi.degree()==12 and chi.LC()==1
    assert all(chi.nth(i)==0 for i in (11,9,7))
    trin = sp.Poly(chi.nth(5),k,domain=sp.QQ).monic()
    print('trinomial',trin)
    assert [e for (e,) in trin.monoms()]==[7,1,0]
    assert trin.count_roots()>=1
    support = []
    for j in range(12,-1,-1):
        b = sp.Poly(chi.nth(j),k,domain=sp.QQ).rem(trin)
        if b:
            assert trin.gcd(b).degree()==0
            support.append(j)
    assert support==[12,10,8,6,4,3,2,1,0]
    print('crossing degrees',support)
    # A collision would make the discriminant zero. Interpolate
    # the resultant with the derivative in degree at most 12*23.
    for p in PRIMES:
        polys = []
        for j in range(13):
            a = sp.Poly(chi.nth(j),k,domain=sp.QQ)
            polys.append(nmod_poly([int(c.p)*pow(int(c.q),-1,p)%p
                                    for c in reversed(a.all_coeffs())],p))
        values = []
        for r in range(12*23+1):
            q = nmod_poly([int(a(r)) for a in polys],p)
            values.append(int(q.resultant(q.derivative())))
        g,b = nmod_poly([],p),nmod_poly([1],p)
        for j in range(len(values)):
            g += values[0]*b
            b = b*nmod_poly([-j,1],p)*pow(j+1,-1,p)
            values = [(v-u)%p for u,v in zip(values,values[1:])]
        assert g.gcd(modpoly(trin,p)).degree()==0


def matchings(items):
    if not items:
        yield ()
        return
    for j in range(1,len(items)):
        for r in matchings(items[1:j]+items[j+1:]):
            yield ((items[0],items[j]),)+r


def affine_test():
    # All structures invariant under translation by 1.
    count = 0
    perms = [(0,)+tuple(i for j in order for i in (1+2*j+e[j],2+2*j-e[j]))
             for order in permutations(range(5)) for e in product(range(2),repeat=5)]
    assert len(set(perms))==3840
    for pairs in matchings(tuple(range(1,11))):
        row = list(range(11))
        for i,j in pairs:
            row[i],row[j] = j,i
        M = [[(row[(i-h)%11]+h)%11 for i in range(11)] for h in range(11)]
        # Transport the standard matching permutations to this labelling.
        lab = (0,)+sum(pairs,())
        pos = tuple(lab.index(i) for i in range(11))
        for v in perms:
            u = [lab[v[i]] for i in pos]
            if any(u[M[i][0]]!=M[u[i]][0] for i in range(1,11)):
                continue
            if all(u[M[i][j]]==M[u[i]][u[j]] for i in range(1,11) for j in range(1,11)):
                assert all(u[i]==i*u[1]%11 for i in range(11))
        count += 1
    print('affine stabilizers',count)
    assert count==945


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    affine_test()
    for n in (23,24):
        print('critical',n)
        for p in PRIMES:
            assert gcd_poles(critical(n),p).degree()==0
        other_tests(critical(n),leg=True)
    h = circle(12,5,1,2,3,1)
    print(h,h.count_roots())
    for p in (1000003,1000033):
        gcd_poles(h,p)
    group(h)
    other_tests(h)
    endpoint(h)
    for pad in (False,True):
        F,h = hermite(1000,pad)
        group(h)
        if pad:
            for p in PRIMES:
                assert gcd_poles(h,p).degree()==0
            other_tests(h)
        else:
            for p in PRIMES:
                a,b = centered(modpoly(h,p),12)
                assert a.degree()==29 and b.degree()<50 and a.gcd(b).degree()==0
        cubic_endpoint(F)
