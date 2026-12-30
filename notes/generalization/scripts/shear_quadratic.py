"""Detect a hidden quadratic precomposition of the circle line."""
from flint import nmod_poly
from shear_lines import centered, modpoly, critical, PRIMES, circle, sp
from power_inversion import factor_pattern


def push(f,b):
    p = f.modulus()
    y = nmod_poly([0,1],p)
    u,v = y*0,y*0
    for a in reversed(f.coeffs()):
        u,v = a+y*v,u-b*v
    return b*u*v+y*v*v-u*u


def interp(seq,p):
    # Interpolation on 0,...,d using one polynomial division per value.
    x = nmod_poly([0,1],p)
    d = len(seq)-1
    fact = [1]
    prod = x
    for j in range(1,d+1):
        prod *= x-j
        fact.append(fact[-1]*j%p)
    return sum((prod//(x-j))*(int(a)*pow(fact[j]*fact[d-j]*(-1)**(d-j),-1,p)%p)
               for j,a in enumerate(seq))


def detect(f,p):
    assert f.degree()==11 and f.gcd(f.derivative()).degree()==0
    def evaluate(b):
        g = push(f,b)
        a,c = centered(g,11)
        if a.degree()<27 and c.degree()<45:
            return 0
        return a.resultant(c)*pow(int(c[45]),27-a.degree(),p)*pow(int(a[27]),45-c.degree(),p)
    D = interp([evaluate(b) for b in range(1486)],p)
    assert all(D(b)==evaluate(b) for b in (1591,2372))
    disc = interp([g.resultant(g.derivative()) for g in (push(f,b) for b in range(111))],p)
    assert disc.degree()==110 and disc[110]==f.resultant(f.derivative())
    delta = disc.gcd(disc.derivative())
    assert delta.degree()==55
    assert disc==delta**2*int(disc[110])
    R,r = divmod(D,delta**18)
    assert not r
    g = R.gcd(R.derivative())
    print('p',p,'degree',D.degree(),'residual',R.degree(),'gcd',g,
        'bad',R.gcd(delta).degree())
    return D,R,g,delta


def lifted():
    h = circle(12,5,1,2,3,1)
    # Lift x_i^2 = y_i+100, choosing any one sign per slot
    # at a prime where the eleven points are conjugate.
    assert h.count_roots(-100,sp.oo)==11
    count = 0
    for p in sp.primerange(1000003,1010000):
        if p%4!=3:
            continue
        g = modpoly(h,p)
        if factor_pattern(g)!=[11]:
            continue
        x = nmod_poly([0,1],p)
        lift = (x+100).pow_mod((p**11+1)//4,g)
        if lift*lift%g!=x+100:
            continue
        f = interp([g.resultant(j-lift) for j in range(12)],p)
        assert factor_pattern(f)==[11] and push(f,0)==g(x-100)
        D,R,G,delta = detect(f,p)
        assert R.degree()==495 and G==x and R.gcd(delta).degree()==0
        assert centered(push(f,0),11)[0].gcd(centered(push(f,0),11)[1])==(x-100)**2+1
        count += 1
        if count==2:
            return
    raise AssertionError('no lift')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for n in (23,24):
        print('critical',n)
        for p in PRIMES:
            D,R,g,delta = detect(modpoly(critical(n),p),p)
            assert R.degree()==495 and R.gcd(delta).degree()==g.degree()==0
    lifted()
