"""Exact checks for Sextic-interactions.md. Python, python-flint and SymPy."""
from math import comb, factorial, prod

from flint import fmpz_poly, nmod_poly
import sympy as s

from odd_traces import forms, macaulay, rref


def disc4(r):
    """Binary quartic discriminant times 27, even for a root at infinity."""
    a, b, c, d, e = r
    i = 12*a*e - 3*b*d + c*c
    j = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    return 4*i**3 - j**2


def jet(f, pad, p):
    """f[k] is [T^k]f(z+T), pad=1+uT or 1. Coefficients in Fp[u]."""
    u = nmod_poly([0, int(pad)], p)
    inv = pow(int(f[0]), -1, p)
    f = [int(a)*inv % p for a in f] + [0]*int(pad)
    a = [1+0*u] + [f[i]+u*f[i-1] for i in range(1, 13)]
    h = [a[0]]
    for i in range(1, 8):
        h.append((a[i]-sum(h[k]*h[i-k] for k in range(1, i)))*((p+1)//2))
    r = [sum(h[k]*h[i-k] for k in range(i-6, 7))-a[i] for i in range(8, 13)]
    return h[7], disc4(r)


def sample(f, z, p):
    g = f.compose(nmod_poly([z, 1], p))
    c, d = jet([g[i] for i in range(12)], True, p)
    assert c.degree() == 7
    c = c*pow(int(c[7]), -1, p)
    # Factors f(z)^6 restore the unnormalized discriminant on each sheet.
    return pow(int(g[0]), 282+42, p)*int(c.resultant(d % c)) % p


def interpolate(points, p):
    x = nmod_poly([0, 1], p)
    h = nmod_poly([1], p)
    for z in points:
        h *= x-z
    dh = h.derivative()
    return sum((h // (x-z))*(v*pow(int(dh(z)), -1, p) % p)
               for z, v in points.items())


def pole_poly(coeffs, p):
    assert p > 2800 and s.isprime(p)
    f = nmod_poly(coeffs, p)
    assert f.degree() == 11 and f.discriminant()
    points = {}
    for z in range(p):
        if f(z):
            points[z] = sample(f, z, p)
        if len(points) == 2725:
            break
    h = interpolate(points, p)
    assert all(h(z) == v for z, v in points.items())
    for z in range(p-12, p):
        if f(z):
            assert h(z) == sample(f, z, p)
    return h


def boundary():
    x, c = s.symbols("x c")
    for f in [1+x*x, (1+x)**2+c]:
        a = f.subs(x, 0)
        h = [1]
        for i in range(1, 8):
            h.append(s.factor((f.expand().coeff(x, i)/a -
                               sum(h[j]*h[i-j] for j in range(1, i)))/2))
        r = s.expand(a*sum(h[i]*x**i for i in range(7))**2-f)
        rr = [s.factor(r.coeff(x, j)) for j in range(8, 13)]
        d = s.factor(disc4(rr))
        if a == 1:
            assert h[7] == 0 and d == 27*s.Rational(5, 2**30)
        else:
            b = 5*c*c-20*c+8
            assert s.cancel(h[7]+c*b/(16*(1+c)**7)) == 0
            assert all(s.gcd(g, b) == 1 for g in s.fraction(d))
        print("boundary", f, "jet", h[7], "simple residual verified")


def reduce_poly(f, p):
    return nmod_poly([int(a) for a in f.all_coeffs()[::-1]], p)


def cycles(f, p):
    assert s.isprime(p) and f.modulus() == p
    assert f.gcd(f.derivative()).degree() == 0
    unit, factors = f.factor()
    assert all(m == 1 for g, m in factors)
    assert unit*prod(g for g, m in factors) == f
    # Independently check irreducibility by Frobenius.
    for g, m in factors:
        n = g.degree()
        x = nmod_poly([0, 1], p) % g
        assert x.pow_mod(p**n, g) == x
        for l in s.factorint(n):
            assert (x.pow_mod(p**(n//l), g)-x).gcd(g).degree() == 0
    return sorted(g.degree() for g, m in factors)


def input_checks(f, primes):
    n = f.degree()
    assert f.count_roots(-s.oo, s.oo) == n
    rows = [cycles(reduce_poly(f, p), p) for p in primes]
    assert rows[0] == [n] and rows[1] == [1, n-1]
    assert sum(rows[2]) == n and [i for i in rows[2] if i % 2 == 0] == [2]
    print("totally real S", n, list(zip(primes, rows)))


def pole_gcd(g, p):
    """Polynomial C7 and binary discriminant of the cleared residual."""
    a = [g]
    for i in range(1, 13):
        a.append(a[-1].derivative()*pow(i, -1, p))
    b = [1+0*g]
    for i in range(1, 8):
        b.append((a[i]*g**(i-1)-sum(b[k]*b[i-k] for k in range(1, i)))*pow(2, -1, p))
    r = [(sum(b[k]*b[i-k] for k in range(i-6, 7))-a[i]*g**(i-1))*g**(12-i)
         for i in range(8, 13)]
    assert b[7].degree() == 70
    return b[7].gcd(disc4(r))


def exclude_odd_pole(f):
    """Check even a freely padded fractional linear odd-trace test fails."""
    g = fmpz_poly([int(t) for t in f.all_coeffs()[::-1]])
    x = fmpz_poly([0, 1])

    def pair(e):
        # e[j] = elementary symmetric function of the 11 entries.
        p = [11]
        for i in range(1, 8):
            p.append(sum((-1)**(j-1)*e[j]*(i if i == j else p[i-j])
                         for j in range(1, i+1)))

        def odd(i):
            return (fmpz_poly([comb(i, k)*p[i-k] for k in range(i+1)])
                    - (11*x+p[1])**i)

        return [odd(3).resultant(odd(i)) for i in (5, 7)]

    assert all(pair([(-1)**j*g[11-j]*g[11]**(j-1) if j else 1 for j in range(8)]))
    vals = []
    for z in range(211):
        taylor = g(x+z)
        vals.append(pair([1]+[taylor[j]*taylor[0]**(j-1) for j in range(1, 8)]))
    polynomials = []
    for col in zip(*vals):
        a = list(col)
        h, base = fmpz_poly([]), fmpz_poly([1])
        for i in range(211):
            assert a[0] % factorial(i) == 0
            h += base*(a[0]//factorial(i))
            base *= x-i
            a = [k-j for j, k in zip(a, a[1:])]
        assert all(h(z) == y for z, y in enumerate(col))
        polynomials.append(h)
    h = polynomials[0].gcd(polynomials[1])
    print("odd resultants", [v.degree() for v in polynomials], "gcd degree", h.degree())
    while h.degree() > 0:
        common = h.gcd(g)
        assert common.degree() > 0
        h //= common
    assert h.degree() == 0


def positive():
    x = s.Symbol("x")
    p = 10007
    for b in (19, 20):
        h = 12*prod(x-i for i in range(-3, 3))+x+b
        r = (x+5)**2*(16-x*x)
        F = s.Poly(h*h-r, x)
        # Ascending coefficients of the square root at infinity after reversal.
        coeffs = F.all_coeffs()
        root = [s.Integer(12)]
        for i in range(1, 7):
            root.append((coeffs[i]-sum(root[k]*root[i-k] for k in range(1, i)))/24)
        assert s.Poly.from_list(root, x).as_expr() == h.expand()
        assert s.gcd(s.Poly(r, x), s.Poly(r.diff(x), x)).monic().as_expr() == x+5
        assert all(coeffs[:-1]) and (coeffs[-1] == 0) == (b == 20)
        if b == 19:
            f = F.transform(s.Poly(1, x), s.Poly(x-1, x))
            assert pole_gcd(reduce_poly(f, p), p) == nmod_poly([-1, 1], p)
            input_checks(F, [37, 13, 11])
            print("hidden pole gcd = z-1 mod", p)
        else:
            f = F.exquo(s.Poly(x, x))
            c, d = jet(f.all_coeffs(), True, p)
            assert c.degree() == 7 and c.gcd(d) == nmod_poly([0, 1], p)
            input_checks(f, [97, 191, 11])
            exclude_odd_pole(f)
            print("fixed pole pad gcd = u mod", p)
        q = 1000003
        monic = [int(t)*pow(int(f.LC()), -1, q) % q for t in f.all_coeffs()]
        assert len(rref(macaulay(forms(monic), 13), q)[1]) == 105
        print("rank 105 mod", q, "crossing support", [i for i in range(12, -1, -1) if F.nth(i)])


def obstruction():
    x = s.Symbol("x")
    f = s.Poly(x*prod(x*x-j*j for j in range(1, 6))+7*x**5-5*x**4+10*x**3+6*x**2+1, x)
    input_checks(f, [23, 37, 17])
    possible = set(range(2725))
    for p in (3061, 3137):
        h = pole_poly([int(a) for a in f.all_coeffs()[::-1]], p)
        assert h.degree() == 2724 and h.gcd(reduce_poly(f, p)).degree() == 0
        ds = cycles(h, p)
        print("pole polynomial", p, ds, flush=True)
        if p == 3061:
            assert ds == [3, 3, 4, 22, 555, 2137] and s.isprime(2137)
        else:
            assert ds == [1, 20, 216, 292, 2195]
        sizes = {0}
        for d in ds:
            sizes |= {i+d for i in sizes}
        possible &= sizes
    assert possible == {0, 2724}
    print("possible invariant sizes", sorted(possible))


def real_count(f):
    """Sturm variation at minus and plus infinity. Only positive rescalings."""
    a, b = f, f.derivative()
    signs = []
    while a:
        sgn = 1 if a.leading_coefficient() > 0 else -1
        signs.append((sgn*(-1)**a.degree(), sgn))
        if not b:
            break
        k = a.degree()-b.degree()+1
        scale = abs(b.leading_coefficient())**k
        r = -(scale*a % b)
        assert r.degree() < b.degree()
        a, b = b, r//r.content() if r else r
    minus, plus = zip(*signs)
    def changes(v):
        return sum(x != y for x, y in zip(v, v[1:]))
    return changes(minus)-changes(plus)


def tower():
    x = fmpz_poly([0, 1])
    E = 32*x**6-48*x**4+18*x**2-1
    q = E.derivative()
    v = 1+q*q
    assert v.gcd(v.derivative()).degree() == 0
    assert real_count(E(E)-x) == 36
    # X = t+q/(D*r), Y = E-1/(D*r), r^2 = v.
    # Split (D*r)^6 (X - E(Y)) into a+b*r.
    D = 10000
    a = D**6*v**3*x
    b = D**5*v**2*q
    for j in range(7):
        for k in range(j+1):
            c = E[j]*comb(j, k)*E**(j-k)*(-1)**k*D**(6-k)*v**((6-k)//2)
            if k % 2:
                b -= c
            else:
                a -= c
    g = a*a-v*b*b
    assert g.degree() == 132 and g.gcd(g.derivative()).degree() == 0
    assert g.gcd(v).degree() == 0
    print("sextic vs sextic, then one offset", real_count(E(E)-x), real_count(g))
    for p, ds in [(13, [3, 3, 23, 45, 58]), (61, [1, 131]), (103, [3, 16, 113])]:
        assert cycles(nmod_poly([int(z) for z in g.coeffs()], p), p) == ds
        print("offset", p, ds)
    t, a, b = s.symbols("t a b")
    Q = (t-a)**2+b**2
    for j, h in enumerate([(t-a)/s.sqrt(Q), (a*t-a*a-b*b)/s.sqrt(Q)]):
        assert s.simplify(s.diff(h, t)-t**j*b**2/Q**s.Rational(3, 2)) == 0


if __name__ == "__main__":
    boundary()
    positive()
    tower()
    obstruction()
