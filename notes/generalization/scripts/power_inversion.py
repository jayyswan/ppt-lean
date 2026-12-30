"""Replay POWER-INVERSION.md using sympy and python-flint.

With --search, locate primes for the specialization test. By default
recheck the listed witnesses. No floating-point root selection.
"""

import sys
import mpmath as mp
import sympy as sp
from flint import nmod_poly

c, t = sp.symbols("c t")


def polynomial(n):
    derivative = sp.Poly(sp.diff(sp.legendre(n, c), c), c, domain=sp.QQ)
    nonzero = derivative.exquo(sp.Poly(c**(1-n%2), c, domain=sp.QQ)).monic()
    expected = (1-c**2)*derivative.as_expr().subs(c, -c)/(n*(n+1))
    assert sp.expand(sp.legendre(n+1, -c)+2*c*sp.legendre(n, -c)
                     + sp.legendre(n-1, -c)-expected) == 0
    b = [sp.S.Zero]*(n+1)
    for j in range(n-1, 0, -1):
        b[j-1] = sp.expand((sp.Integer(j == n-1)-(2*j+3)*c*b[j]-(j+1)*b[j+1])/(j+2))
    obstruction = sp.Poly(3*c*b[0]+b[1], c, domain=sp.QQ)
    assert obstruction.monic() == derivative.monic()
    assert sp.gcd(nonzero, sp.Poly(b[0], c, domain=sp.QQ)).degree() == 0
    assert nonzero.count_roots(-1, 1) == nonzero.degree()
    if n == 3:
        assert sp.expand(b[0]+b[1]*t-(t-sp.Rational(5, 3)*c)/4) == 0
    return nonzero


def reduction(n, p, a):
    x = nmod_poly([0, 1], p)
    b = [0]*(n+1)
    for j in range(n-1, 0, -1):
        b[j-1] = ((int(j == n-1)-(2*j+3)*a*b[j]-(j+1)*b[j+1])*pow(j+2, -1, p)) % p
    assert (3*a*b[0]+b[1]) % p == 0
    q = x*x+2*a*x+1
    B = nmod_poly(b, p)
    assert q*B.derivative()+3*(x+a)*B == x**(n-1)
    f = q**3*B**2-1
    assert f.derivative() == 2*x**(n-1)*q**2*B
    assert f.degree() == 2*n+2
    return f


def factor_pattern(f):
    if f.gcd(f.derivative()).degree():
        return []
    unit, factors = f.factor()
    product = f*0+unit
    for g, multiplicity in factors:
        assert multiplicity == 1 and g.degree() > 0
        product *= g
    assert product == f
    return sorted(g.degree() for g, _ in factors)


def check_norm(n, coeffs, p):
    """Interpolate Res_c(H(c), F(t)-1) at the full degree bound.

    H monic mod p, so a drop of c-degree at an evaluation is harmless.
    """
    x = nmod_poly([0, 1], p)
    h = nmod_poly(coeffs, p)
    h *= pow(int(h[h.degree()]), -1, p)
    assert h.degree() == n-2 and h.gcd(h.derivative()).degree() == 0
    b = [x*0]*(n+1)
    for j in range(n-1, 0, -1):
        b[j-1] = ((int(j == n-1)-(2*j+3)*x*b[j]-(j+1)*b[j+1])
                  * pow(j+2, -1, p)) % h
    assert (3*x*b[0]+b[1]) % h == 0
    def value(t0):
        q = 1+2*t0*x+t0*t0
        a = x*0
        for bi in reversed(b[:n-1]):
            a = a*t0+bi
        return int(h.resultant((q**3*a**2-1) % h))
    bound = (2*n+2)*h.degree()
    norm, basis = x*0, x*0+1
    for i in range(bound+1):
        norm += basis*((value(i)-int(norm(i)))*pow(int(basis(i)), -1, p) % p)
        basis *= x-i
    assert int(norm(2*bound)) == value(2*bound)
    assert norm.degree() == bound and norm.gcd(norm.derivative()).degree() == 0
    print(f"[exact mod p] n={n}, prime={p}, squarefree norm degree {bound}")
    check_width(n, p, h, b[:n-1])


def check_width(n, p, h, b):
    """Directly check W=(1+c)*T**n on the entire set of conjugate pairs.

    Compute power sums first over T and then over c, without factoring
    in the shear algebra. The reduction need not split h over F_p.
    """
    cvar = nmod_poly([0, 1], p)
    zero = cvar*0
    one = zero+1
    def multiply(f, g):
        result = [zero]*(len(f)+len(g)-1)
        for i, a in enumerate(f):
            for j, d in enumerate(g):
                result[i+j] = (result[i+j] + a*d) % h
        return result
    q = [one, 2*cvar, one]
    f = multiply(b, b)
    for _ in range(3):
        f = multiply(f, q)
    f[0] = f[0]-1
    N = 2*n+2
    assert len(f) == N+1 and f[N]*(n+1)**2 == one
    coeff = [(a*(n+1)**2) % h for a in reversed(f)]
    nz = [(k, a) for k, a in enumerate(coeff) if k and a]
    assert {N-k for k, _ in nz} == {0, *range(n, N)}
    # For monic h of degree m, trace(a)=[x^(m-1)] (h' a mod h).
    m = h.degree()
    dh = h.derivative()
    # Newton recurrence in (F_p[c]/h)[T], keeping only the last N sums.
    sums = [zero]*(N+1)
    scale = one
    power = [N*m]
    for exponent in range(1, n*N*m+1):
        total = zero
        for k, a in nz:
            if k > exponent:
                break
            total = total + a*(exponent if k == exponent else sums[(exponent-k) % (N+1)])
        s = (-total) % h
        sums[exponent % (N+1)] = s
        if exponent % n == 0:
            scale = scale*(1+cvar) % h
            power.append(int((dh*scale*s % h)[m-1]))
    # Newton identities in the prime field for all N*m widths.
    cs = [1]
    for i in range(1, N*m+1):
        cs.append(-sum(cs[i-k]*power[k] for k in range(1, i+1))*pow(i, -1, p) % p)
    charpoly = nmod_poly(cs[::-1], p)
    assert charpoly.degree() == N*m and charpoly.gcd(charpoly.derivative()).degree() == 0
    print(f"[exact mod p] n={n}, prime={p}, squarefree WIDTH degree {N*m},"
          f" trace={power[1]}, constant={cs[-1]}")


def certify(n, shear, witnesses):
    assert shear.is_irreducible
    coeffs = list(map(int, reversed(shear.clear_denoms()[1].all_coeffs())))
    deg = 2*n+2
    support = set()
    found = set()
    primes = sp.primerange(100, 10000) if "--search" in sys.argv else sorted(witnesses)
    for p in primes:
        assert p > deg and sp.isprime(p)
        h = nmod_poly(coeffs, p)
        if h.degree() != shear.degree() or h.gcd(h.derivative()).degree():
            continue
        for root, mult in h.roots():
            a = int(root)
            if "--search" not in sys.argv and witnesses[p] != a:
                continue
            assert mult == 1 and h(a) == 0 and a not in (0, 1, p-1)
            f = reduction(n, p, a)
            pat = factor_pattern(f)
            tag = None
            if pat == [deg]:
                tag = "transitive"
            if any(deg//2 < k <= deg-3 and sp.isprime(k) for k in pat):
                tag = "long prime"
            if tag and tag not in found:
                print(f"[exact mod p] n={n}, prime={p}, c={a}, {pat} ({tag})")
                support.update(i for i in range(deg+1) if f[i])
                found.add(tag)
                break
        if len(found) == 2:
            break
    assert len(found) == 2
    assert support == {0, *range(n, deg+1)}
    print("[exact] support", sorted(support, reverse=True))
    for p in (1000003, 1000033):
        assert sp.isprime(p)
        check_norm(n, coeffs, p)


def draw(n, shear):
    """Evaluate (8) from the length alone. Check (9) afterwards."""
    mp.mp.dps = 75
    interval, multiplicity = shear.intervals(eps=sp.Rational(1, 10**82))[-1]
    assert multiplicity == 1
    mid = sum(interval)/2
    a = mp.mpf(int(mid.p))/int(mid.q)
    assert 0 < a < 1
    b = [mp.mpf(0)]*(n+1)
    for j in range(n-1, 0, -1):
        b[j-1] = (int(j == n-1)-(2*j+3)*a*b[j]-(j+1)*b[j+1])/(j+2)
    D = (1+a)/mp.sqrt(1-a*a)
    length = D*n*(1-b[0])
    def arc(x):
        return mp.quad(lambda u: mp.sqrt((1+a)**2+D**2*(a+mp.root(u, n))**2), [0, x])
    x = mp.findroot(lambda x: arc(x)-length, (n/3, n))
    width = (1+a)*x
    T = mp.root(width/(1+a), n)
    U = mp.sqrt(1+2*a*T+T*T)**3*mp.polyval(b[::-1], T)
    assert abs(U-1) < mp.mpf("1e-60")
    print(f"[numerical] n={n}", *(f"{tag}={mp.nstr(v, 29)}"
          for tag, v in (("c", a), ("length", length), ("width", width), ("T", T))))


if __name__ == "__main__":
    shears = {n: polynomial(n) for n in range(3, 23)}
    print("[exact] n=3..22: Legendre coefficient, primitive, nonzero B(0), real roots")
    certify(6, shears[6], {113: 72, 173: 167})
    certify(22, shears[22], {227: 151, 281: 153})
    for n in (6, 22):
        draw(n, shears[n])
