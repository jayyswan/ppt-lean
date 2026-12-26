"""Universal level-11 resolvent identity over Q.  Run with python-flint.

See Level11-sextic.md for the degree bound that makes this an identity
check for all short Weierstrass equations. No torsion points are inputs.
"""
from flint import fmpq, fmpq_poly as Poly, nmod_poly

X = Poly([0, 1])


def division_polynomials(a, b):
    # H_n = psi_n for odd n, psi_n / (2y) for even n.
    x = X
    F = 4 * (x**3 + a*x + b)
    H = [Poly([]), Poly([1]), Poly([1]),
         3*x**4 + 6*a*x**2 + 12*b*x - a*a,
         2*(x**6 + 5*a*x**4 + 20*b*x**3 - 5*a*a*x**2
            - 4*a*b*x - 8*b*b - a**3)]
    for n in range(5, 12):
        m = n // 2
        if n % 2:
            u, v = H[m+2]*H[m]**3, H[m-1]*H[m+1]**3
            H.append(u - F**2*v if m % 2 else F**2*u - v)
        else:
            H.append(H[m]*(H[m+2]*H[m-1]**2 - H[m-2]*H[m+1]**2))
    assert H[11].degree() == 60 and H[11][60] == 11
    return F, H


def kernel_data(a, b):
    F, H = division_polynomials(a, b)
    g = H[11] / 11
    assert g.gcd(g.derivative()) == 1
    reps = [X]
    for m in range(2, 6):
        num, den = H[m+1]*H[m-1], H[m]**2
        if m % 2:
            num *= F
        else:
            den *= F
        unit, inv, _ = den.xgcd(g)
        assert unit == 1
        reps.append((X - num*inv) % g)
    t = sum(3*x**2 + a for x in reps) % g
    w = sum(5*x**3 + 3*a*x + 2*b for x in reps) % g
    ac, bc = a - 10*t, b - 14*w
    dc = -16*(4*ac**3 + 27*bc**2) % g
    return g, dc, reps


def resolvent(a, b):
    A, B = -48*a, 864*b
    d = -16*(4*a**3 + 27*b**2)
    assert d != 0 and A**3 - B**2 == 1728*d
    u = (X**12 + d*(-990*X**6 + 440*A*X**4 + 165*B*X**3
                    + 22*A**2*X**2 + A*B*X - 11*d))
    return d, u


def moments(g, h, count):
    """Trace of h^k on Q[X]/g, via g'/g at infinity for monic g."""
    n = g.degree()
    assert g[n] == 1
    p = g.derivative()
    traces = []
    for k in range(count):
        p = p*h % g
        traces.append(p[n-1])
    return traces


def from_moments(traces):
    c = [fmpq(1)]
    for k in range(1, len(traces)+1):
        c.append(-sum(c[k-i]*traces[i-1] for i in range(1, k+1)) / k)
    return Poly(c[::-1])


def check(a, b):
    d, u = resolvent(a, b)
    g, dc, _ = kernel_data(a, b)
    left = moments(g, dc, 12)
    right = moments(u, X**12 / d, 12)
    for k, (s, t) in enumerate(zip(left, right), 1):
        assert s == 5*t, (a, b, k, s, 5*t)
    return from_moments(right)


def q_check():
    # Independent coefficient derivation from f = eta(tau)^2 eta(11*tau)^2.
    f = X
    for n in range(1, 12):
        f = f*(1-X**n)**2*(1-X**(11*n))**2 % X**12
    c = [(-1)**(k+1)*11*(f**k)[11]/k for k in range(2, 12)]
    assert f[11] == 1 and c == [0, 0, 0, 0, -990, 0, 440, 165, 22, 1]
    print("q check, c2..c11:", c)
    print("U support:", [i for i, z in enumerate(resolvent(1, 1)[1]) if z][::-1])


def collision_check():
    # v = u^12/d^2. Its m-th power sum has degree <= m in j.
    # Recover s_0,...,s_22 at distinct rational j, then compute the
    # discriminant as det(s_{i+j}) by fraction-free elimination.
    traces = [Poly([]) for _ in range(23)]
    basis = Poly([1])
    for b in range(23):
        d, u = resolvent(1, b)
        j = fmpq((-48)**3, d)
        values = [12] + moments(u, X**12 / (d*d), 22)
        for k, value in enumerate(values):
            traces[k] += basis*((value-traces[k](j))/basis(j))
            assert traces[k].degree() <= k
        basis *= X-j
    m = [[traces[i+j] for j in range(12)] for i in range(12)]
    prev = Poly([1])
    for i in range(11):
        pivot = m[i][i]
        assert pivot
        for j in range(i+1, 12):
            for k in range(i+1, 12):
                v = pivot*m[j][k] - m[j][i]*m[i][k]
                m[j][k], rem = divmod(v, prev)
                assert not rem
        prev = pivot
    disc = m[11][11]
    rest, rem = divmod(disc, X**8*(X-1728)**6)
    assert not rem and disc.degree() == 120
    assert rest(0) and rest(1728)
    common = rest.gcd(rest.derivative())
    assert common.gcd(rest.derivative().derivative()) == 1
    assert common.degree() == 53
    print("disc degree 120, orders 8 and 6 at j=0 and 1728,",
          "all other zeros double (53 distinct)")
    for j, r in [(0, 3), (1728, 2)]:
        h = from_moments([t(j) for t in traces[1:13]])
        red = h / h.gcd(h.derivative())
        assert red**r == h
        print("j=%d: %d values of multiplicity %d" % (j, red.degree(), r))


def evaluate_mod(f, z, g):
    out = Poly([])
    for k in range(f.degree(), -1, -1):
        out = (out*z+f[k]) % g
    return out


def sum_over_lines(g, dc, h, val):
    """Interpolate the sum of val over the lines above each D in h."""
    # Trace of val*H(Z)/(Z-dc), using H(dc)=0 in the torsion algebra.
    factor = g.derivative()*val % g
    q = Poly([1])
    coeff = []
    for k in range(h.degree()-1, -1, -1):
        coeff.append((factor*q % g)[g.degree()-1] / 5)
        q = (dc*q + h[k]) % g
    assert not q
    one, inv, _ = h.derivative().xgcd(h)
    assert one == 1
    return (Poly(coeff[::-1])*inv) % h


def legendre_fibres(c):
    """Return d, U and a dictionary r -> (H_r, coefficient equations).

    At each root D of H_r the five lists give monic degree-r equations
    in descending order for the five nonleading coefficients of the
    quintic in theta. Entries are polynomials in D. Each equation lists
    the choices across the r lines. See Level11-sextic.md for selection.
    """
    c = fmpq(c)
    assert 0 < c < 1
    shift = (1+c)/3
    a, b = c-3*shift**2, c*shift-2*shift**3
    d, u = resolvent(a, b)
    h = from_moments(moments(u, X**12/d, 12))
    g, dc, reps = kernel_data(a, b)
    coeff = [Poly([1])]
    for x in reps:
        xx = x+shift
        one, inv, _ = (xx-c).xgcd(g)
        assert one == 1
        theta = (xx-1)*inv % g
        padded = coeff+[Poly([])]
        coeff = [coeff[0]] + [(padded[k]-theta*coeff[k-1]) % g
                              for k in range(1, len(padded))]
    fibres = {}
    for hr, r in h.factor_squarefree()[1]:
        hr = hr / hr[hr.degree()]
        assert 1 <= r <= 3
        gr = g.gcd(evaluate_mod(hr, dc, g))
        assert gr.degree() == 5*r*hr.degree()
        equations = []
        for v in coeff[1:]:
            traces = [sum_over_lines(gr, dc, hr, v**k) for k in range(1, r+1)]
            eq = [Poly([1])]
            for k in range(1, r+1):
                eq.append((-sum(eq[k-i]*traces[i-1] for i in range(1, k+1))/k) % hr)
            # Check every candidate equation on every torsion pair it covers.
            test = Poly([])
            for t in eq:
                test = (test*v + evaluate_mod(t, dc, gr)) % gr
            assert not test
            equations.append(eq)
        fibres[r] = hr, equations
    return d, u, fibres


def legendre_quintic(c):
    """Return U and the descending quintic coefficients in Q[u]/U
    when the twelve quotient discriminants are distinct.
    """
    d, u, fibres = legendre_fibres(c)
    if set(fibres) != {1}:
        raise ValueError("Use legendre_fibres(c) for repeated labels")
    coeff = [Poly([1])] + [-eq[1] for eq in fibres[1][1]]
    return u, [evaluate_mod(t, X**12/d, u) for t in coeff]


def example():
    u, coeff = legendre_quintic(fmpq(3, 10))
    d = fmpq(441, 625)
    assert resolvent(fmpq(-79, 300), fmpq(-221, 6750)) == (d, u)
    h = from_moments(moments(u, X**12/d, 12))
    for p, expected in [(73, [12]), (101, [12]), (113, [1, 11]), (181, [1, 11])]:
        for poly in [u, h]:
            red = nmod_poly([int(z.numerator)*pow(int(z.denominator), -1, p) % p
                             for z in poly], p)
            assert red.gcd(red.derivative()).degree() == 0
            assert sorted(t.degree() for t, _ in red.factor()[1]) == expected
        print("c=3/10, U and H mod", p, expected)
    # Certify which real u makes the small root and bracket it by signs.
    for a, b, expected in [(-2, -1, [-1, 1]), (13, 14, [-1, -1])]:
        lo, hi = fmpq(a, 100), fmpq(b, 100)
        assert u(lo)*u(hi) < 0
        # On each interval U' has fixed sign. Check via its value at
        # the midpoint and a uniform absolute bound on U''.
        radius = max(abs(lo), abs(hi))
        bound2 = sum(k*(k-1)*abs(u[k])*radius**(k-2) for k in range(2, 13))
        assert abs(u.derivative()((lo+hi)/2)) > (hi-lo)*bound2/2
        for _ in range(100):
            mid = (lo+hi)/2
            if u(lo)*u(mid) < 0:
                hi = mid
            else:
                lo = mid
        signs = []
        for z in [fmpq(24022, 10**6), fmpq(24023, 10**6)]:
            v = sum(t*z**(5-k) for k, t in enumerate(coeff))
            bound = sum(k*abs(v[k]) for k in range(1, 12))
            assert abs(v(lo)) > (hi-lo)*bound
            signs.append(1 if v(lo)>0 else -1)
        assert signs == expected
        print("u in (%d/100,%d/100), quintic endpoint signs" % (a, b), signs)


def lift_check():
    """All perturbations of the elementary unipotent mod 121, by linearity."""
    from flint import fmpz_mat as Matrix
    g = Matrix([[1, 1], [0, 1]])
    for k in range(4):
        h = Matrix(2, 2)
        h[k//2, k % 2] = 1
        v = (g+11*h)**11
        assert [int(t) % 121 for t in v.entries()] == [1, 11, 0, 1]
    print("Unipotent lift mod 121 verified on all four perturbation directions")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    q_check()
    for b in range(13):
        h = check(1, b)
        print("a=1, b=%2d: all 12 traces match, distinct values %2d"
              % (b, 12-h.gcd(h.derivative()).degree()))
    check(0, 1)
    print("Universal identity verified over Q. Extra j=0 check passed.")
    collision_check()
    _, _, fibres = legendre_fibres(fmpq(1, 2))
    assert set(fibres) == {2} and fibres[2][0].degree() == 6
    print("c=1/2: recovered five quadratic coefficient equations over a sextic")
    example()
    lift_check()


if __name__ == "__main__":
    main()
