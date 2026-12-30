"""Checks for ../POWER-PERIODS.md.  Python 3 with sympy and mpmath.

Run with python notes/generalization/scripts/power_periods.py
The symbolic tests and the numerical replay are deliberately separate.
No floating-point value is used in the proof.
"""

import mpmath as mp
import sympy as sp
from math import gcd, isqrt


def check_plain_graph():
    x, p = sp.symbols("x p", positive=True)
    d = p+1
    w = sp.sqrt(1+d**2*x**(2*p))
    assert sp.simplify(sp.diff(x*w, x)-d*w+p/w) == 0
    pull = -(x**-2)**((p-3)/2)*sp.diff(x**-2, x)/(2*sp.sqrt(x**(-2*p)+d**2))
    assert sp.simplify(pull-1/w) == 0
    for prime in (3, 5, 7, 11, 13):
        chars = set(range(1, (prime+1)//2))
        assert [i for i in range(1, prime) if
                {i*j % prime for j in chars} == chars] == [1]
        m = 6*prime
        d0 = prime+1
        prior = 6*prime*d0
        for _ in range(3):
            N = d0*m
            H = N**prime//d0
            B = 1+H*H
            assert isqrt(B)**2 != B and gcd(B, prior) == 1
            assert d0*d0*B == N**(2*prime)+d0*d0
            prior *= B
            m *= B
    print("[exact] plain graph: symbolic reduction (A), character and crop checks")
    mp.mp.dps = 60
    length = mp.quad(lambda t: mp.sqrt(1+36*t**10), [0, 1])
    # Independently evaluate the integral on the quotient with X=cosh(u).
    arc = mp.quad(lambda u: mp.cosh(u)*mp.sinh(u)/mp.sqrt(mp.cosh(u)**5+36),
                  [0, 1, 4, 20, mp.inf])
    assert abs(length-mp.sqrt(37)/6-5*arc/12) < mp.mpf("1e-50")
    print("[numerical] length y=x^6 from 0 to 1 =", mp.nstr(length, 32))


def check_moments():
    # Factor t**r out *before* differentiating.  This avoids branch choices.
    t, r, c = sp.symbols("t r c")
    q = 1 + 2*c*t + t**2
    w = sp.sqrt(q)
    # d[t**r F(t)] in units of t**(r-1)/w
    def differential(f):
        return sp.cancel(w*(r*f + t*sp.diff(f, t)))
    assert sp.cancel(differential(w) - (r*q + c*t + t**2)) == 0
    assert sp.cancel(differential((t+c)/w) -
                     (r*(t+c) + (1-c**2)*t/q)) == 0
    # In the quotient by the algebraic endpoint terms, use L_r and L_(r+1).
    l, m = sp.symbols("L M")
    i1 = ((r+2)*m + c*r*l)/(1-c**2)
    i0 = (r+1)*l - c*i1
    di = r*(i1+c*i0)/(1-c**2)
    det = sp.factor(sp.Matrix([i0, di]).jacobian([l, m]).det())
    assert sp.cancel(det-r*(r+1)*(r+2)/(1-c**2)**2) == 0
    # Substitution t=1/u on powers t^(r-1) dt / sqrt(Q(t)).
    assert sp.cancel(t**2*q.subs(t, 1/t) - q) == 0
    print("[exact] (2),(3), determinant L -> (I,dI) =", det)


def centralizer(p):
    """Dimension over F_2 commuting with two reflections on the root module.

    Use the classes e_0,...,e_(p-2), with e_(p-1) their sum.  Pack one
    linear equation in the (p-1)^2 unknown entries of X per Python int.
    """
    n = p - 1
    pivots = {}
    for b in (0, 1):
        columns = [[i for i in range(n) if (b-j) % p in (i, n)]
                   for j in range(n)]
        for i in range(n):
            for j in range(n):
                row = 0
                for k in columns[j]:
                    row ^= 1 << (i*n+k)
                for k, col in enumerate(columns):
                    if i in col:
                        row ^= 1 << (k*n+j)
                while row:
                    pivot = row.bit_length()-1
                    if pivot not in pivots:
                        pivots[pivot] = row
                        break
                    row ^= pivots[pivot]
    return n*n-len(pivots)


def check_cover(p):
    g = (p-1)//2
    x, z = sp.symbols("x z")
    if not sp.isprime(p):
        # The period construction also covers composite odd n.
        assert p % 2 == 1
    ds = [sp.Poly(2, x), sp.Poly(x, x)]
    for _ in range(2, p+1):
        ds.append(ds[-1]*sp.Poly(x, x)-ds[-2])
    dp = ds[-1].as_expr()
    assert sp.expand(dp.subs(x, z+1/z)-z**p-z**(-p)) == 0
    for j in range(g):
        h = -sp.chebyshevu(g-1-j, x/2).expand()
        pull = h.subs(x, z+1/z)*(1-1/z**2)*z**(g+1)
        assert sp.expand(pull-z**j+z**(p-1-j)) == 0
    # Check the two real Fourier matrices exactly by primitive roots.
    # r_j=(2j+1)/(2p), w=exp(pi i/(2p)), w^(4p)=1.
    # Products of phase rows summed over each parity vanish off-diagonal.
    ring = sp.Poly(sp.cyclotomic_poly(4*p, z), z)
    for parity in (0, 1):
        for j in range(g):
            for l in range(j+1):
                terms = [0]*(4*p)
                for k in range(1+int(parity == 0), 2*g+1, 2):
                    for a, b in ((1, 1), (-1, -1), (1, -1), (-1, 1)):
                        exponent = k*((2*j+1)*a + (2*l+1)*b)
                        terms[exponent % (4*p)] += 1 if a == b else (-1)**(k+1)
                product = sp.Poly.from_list(terms[::-1], z).rem(ring)
                assert product.as_expr() == ((-1)**(parity+1)*p if l == j else 0)
    if not sp.isprime(p):
        print(f"[exact] n={p} cover, pullbacks and both Fourier blocks (composite)")
        return
    d = 3 if p >= 11 else 6
    assert d % 3 == 0 and d % 9
    for sign in (-1, 1):
        q = 2*d + sign
        assert sp.isprime(q) and q >= 5 and p != q
        assert sp.diff(dp, x).subs(x, 2*sign) == p**2
        assert (d*dp.subs(x, 2*sign)+1) == sign*q
        h = sp.Poly(d*dp+1, x, modulus=q).monic()
        repeated = h.gcd(h.diff())
        assert repeated.degree() == g and repeated.gcd(repeated.diff()).degree() == 0
        assert h == sp.Poly(x-2*sign, x, modulus=q)*repeated**2
    dim = centralizer(p)
    assert dim == g
    indices = [i + shift for j in range(g) for i in (2*j+1, 2*p-2*j-1)
               for shift in (0, 2*p)]
    assert len(set(indices)) == 4*g
    print(f"[exact] p={p} cover, pullbacks, Fourier blocks, nodes at {2*d-1},{2*d+1},"
          f" dim centralizer={dim}, lengths={2*len(indices)}")


def replay(p=11):
    """From actual speeds in x to periods, checked against independent formulas."""
    mp.mp.dps = 60
    c = mp.mpf(1)/6
    g = (p-1)//2
    errors = []
    def check(a, b):
        errors.append(abs(a-b)/max(1, abs(b)))

    def length(s, a):
        # Use the actual speed of (1) on a compact interval.
        return mp.quad(lambda x: mp.sqrt(1-a*a+(a+x**(1/s))**2), [0, 1])

    def read(s, a):
        l = length(s, a)/s
        m = length(s+1, a)/(s+1)
        end = mp.sqrt(2+2*a)
        i1 = ((s+2)*m-end-a*(end-s*l))/(1-a*a)
        i0 = (s+1)*l-end-a*i1
        di = (s*(i1+a*i0)-(1+a)/end)/(1-a*a)
        return i0, di, s*l

    for j in range(g):
        r = mp.mpf(2*j+1)/(2*p)
        for sign in (1, -1):
            a = c*sign
            u, du, arc = read(r, a)
            v, dv, _ = read(1-r, a)
            m = u+v
            dm = du+dv
            if j == 0 and sign == 1:
                print("[numerical] first arc =", mp.nstr(arc, 32))
                print("[numerical] M_(1/22)(1/6) =", mp.nstr(m, 32))
            factor = mp.pi/mp.sin(mp.pi*r)
            check(m, factor*mp.hyp2f1(r, 1-r, 1, (1-a)/2))
            check(dm, -factor*r*(1-r)/2*mp.hyp2f1(1+r, 2-r, 2, (1-a)/2))
            # Directly integrate the two open Abel coordinates on C using
            # X=sign*(h^2+1/h^2), 0<h<=1, in the second-kind test as well.
            phase = 1 if sign == 1 else 1j*(-1)**j
            def on_curve(h, dotted):
                x = sign*(h**2+h**-2)
                dx = 2*sign*(h-h**-3)
                y = mp.sqrt(1+2*a*h**(2*p)+h**(4*p))/h**p
                if sign == -1:
                    y *= 1j*(-1)**(g+1)
                w = -mp.chebyu(g-1-j, x/2)*dx/y
                return -w/y**2 if dotted else w
            check(phase*(u-v)/p, mp.quad(lambda h: on_curve(h, False), [0, 1]))
            check(sign*phase*(du-dv)/p, mp.quad(lambda h: on_curve(h, True), [0, 1]))
    print(f"[numerical] {len(errors)} unit-interval checks, max scaled discrepancy",
          mp.nstr(max(errors), 5))
    assert max(errors) < mp.mpf("1e-48")

    # Independent integral check of (10), including a reciprocal pair.
    # On z = w*h^2 the parameter on the base is X=z+1/z, with v
    # obtained by rotating the positive sheet. Use both rotations.
    errors.clear()
    zeta = mp.exp(2j*mp.pi/p)
    lam = zeta**(-g)
    def pulled(h, w, dotted):
        z = w*h**2
        x = z+1/z
        dx = 2*w*h*(1-1/z**2)
        y = mp.sqrt(1+2*c*h**(2*p)+h**(4*p))/h**p
        omega = -mp.chebyu(g-1, x/2)*dx/y
        return -omega/y**2 if dotted else omega

    half = mp.mpf("0.5")
    for left, right in [(half, 1), (half, 2)]:
        for dotted in [False, True]:
            def integrand(h):
                q = 1+2*c*h**(2*p)+h**(4*p)
                base = 2*p/mp.sqrt(q)
                return -base*h**(2*p)/q if dotted else base
            def interval(fun):
                return mp.quad(fun, [left, 1, right] if right > 1 else [left, right])
            u = interval(integrand)
            v = interval(lambda h: h**(2*p-2)*integrand(h))
            alpha = interval(lambda h: pulled(h, 1, dotted))
            delta = interval(lambda h: pulled(h, zeta, dotted)-pulled(h, 1/zeta, dotted))
            check(alpha, (u-v)/p)
            check(delta, (lam-1/lam)*(u+v)/p)
            if left*right == 1:
                check(alpha, 0)
            else:
                assert abs(alpha) > mp.mpf("1e-10")
            assert abs(delta) > mp.mpf("1e-10")
    print("[numerical] subarcs incl. reciprocal endpoints, max scaled discrepancy",
          mp.nstr(max(errors), 5))
    assert max(errors) < mp.mpf("1e-48")


if __name__ == "__main__":
    check_plain_graph()
    check_moments()
    for n in (5, 7, 9, 11, 13, 23):
        check_cover(n)
    replay()
