"""Exact checks in the 12-slot algebra. Run with Python and SymPy."""
from sympy import Poly, QQ, Rational, diff, expand, symbols, cancel, invert

x, z, y = symbols("x z y")


def poly(f):
    return Poly(f, x, domain=QQ)


def product(xs):
    ans = 1
    for a in xs:
        ans *= a
    return expand(ans)


def sqrt_top(N):
    # z^12 N(1/z) at z=0
    h = [1]
    for k in range(1, 8):
        h.append((N.nth(12-k)-sum(h[i]*h[k-i] for i in range(1, k)))/2)
    return poly(sum(h[i]*x**(6-i) for i in range(7))), h[7]


def check(k):
    # k nonreal pairs. The other 6-k centers lie to the right of 3.
    centers = list(range(4, 10-k)) + [Rational(i, 6) for i in range(1, k+1)]
    H0 = product(x-c for c in centers)
    R0 = product(x-i for i in range(4))/10**8
    N = poly(H0**2-R0)
    assert N.gcd(N.diff()).degree() == 0
    real = N.count_roots()
    assert real == 12-2*k
    H, residual = sqrt_top(N)
    R = H*H-N
    assert residual == 0 and H == poly(H0) and R == poly(R0)
    # The derivative of h_7 in direction V(x) is -1/2 sum H(x_i)V(x_i).
    # For V=H the sum is tr(H^2). Verify the derivative using a resultant.
    trace = sum(((H**2*poly(x**i)) % N).nth(i) for i in range(12))
    assert trace != 0
    # det(tI - x - zH(x)) to first order in z, by differentiating the norm
    # = N(t)-z (N'(t) H(t) mod N(t)).
    variation = (N.diff()*H) % N
    assert sqrt_top(N+variation)[0].degree() == 6
    h = [1]
    for j in range(1,8):
        t = N.nth(12-j)-z*variation.nth(12-j)
        h.append(expand((t-sum(h[i]*h[j-i] for i in range(1,j)))/2))
    assert diff(h[7],z).subs(z,0) == -trace/2

    def inv(a):
        return invert(a, N)

    one = poly(1)
    # X=c/x where c=R'(0).  Y=c H(x)/x^2.
    c = R.nth(1)
    X = (inv(poly(x))*c) % N
    Y = (H*inv(poly(x**2))*c) % N
    roots = sorted(c/i for i in range(1,4))
    cubic = product((X-one*e).as_expr() for e in roots)
    assert (Y**2-poly(cubic)) % N == poly(0)
    tangent = (poly(diff(product(x-e for e in roots),x)).compose(X)*inv(Y*2)) % N
    doubled = (tangent**2+one*sum(roots)-X*2) % N
    squares = []
    for e in roots:
        const = product(e-f for f in roots if f != e)
        w = (((X-one*e)**2-one*const)*inv(Y*2)) % N
        assert (w**2-doubled+one*e) % N == poly(0)
        squares.append(w)
    s = squares[-1]
    for w, e in zip(squares[:2], roots):
        assert (w**2-s**2-one*(roots[-1]-e)) % N == poly(0)
    # Check separation by s^2, and independently the support of the actual
    # characteristic polynomial for s (no genericity inference).
    def charpoly(w):
        return Poly(N.resultant(Poly(z-w.as_expr(), x, domain=QQ[z])),z,domain=QQ)

    D = charpoly((s*s) % N)
    assert D.degree() == 12 and D.gcd(D.diff()).degree() == 0
    print(f"{k} conjugate pairs, {real} real. Support of charpoly(s):",
          [i for (i,), coeff in charpoly(s).terms() if coeff])


if __name__ == "__main__":
    for k in range(6):
        check(k)
