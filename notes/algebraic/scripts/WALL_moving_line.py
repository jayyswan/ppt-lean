"""Exact quotient-algebra calculations for Wall-Offset-Moving-Line.md.

Run without arguments for symbolic checks. For an input of degree n use
moving_line(f, [(p, q, rho), ...]) with Q=(t-p)^2+q^2 and rho^2=Q mod f.
The caller supplies a monic minimal polynomial and n-3 witnessed forms.
The routine works over QQ. It never uses a real embedding of the input.
"""
from sympy import (Matrix, Poly, QQ, Rational, cancel, diff, expand, factorial,
                   gcd, invert, symbols, zeros)

t, z, c = symbols("t z c")


def cleared_columns(f):
    """f(t)=0. Return f(z)^2 times D_c of the simple pole, and its z derivative."""
    a = f.subs(t, z)
    u = cancel((f-a)/(t-z))
    v = expand(2*a*u + (c-z)*(u*diff(a, z)-a*diff(u, z)))
    return v, diff(v, z)


def direction_content(delta, n):
    """Return finite gcd in z and multiplicity at infinity, or None if identically zero."""
    if delta == 0:
        return None
    r = Poly(delta, c)
    assert r.degree() <= n-1
    polynomials = [Poly(a, z, domain=QQ) for a in r.all_coeffs() if a != 0]
    g = polynomials[0]
    for a in polynomials[1:]:
        g = gcd(g, a)
    infinity = 3*n-8-max(a.degree() for a in polynomials)
    assert infinity >= 0
    return g.monic().as_expr(), infinity


def moving_line(f, forms):
    """Return Delta, (finite content, infinity order), cleared kernel matrix.

    At a finite pole away from f, if the last two kernel coordinates are l,m,
    the support coefficients of g1,g2 are l*f^2 + 2*m*f*f', m*f^2 at that pole.
    """
    fp = Poly(f, t, domain=QQ).monic()
    f = fp.as_expr()
    n = fp.degree()
    if n < 4 or len(forms) != n-3 or not fp.is_sqf:
        raise ValueError("Need squarefree f and n-3 forms")

    def col(expr):
        poly = Poly(expr, t, domain=QQ[c, z]).rem(Poly(f, t, domain=QQ[c, z]))
        return Matrix([poly.nth(i) for i in range(n)])

    cols = [col(1)]
    used = set()
    for p, q, r in forms:
        if q <= 0 or (p, q) in used:
            raise ValueError("Use distinct forms with q positive")
        used.add((p, q))
        if col(r**2-(t-p)**2-q**2) != zeros(n, 1):
            raise ValueError("False square witness")
        ri = invert(Poly(r, t, domain=QQ), fp).as_expr()
        cols.append(col((t-c)*(t-p)*ri-r))
    v, vz = cleared_columns(f)
    mat = Matrix.hstack(*cols, col(v), col(vz))
    det = Poly(mat.det(method="domain-ge"), z, c, domain=QQ)
    delta = det.exquo(Poly(f.subs(t, z), z, c, domain=QQ)).as_expr()
    return delta, direction_content(delta, n), mat


def checks():
    s, e, a, b, w = symbols("s e a b w")
    g = 1/(s-z)
    v = (s-c)*diff(g, s)-g
    u = (s-c)*diff(g**2, s)-g**2
    assert cancel(diff(v, z)-u) == 0
    assert cancel((v*e**3).subs({z:s+e, c:s+a})-e*(a+e)) == 0
    assert cancel((u*e**3).subs({z:s+e, c:s+a})+2*a+e) == 0
    assert cancel(v.subs(c,z)+2*g) == 0 and cancel(u.subs(c,z)+3*g**2) == 0
    # In the quotient by constants the first two columns at infinity are
    # minus D_c(t^2) and minus D_c(t^3), with no terms before w^3.
    tail = cancel((v-v.subs(s,0)).subs(z,1/w))
    for j in range(5):
        coeff = cancel(diff(tail,w,j).subs(w,0)/factorial(j))
        assert expand(coeff-(0 if j < 3 else
                      s**(j-1)-(s-c)*(j-1)*s**(j-2))) == 0
    G = a*g+b*g**2
    dx = diff(G,s)
    assert cancel(dx+a*g**2+2*b*g**3) == 0
    assert cancel(s*dx-G-z*dx+2*a*g+3*b*g**2) == 0
    # A plane in the determinant with arbitrary row values and derivatives.
    U, U1, V, V1, W, W1 = symbols("U U1 V V1 W W1")
    assert expand((U**2*V)*(2*U*U1*W+U**2*W1)
                  -(U**2*W)*(2*U*U1*V+U**2*V1)
                  - U**4*(V*W1-W*V1)) == 0
    # Check the efficient formula on the whole quartic coefficient space.
    f = t**4 + a*t**2 + b*t + 1
    C, Cz = cleared_columns(f)
    fz = f.subs(t,z)
    for expr in (C-fz**2*v.subs(s,t),
                 Cz-(fz**2*u+2*fz*diff(fz,z)*v).subs(s,t)):
        num = cancel(expr).as_numer_denom()[0]
        assert Poly(num,t).rem(Poly(f,t)).is_zero
    # Exact column arithmetic on a split algebra using a Pythagorean parametrization.
    f = 1
    for x in [1,2,3,4]:
        f *= t-Rational(x*x-1,2*x)
    f = expand(f)
    # r(t) interpolates (x+1/x)/2 at (x-1/x)/2.
    from sympy import interpolate
    r = interpolate([(Rational(x*x-1,2*x),Rational(x*x+1,2*x)) for x in range(1,5)],t)
    delta, content, matrix = moving_line(f, [(0,1,r)])
    assert content is not None and delta != 0
    for pole in [-1, 2]:
        # Independently compute the original two columns from literal inverses.
        inv = invert(t-pole,f,t)
        original = matrix.subs(z,pole)
        for i in (1,2):
            d = -i*(t-c)*inv**(i+1)-inv**i
            rem = Poly(d,t).rem(Poly(f,t))
            original[:,i+1] = Matrix([rem.nth(k) for k in range(4)])
        assert expand(delta.subs(z,pole)-original.det()*f.subs(t,pole)**3) == 0
    try:
        moving_line(f,[(0,1,r+1)])
    except ValueError as exc:
        assert str(exc) == "False square witness"
    else:
        raise AssertionError("unverified square accepted")
    print("Pole, diagonal, infinity, base, quotient determinant and rejection checks passed.")


if __name__ == "__main__":
    checks()
