"""Exact two-curve placement for Wall-Nearby-Poles.md. Python 3 / SymPy.
For rational inputs call placement(f, forms), where f uses t, and
forms = [(p, q_squared, rho_polynomial_in_t), ...]. Use a real root
of the supplied irreducible f and the signed square roots specified by rho.
No algebraic embeddings or real approximations are needed for the matrices.
"""
from itertools import count
from sympy import (Matrix, Poly, QQ, Rational, diff, expand, eye,
                   invert, sqrt, symbols, zeros)

t, u, x = symbols("t u x")


def column(f, r):
    p = Poly(r, t, domain=QQ).rem(f)
    return Matrix([p.nth(i) for i in range(f.degree())])


def data(f, forms):
    n = f.degree()
    assert n >= 5 and len(forms) == n-3 and f.is_irreducible
    assert len({(p, q2) for p, q2, r in forms}) == n-3
    X, Y = [], []
    for p, q2, r in forms:
        assert q2 > 0 and column(f, r*r-(t-p)**2-q2).is_zero_matrix
        ri = invert(Poly(r, t, domain=QQ), f).as_expr()
        X.append(column(f, (t-p)*ri))
        Y.append(column(f, t*(t-p)*ri-r))

    def pair(z):
        g = invert(Poly(t-z, t, domain=QQ), f)
        gs = [g]
        for _ in range(3):
            gs.append((gs[-1]*g).rem(f))
        # Include column 3 = derivative of column 2 for the derivative test.
        px, py = [], []
        for j in (1, 2, 3):
            a = -j*gs[j].as_expr()
            px.append(column(f, a))
            py.append(column(f, t*a-gs[j-1].as_expr()))
        return (Matrix.hstack(*X, *px[:2]), Matrix.hstack(*Y, *py[:2]),
                Matrix.hstack(*([zeros(n, 1)]*(n-3)), px[1], 2*px[2]),
                Matrix.hstack(*([zeros(n, 1)]*(n-3)), py[1], 2*py[2]))
    return pair


def choose(pair, N):
    for w in count():
        X, Y, dX, dY = (m[1:, :] for m in pair(w))
        if not X.det():
            return w, None
        Xi = X.inv()
        for c in range(N+1):
            B = Y*Xi-c*eye(N)
            if not B.det():
                continue
            dB = (dY-c*dX-B*dX)*Xi
            assert dB.rank() <= 1
            if (dB*B.inv()).trace():
                return w, c


def placement(f, forms):
    """Return a vertical crossing or two lists of weights and affine placement."""
    f = Poly(f, t, domain=QQ).monic()
    N = f.degree()-1
    pair = data(f, forms)
    w, c = choose(pair, N)
    X, Y, dX, dY = pair(w)
    if c is None:
        d = X[1:, :].nullspace()[0]
        assert (X*d)[1:, :].is_zero_matrix
        return dict(vertical=True, w=w, weights=d, intercept=(X*d)[0])
    B = Y[1:, :]*X[1:, :].inv()-c*eye(N)
    R = ((dY[1:, :]-c*dX[1:, :]-B*dX[1:, :])
         *X[1:, :].inv()*B.inv())
    assert R.rank() == 1 and R.trace()
    for j in count():
        z = w+Rational(1, 2**j)
        U, V, _, _ = pair(z)
        if not U[1:, :].det():
            continue
        C = V[1:, :]*U[1:, :].inv()-c*eye(N)
        if not C.det():
            continue
        A = (C-B)*B.inv()
        a = A.trace()
        b = (a*a-(A*A).trace())/2
        if a and a*a > 4*b:
            break
    assert A.rank() <= 2
    assert A.charpoly(x).as_expr() == expand(x**(N-2)*(x*x-a*x+b))
    # Solve in the exact real quadratic field, reducing affine expressions
    # modulo the quadratic if it is irreducible.
    root = (a+(1 if a > 0 else -1)*sqrt(a*a-4*b))/2
    assert root != 0 and root != -1
    if root.is_Rational:
        y = (A-root*eye(N)).nullspace()[0]
    else:
        # y = (A-other_root)*A*e_i in the two-dimensional image.
        y = (A-(a-root)*eye(N))*A[:, A.rref()[1][0]]
    clean = lambda v: v.applyfunc(expand)
    y = clean(y)
    assert not y.is_zero_matrix and clean(A*y-root*y).is_zero_matrix
    common = clean(B.inv()*y)
    d = clean(U[1:, :].inv()*common)
    e = clean(X[1:, :].inv()*common)
    bx = clean(U*d-X*e)
    by = clean(V*d-(1+root)*Y*e+root*c*X*e)
    assert bx[1:, :].is_zero_matrix and by[1:, :].is_zero_matrix
    assert clean((U*d)[1:, :]-common).is_zero_matrix
    assert clean((X*e)[1:, :]-common).is_zero_matrix
    return dict(vertical=False, w=w, z=z, c=c, first=d, second=e, lam=root,
                translation=(bx[0], by[0]), rank=A.rank(), derivative=R.trace(),
                charpoly=A.charpoly(x).as_expr(), directions=(B+c*eye(N)).charpoly(x).as_expr(),
                other_directions=(C+c*eye(N)).charpoly(x).as_expr())


def quintic(a, b, d, k):
    """Make a degree-five input with two square forms. No target root used."""
    v = a*u**3+b*u**2+d*u+1
    g = Poly(expand(v*v-(u*u-1)**2-4*k*u*u), u, domain=QQ).exquo(Poly(u, u, domain=QQ))
    if not g.is_irreducible:
        return None
    iu = invert(Poly(u, u, domain=QQ), g).as_expr()
    s = (u-iu)/2
    def col(expr):
        return column(Poly(g.as_expr().subs(u, t), t, domain=QQ), expr.subs(u, t))
    base = Matrix.hstack(*(col(s**i) for i in range(5))).inv()

    def convert(expr):
        return sum(v*t**i for i, v in enumerate(base*col(expr)))
    f = t**5-convert(s**5)
    return f, [(0, 1, convert((u+iu)/2)), (0, k, convert(v*iu/2))]


def local_check():
    e, delta, m0, m1, m2, m3 = symbols("e delta m0 m1 m2 m3")
    v = delta/e**2+1/e
    M = m0+e*m1+e*e*m2+e**3*m3
    eq = expand(e**3*(v*diff(M, e)-diff(v, e)*M))
    assert [eq.coeff(e, j) for j in range(3)] == [
        2*delta*m0, m0+3*delta*m1, 2*m1+4*delta*m2]


def checks():
    local_check()
    # Two controls exercise the absence of a line direction and all-real slots.
    for args, nr in [((1, 1, 2, 4), 1), ((1, 0, -6, 2), 5)]:
        f, forms = quintic(*args)
        fp = Poly(f, t, domain=QQ)
        assert fp.count_roots() == nr and fp.galois_group()[0].order() == 120
        result = placement(f, forms)
        assert not result["vertical"] and result["rank"] == 2
        assert (result["w"], result["z"], result["c"]) == (0, 1, 0)
        assert not result["lam"].is_Rational
        assert all(v != 0 for key in ("first", "second") for v in result[key])
        counts = [Poly(result[key], x).count_roots()
                  for key in ("directions", "other_directions")]
        if nr == 1:
            assert counts == [0, 0]
        print("f =", fp.clear_denoms()[1].as_expr())
        print("Real slots:", nr, "real directions at the two poles:", counts)
        print("Trace derivative:", result["derivative"])
        print("Characteristic polynomial:", result["charpoly"])
        print("Affine placement checked in the quotient algebra.")
        # The second control has a non-square rational q^2. In either case
        # the field of the weights is obtained by the same quadratic step.
    # A backtracking check where the first pair has nonreal residual spectrum.
    f, forms = quintic(1, -4, -1, 9)
    res = placement(f, forms)
    assert res["w"] == 0 and res["z"] == Rational(1, 4)
    pair = data(Poly(f, t, domain=QQ), forms)
    def mat(z):
        a, b, _, _ = pair(z)
        return b[1:, :]*a[1:, :].inv()
    for z in (1, Rational(1, 2)):
        A = mat(z)*mat(0).inv()-eye(4)
        assert 2*(A*A).trace()-A.trace()**2 < 0
    print("Nonreal at steps 1, 1/2. Real at 1/4.")
    print("All checks passed.")


if __name__ == "__main__":
    checks()

