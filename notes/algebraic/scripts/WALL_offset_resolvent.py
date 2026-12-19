"""Exact one-quadratic generator and decoder for Wall-Offset-Generators.md §2.

Use real rational data or real algebraic SymPy expressions with no floats.
The signed norm root is a base scalar. No target roots are computed.
Output size is exponential in deg(f), as is the orbit being encoded.
"""
from math import factorial
import sympy as sp


def _log_coefficients(limit, odd):
    """Coefficients of log(sum x^j/(2j+odd)!), starting with zero."""
    f = [sp.Rational(1, factorial(2*j+odd)) for j in range(limit+1)]
    log = [sp.S.Zero]
    for m in range(1, limit+1):
        log.append(f[m] - sum((j*log[j]*f[m-j] for j in range(1, m)), sp.S.Zero)/m)
    return log


def _exponential(log):
    result = [sp.S.One]
    for m in range(1, len(log)):
        result.append(sum(j*log[j]*result[m-j] for j in range(1, m+1))/m)
    return result


def build_resolvent(f, q, X, T, sign=1):
    """Return rho, D(T), H(X,T) with v = H(X,beta)/(nu*beta*D'(beta)).

    sign selects the sign of the product of the real-compatible square
    roots, relative to the positive norm root. The data must satisfy §2
    for the degree and irreducibility conclusions. Uses X for the root
    algebra variable, T for the generator. Purely formal identities also
    work for split data with distinct orbit values.
    """
    if sign not in (-1, 1) or X == T:
        raise ValueError("Use distinct symbols and a sign of +1 or -1")
    f, q = map(sp.sympify, (f, q))
    if f.has(sp.Float) or q.has(sp.Float) or f.has(T) or q.has(T):
        raise ValueError("Use exact data in X, independent of T")
    f = sp.Poly(f, X, extension=True).monic()
    n = f.degree()
    if n < 5 or not f.is_sqf:
        raise ValueError("Expected a separable polynomial of degree at least 5")
    q = sp.Poly(q, X, extension=True).rem(f)
    norm = f.resultant(q)
    if norm.is_positive is False or norm == 0:
        raise ValueError("Expected a nonzero positive norm")
    rho = sign*sp.sqrt(norm)
    nu = 2-n % 2
    N = 2**(n-nu)
    limit = nu*N//2

    # Traces of X^m by the logarithmic derivative of the reversed f.
    coeff = f.all_coeffs()
    traces = [sp.Integer(n)]
    for m in range(1, 2*n-1):
        value = -sum(coeff[j]*traces[m-j] for j in range(1, min(m-1, n)+1))
        traces.append(value - (m*coeff[m] if m <= n else 0))
    gram = sp.Matrix(n, n, lambda i, j: traces[i+j])
    inverse = gram.inv()

    # traces_q[m][j] = Tr(q^m X^j).
    traces_q = []
    power = sp.Poly(1, X)
    for m in range(limit+1):
        column = sp.Matrix([power.nth(j) for j in range(n)])
        traces_q.append(list(gram*column))
        power = (power*q).rem(f)

    # Even and odd parity products, and the derivative for every row weight.
    # odd=1 factors out rho*z^n where z is the exponential series variable.
    products = []
    for odd in (0, 1):
        c = _log_coefficients(limit, odd)
        values = _exponential([c[m]*traces_q[m][0] for m in range(limit+1)])
        row = []
        for m in range(limit+1):
            deriv = []
            for j in range(n):
                deriv.append(odd*values[m]*traces[j] + sum(
                    2*l*c[l]*traces_q[l][j]*values[m-l] for l in range(1, m+1)))
            row.append([values[m]] + deriv)
        products.append(row)

    # Power sums and first variations, then Newton identities for D and dD.
    moments = [None]
    for index in range(1, N+1):
        m = nu*index
        row = [sp.S.Zero]*(n+1)
        for odd in (0, 1):
            a = m-odd*n
            if a >= 0 and a % 2 == 0:
                values = products[odd][a//2]
                for j in range(n+1):
                    row[j] += N*factorial(m)*rho**odd*values[j]
        moments.append(row)
    coeffs = [[sp.S.One] + [sp.S.Zero]*n]
    for i in range(1, N+1):
        row = [sp.S.Zero]*(n+1)
        for l in range(1, i+1):
            old, mom = coeffs[i-l], moments[l]
            row[0] += old[0]*mom[0]
            for j in range(1, n+1):
                row[j] += old[0]*mom[j]+old[j]*mom[0]
        coeffs.append([sp.expand(-v/i) for v in row])
    D = sum(row[0]*T**(N-i) for i, row in enumerate(coeffs))
    H = sp.S.Zero
    for i, row in enumerate(coeffs[1:], 1):
        column = -inverse*sp.Matrix(row[1:])
        H += sum(v*X**j for j, v in enumerate(column))*T**(N-i)
    assert not D.has(sp.Float) and not H.has(sp.Float)
    return rho, D, H


def verify_resolvent(f, q, X, T, D, H):
    """Verify the trace and square identities on all branches at once."""
    f = sp.Poly(f, X, extension=True).monic()
    n = f.degree()
    nu = 2-n % 2
    P = sp.Poly(D, T, extension=True)
    assert P.degree() == 2**(n-nu) and P.is_sqf and P.nth(0) != 0
    # For monic separable f, Tr(H) = [X^{n-1}](H f' mod f).
    def mod_f(expr):
        return sp.Poly(expr, X, domain="EX").rem(sp.Poly(f.as_expr(), X, domain="EX"))
    # All beta scale by (1+u)^nu for row j=0, so the trace is
    # nu*(T*D' - deg(D)*D), equal to the desired denominator modulo D.
    denom = nu*(T*D.diff(T) - P.degree()*D)
    assert sp.expand(mod_f(H*f.diff().as_expr()).nth(n-1)-denom) == 0
    # H^2 = q * nu^2 * T^(2-2/nu) * D'(T)^2 modulo (f,D).
    diff = mod_f(H**2 - q*nu**2*T**(2-2//nu)*D.diff(T)**2)
    for coeff in diff.all_coeffs():
        assert sp.Poly(coeff, T, extension=True).rem(P).is_zero
    return [deg for (deg,) in P.monoms()]


if __name__ == "__main__":
    X, T = sp.symbols("X T")
    for n, a in [(5, sp.Rational(1, 2)), (6, -19)]:
        target = sp.chebyshevt(n, sp.I*X)
        f = target/sp.I-a*(1+2*X**2) if n % 2 else target-a*X
        q = X**2+1
        for sign in (1, -1):
            rho, D, H = build_resolvent(f, q, X, T, sign)
            support = verify_resolvent(f, q, X, T, D, H)
            print(f"PASS n={n}, rho={rho}: trace and square modulo (f,D), support {support}")

