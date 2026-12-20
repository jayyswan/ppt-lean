"""Exact checks and coefficient builder for Wall-Dependent-Crossings.md.

Standard library only. Polynomials are tuples in ascending order, () = 0.
Run without arguments for the proof checks. With --degree N --t P/Q,
print the first polynomial and the data for the dependent drawing.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import reduce
from math import factorial, gcd
import sys


def trim(v):
    w = list(map(Q, v))
    while w and w[-1] == 0:
        w.pop()
    return tuple(w)


ONE, X = trim([1]), trim([0, 1])


def add(*ps):
    a = [Q(0)] * max(map(len, ps), default=0)
    for p in ps:
        for i, c in enumerate(p):
            a[i] += c
    return trim(a)


def scale(p, c):
    return trim(c * t for t in p)


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    a = [Q(0)] * (len(p) + len(q))
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                a[i + j] += x * y
    return trim(a)


def prod(*ps):
    return reduce(mul, ps, ONE)


def divrem(p, q):
    if not q:
        raise ZeroDivisionError
    a = [Q(0)] * max(0, len(p) - len(q) + 1)
    while p and len(p) >= len(q):
        k = len(p) - len(q)
        a[k] = p[-1] / q[-1]
        p = sub(p, (Q(0),) * k + scale(q, a[k]))
    return trim(a), p


def exact(p, q):
    a, r = divrem(p, q)
    assert not r
    return a


def mod(p, q):
    return divrem(p, q)[1]


def inverse(p, m):
    a, b, v, w = m, mod(p, m), (), ONE
    while b:
        q, r = divrem(a, b)
        a, b, v, w = b, r, w, sub(v, mul(q, w))
    assert len(a) == 1
    z = mod(scale(v, 1 / a[0]), m)
    assert mod(mul(p, z), m) == ONE
    return z


def derivative(p):
    return trim(i * p[i] for i in range(1, len(p)))


def evaluate(p, t):
    r = Q(0)
    for c in reversed(p):
        r = r * t + c
    return r


def compose(p, q):
    r = ()
    for c in reversed(p):
        r = add(mul(r, q), (c,))
    return r


def line(x):
    return trim([-x, 1])


def square(p):
    return mul(p, p)


def cheb(n):
    a, b = ONE, X
    for _ in range(n):
        a, b = b, sub(scale(mul(X, b), 2), a)
    return a


def crt(rows):
    f, m = (), ONE
    for g, target in rows:
        adjust = mod(mul(sub(target, f), inverse(m, g)), g)
        f, m = add(f, mul(m, adjust)), mul(m, g)
    for g, target in rows:
        assert not mod(sub(f, target), g)
    return f


def build(n):
    """Return d, D, N_A, N_B of the table in section 1."""
    assert n >= 9
    T = cheb(n)
    d = (exact(sub(mul(X, derivative(T)), T), prod(X, X, X))
         if n % 2 else line(1))
    g, h = line(3), line(2)
    a = scale(derivative(T), -1) if n % 2 else ONE
    b = ONE if n % 2 else (-T[0],)
    rows = [
        (X, ONE, (), ()),
        (h, ONE, (), ONE),
        (g, ONE, ONE, ()),
        (square(line(4)), ONE, scale(g, -n*n), mul(h, (n*n - 5, 1))),
        (square(d), d, mul(g, a), mul(h, b)),
    ]
    return (d, *(crt([(r[0], r[j]) for r in rows]) for j in (1, 2, 3)))


def data(coeffs, u):
    _, D, NA, NB = coeffs
    return evaluate(D, u), evaluate(NA, u)/(u-3), evaluate(NB, u)/(u-2)


def at_input(n, D, A, B):
    """F(u,X), with no square root used."""
    p = list(cheb(n))
    for j in range(len(p)):
        p[j] *= D**(j//2)
    p[0] += B
    p[1] += A if n % 2 else D*A
    return trim(p)


def recognize(poly):
    """Center, normalize, and recover (center,D,A,B) or return None."""
    n = len(poly)-1
    assert n >= 5
    center = -poly[-2]/(n*poly[-1])
    monic = compose(scale(poly, 1/poly[-1]), (center, 1))
    if monic[-3] >= 0:
        return None
    D = -Q(n, 4)/monic[-3]
    base = at_input(n, D, 0, 0)
    diff = sub(scale(monic, base[-1]), base)
    if len(diff) > 2:
        return None
    B, A = (diff + (Q(0), Q(0)))[:2]
    if n % 2 == 0:
        A /= D
    return center, D, A, B


def safe_dials(n, D, A, B):
    small, large = (A, B) if n % 2 else (B, A)
    return D > 0 and abs(small) < 1 and D*large**2 < (1-abs(small))**2


def check_local(n, coeffs):
    d, D, NA, NB = coeffs
    T = cheb(n)
    tp, tpp = derivative(T), derivative(derivative(T))
    assert add(mul(sub(ONE, square(X)), square(tp)),
               scale(square(T), n*n)) == (n*n,)
    assert evaluate(tpp, 1) == Q(n*n*(n*n-1), 3)
    assert data(coeffs, 0) == (1, 0, 0)
    assert evaluate(NB, 2) == evaluate(NA, 3) == 1
    assert evaluate(D, 2) == evaluate(D, 3) == 1
    assert data(coeffs, 4) == (1, -n*n, n*n-1)
    assert evaluate(derivative(D), 4) == 0
    assert evaluate(derivative(NA), 4) == -n*n
    assert evaluate(derivative(NB), 4) == n*n+1
    # All special points at once, including nonrational roots of d.
    assert not mod(sub(D, d), square(d))
    inverse(mul(X, derivative(D)), d)
    if n % 2:
        assert len(d) == n-2
        assert not mod(add(NA, mul(line(3), tp)), d)
        assert not mod(sub(NB, line(2)), d)
        assert not mod(sub(T, mul(X, tp)), d)
        inverse(tpp, d)                         # exact double at c
        inverse(sub(tp, (tp[0],)), d)           # simple at zero
        shape = [4] + [2]*((n-5)//2) + [1]
    else:
        assert not mod(sub(NA, line(3)), d)
        assert not mod(add(NB, scale(line(2), T[0])), square(d))
        assert tpp[0] and not T[1]
        # Remove the double at 0, the two endpoints if present,
        # and count the remaining double roots via a gcd.
        f = exact(sub(T, (T[0],)), square(X))
        if T[0] == 1:
            f = exact(f, line(-1))
            f = exact(f, line(1))
        a, b = f, derivative(f)
        while b:
            a, b = b, mod(a, b)
        assert f == scale(square(a), f[-1]/a[-1]**2)
        inverse(derivative(a), a)
        assert len(a) % 2 == 1
        shape = [4]*((len(a)-1)//2) + [2]*(T[0] == 1) + [1, 1]
    assert sum(shape) == n and 4 in shape
    assert shape.count(4)*4 < n-1
    return shape


def check_crossing(n, coeffs):
    t = Q(1, 4)
    for _ in range(32):
        D, A, B = data(coeffs, t**(2*n+1))
        if D > Q(1, 2) and safe_dials(n, D, A, B):
            break
        t /= 2
    else:
        raise AssertionError("failed to enter the real chamber")
    f = at_input(n, D, A, B)
    assert recognize(f) == (0, D, A, B)
    shifted = scale(compose(f, (-7, 1)), -11)
    assert recognize(shifted) == (7, D, A, B)
    assert recognize(add(f, (0,)*(n-3) + (1,))) is None
    # Compare F(z^2,X) against T_n(z X)+a z X+b in Q[z]/(z^2-D).
    def times_z(v):
        r, s = v
        return D*s, r
    c = (Q(1), Q(0))
    zpow = [c]
    for _ in range(n):
        zpow.append(times_z(zpow[-1]))
    for j, x in enumerate(cheb(n)):
        v, w = zpow[j]
        c = (v*x, w*x)
        if j == 0:
            c = (c[0], c[1]+B) if n % 2 else (c[0]+B, c[1])
        if j == 1:
            c = (c[0], c[1]+A) if n % 2 else (c[0]+D*A, c[1])
        assert c == ((0, f[j]) if n % 2 else (f[j], 0))
    # A dependent second equation at the same input, verifying
    # composition only. No wreath assertion for these test dials.
    g = add((1,), scale(cheb(n), 8), X)
    fg = compose(f, g)
    assert len(fg)-1 == n*n
    assert evaluate(fg, Q(2, 3)) == evaluate(f, evaluate(g, Q(2, 3)))
    return [i for i, c in enumerate(f) if c]


def check_widths():
    # Try to falsify the two-long-cycle deduction. Check the sharp
    # width cutoff for that deduction, too.
    for n in range(9, 81):
        candidates = []
        for p in range(n, 2*n-2):
            for q in range(1, p):
                if gcd(p, q) != 1:
                    continue
                if all(any(w % k == 0 for w in (p, q, p-q))
                       for k in (n, n-1)):
                    candidates.append((p, q))
        assert candidates == [(n, 1), (n, n-1)]
    # Outside the bound this particular arithmetic test can fail.
    assert gcd(16, 7) == 1 and (16-7) % 9 == 16 % 8 == 0


def check_round_lemmas():
    # Integer checks at the starting point of the logarithm bounds.
    assert 18**17 < 2**72 and 72**2 < 17**2 * 18
    assert 2**18 < factorial(9)
    assert 9**5 < 2**16 and 16**2 < 5**2 * 11
    assert 2**11 < factorial(9)//2
    # The group proof only needs this in the affine case.
    for n in range(9, 22):
        for r in range(1, 6):
            for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
                a = 1
                while p**a < max(2*n, n*r):
                    order = 1
                    for i in range(a):
                        order *= p**a - p**i
                    if p**a < 2*n:
                        assert order < factorial(n)
                    if p**a < n*r:
                        assert order < (factorial(n)//2)**r
                    a += 1
    # Rank and weight of the sign differences from the parent action.
    for n in (9, 10):
        span = {0}
        for i in range(1, n):
            edge = 1 | 1 << i
            span |= {x ^ edge for x in span}
        assert span == {x for x in range(1 << n) if x.bit_count() % 2 == 0}
        assert min(w*(n-w) for w in range(1, n)) == n-1
        assert Q(2*n+1, n) > 2


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--degree", type=int)
    cli.add_argument("--t", type=Q, default=Q(1, 4))
    args = cli.parse_args()
    if args.degree is not None:
        n = args.degree
        if n < 9:
            cli.error("degree must be at least nine")
        u = args.t**(2*n+1)
        if u in (2, 3):
            cli.error("pole of a coefficient, choose t closer to 0")
        D, A, B = data(build(n), u)
        if not safe_dials(n, D, A, B):
            cli.error("not certified in the all-real chamber, choose t closer to 0")
        f = at_input(n, D, A, B)
        # Decimal output can exceed Python's default 4300-digit limit.
        # Bound the increase by actual output size after parsing inputs.
        if hasattr(sys, "get_int_max_str_digits") and sys.get_int_max_str_digits():
            bits = max(m.bit_length() for c in (D, A, B, *f)
                       for m in (c.numerator, c.denominator))
            digits = 1 + bits * 30103 // 100000
            if digits > sys.get_int_max_str_digits():
                sys.set_int_max_str_digits(digits)
        print(f"n={n} t={args.t} D={D} A={A} B={B}")
        print("z = sqrt(D), X = cos(theta)/z")
        print("(a,b) = " + ("(A,z*B)" if n % 2 else "(z*A,B)"))
        print("cos(n*theta) + a*cos(theta) + b = 0")
        print("F in increasing powers of X:")
        print(" ".join(map(str, f)))
        return
    for n in (9, 10, 12):
        coeffs = build(n)
        shape = check_local(n, coeffs)
        support = check_crossing(n, coeffs)
        print(f"n={n} special cycles={shape} support={support} "
              f"dependent composition degree={n*n}")
    check_widths()
    check_round_lemmas()
    print("Exact local, normalization, composition, width and group checks passed.")


if __name__ == "__main__":
    main()
