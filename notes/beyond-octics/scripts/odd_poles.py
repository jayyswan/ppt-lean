"""Quadratic count and exact padded normal test. Python 3 with SymPy."""
from math import comb
import sympy as s


def boundary():
    delta = s.Symbol("delta")
    pair = {d: s.expand((1+delta)**d+(-1+delta)**d) for d in (3, 5, 7)}
    assert pair[3] == 6*delta+2*delta**3
    assert s.expand(pair[7]-14*delta).coeff(delta, 1) == 0
    assert s.rem(pair[5]-s.Rational(10, 14)*pair[7], delta**3, delta) == 0
    for n in (11, 12):
        full = 105*comb(n-3, 2)
        excluded = 15*comb(n, 2)
        valid = full-excluded
        print(n, full, excluded, valid, s.factorint(valid))
        assert valid == {11: 2115, 12: 2790}[n]


def pole():
    X, U, V = s.symbols("X U V")
    y = [i for i in range(-6, 7) if i]
    f = s.prod(X-i for i in y[:-1])
    assert all(sum(i**k for i in y) == 0 for k in (1, 3, 5, 7))
    mat = s.Matrix([[sum(i**(2*j+k) for i in y) for j in range(4)]
                    for k in (0, 2)] + [[y[-1]**(2*j) for j in range(4)]])
    normal, = mat.nullspace()
    assert normal[3] == 1
    h = sum(c*X**(2*j) for j, c in enumerate(normal))
    assert h.subs(X, y[-1]) == 0
    assert all(sum(h.subs(X, i)*i**k for i in y) == 0 for k in (0, 1, 2))
    rem = s.Poly(s.rem(h*(U*X+V)**8, f, X), X)
    constraints = [rem.nth(i) for i in range(7, 11)]
    gcd = s.gcd_list(constraints)
    assert gcd == U
    print("padded normal", h, "homogeneous pole gcd", gcd)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    boundary()
    pole()
