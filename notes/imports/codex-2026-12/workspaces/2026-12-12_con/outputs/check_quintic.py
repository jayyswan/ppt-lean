"""Exact checks for the quintic in parameter-obstructions.md. Python 3.9+."""
from math import isqrt, prod

# Coefficients run from the constant term upwards.
f = [23, 97, 2, -35, 0, 1]
df = [j * a for j, a in enumerate(f) if j]
primes = [131, 199, 5953, 55441]


def value(g, x):
    return sum(a * x**j for j, a in enumerate(g))


def multiply(g, h):
    result = [0] * (len(g) + len(h) - 1)
    for i, a in enumerate(g):
        for j, b in enumerate(h):
            result[i + j] += a * b
    return result


def remainder(g, h, p):
    g = [a % p for a in g]
    while len(g) >= len(h):
        q = g[-1] * pow(h[-1], -1, p) % p
        for j in range(1, len(h) + 1):
            g[-j] = (g[-j] - q * h[-j]) % p
        while g and not g[-1]:
            g.pop()
    return g


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * a * determinant([r[:j] + r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]) if a)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    values = [value(f, x) for x in [-6, -5, -1, 0, 2, 6]]
    assert all(a*b < 0 for a, b in zip(values, values[1:]))
    print("Alternating values:", values)

    # x^(13^2)-x detects all irreducible factors of degree 1 or 2.
    g = remainder([0, -1] + [0]*167 + [1], f, 13)
    assert g == [0, 5, 6, 5]
    h = f
    while g:
        h, g = g, remainder(h, g, 13)
    assert len(h) == 1
    print("Irreducible modulo 13")

    sylvester = [[0]*j + poly[::-1] + [0]*(9-j-len(poly))
                 for poly in [f, df] for j in range(10-len(poly))]
    disc = determinant(sylvester)
    assert disc == prod(primes) == 8603819876837
    for p in primes:
        assert all(p % j for j in range(2, isqrt(p)+1))
    print("Squarefree discriminant:", disc, primes)

    p = 55441
    linear = [-56, 1]
    quadratic = [17024, 40564, 1]
    lifted = multiply(multiply(linear, linear), multiply([-40452, 1], quadratic))
    assert [a % p for a in lifted] == [a % p for a in f]
    assert pow(40564**2-4*17024, (p-1)//2, p) == p-1
    assert value(f, 56) % (p*p) == 9823*p
    print("Verified one double root, one simple root and an irreducible quadratic")
    for n in range(2, 32):
        even = n - n % 2
        assert (p**3 - 1) % even == 0
    assert pow(p, 2, 32) == 1 and p % 32 != 1
    print("Odd-order test excludes degrees 2 through 31. Order modulo 32 is 2.")


if __name__ == "__main__":
    main()
