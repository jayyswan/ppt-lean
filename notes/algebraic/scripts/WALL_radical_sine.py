"""Wall-Radical-Sine, coefficient recovery and local proof checks. No CAS."""
from fractions import Fraction as Q
from math import comb, gcd, isqrt, prod


# Rational polynomials in ascending order.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def diff(a):
    return [i*x for i, x in enumerate(a) if i]


def divide(a, b):
    r = a[:]
    q = [0]*(len(a)-len(b)+1)
    while len(r) >= len(b):
        j = len(r)-len(b)
        q[j] = Q(r[-1], b[-1])
        for i, c in enumerate(b):
            r[j+i] -= c*q[j]
        trim(r)
    return q, r


def monic_gcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return [Q(x, a[-1]) for x in a]


def relation(f):
    n = len(f)-1
    columns = []
    y = f
    for j in range(3):
        for k in range(5+j):
            columns.append([0]*k + y + [0]*(4+j-k))
        y = diff(y)
    assert len(columns) == 18 and all(len(c) == n+5 for c in columns)
    pivots = {}
    for row in zip(*columns):
        v = list(row)
        for i in range(18):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = v
                break
            u = pivots[i]
            v = [a*u[i]-b*v[i] for a, b in zip(v, u)]
            g = gcd(*v)
            if g:
                v = [x//g for x in v]
    assert len(pivots) < 18
    coeff = [Q(1)]*18
    for i in sorted(pivots, reverse=True):
        row = pivots[i]
        coeff[i] = -sum(x*y for x, y in zip(coeff[i+1:], row[i+1:]))/row[i]
    assert all(sum(x*y for x, y in zip(coeff, row)) == 0 for row in zip(*columns))
    print("System rank", len(pivots), "of 18")
    a1, a2 = trim(coeff[5:11]), trim(coeff[11:])
    g = monic_gcd(a1, a2)
    return divide(a1, g)[0], divide(a2, g)[0]


def residue_quad(H, D, j):
    h = H+[0]*(len(D)-1-len(H))
    return monic_gcd(D, trim([a-(1-j)*b for a, b in zip(h, diff(D))]))


def upper(q):
    # This replay has rational real and imaginary parts.
    x = -q[1]/2
    t = q[0]-x*x
    y = Q(isqrt(t.numerator), isqrt(t.denominator))
    assert y*y == t and y > 0
    return x, y


def expand(u, v, m, M):
    re, im = [1], [0]
    for a, b in [u]*(m*M)+[v]*M:
        r = [0]+re
        s = [0]+im
        for i, (x, y) in enumerate(zip(re, im)):
            r[i] += -a*x+b*y
            s[i] += -a*y-b*x
        re, im = r, s
    return re, im


def recover(f):
    """No exponents, coefficients, poles or target interval supplied."""
    H, D = relation(f)
    n = len(f)-1
    answers = []
    for M in range(12, n//3+1):
        if n % M:
            continue
        m = n//M-1
        qu, qv = residue_quad(H, D, m*M), residue_quad(H, D, M)
        if len(qu) != 3 or len(qv) != 3:
            continue
        u, (a, b) = upper(qu), upper(qv)
        for v in [(a, b), (a, -b)]:
            re, im = expand(u, v, m, M)
            j = next(k for k, x in enumerate(im) if x)
            d = (f[j]-re[j])/im[j]
            if all(x+d*y == z for x, y, z in zip(re, im, f)):
                answers.append((u, v, m, M, d))
                print("Gcd factors", [int(x) for x in qu], [int(x) for x in qv])
    assert len(answers) == 1
    return answers[0]


def sign(f, x):
    a, b = x.numerator, x.denominator
    y, r = f[-1], b
    for c in reversed(f[:-1]):
        y = a*y+r*c
        r *= b
    return (y > 0)-(y < 0)


def cmul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def drawing():
    re, im = expand((3, 2), (3, 22), 11, 13)
    f = [x-2*y for x, y in zip(re, im)]
    (a, b), (a2, b2), m, M, d = recover(f)
    assert a == a2 == 3 and b == 2 and b2 == 22 and d == -2
    alpha = (b+b2)/(2*b)
    c = 1-1/alpha
    gamma = ((d*d-1)/(1+d*d), -2*d/(1+d*d))
    assert c == Q(5, 6) and gamma == (Q(3, 5), Q(4, 5))
    print("m, M, c, gamma", m, M, c, gamma)
    n = len(f)-1
    # Homogenized (6), scaled by 6^M, evaluated at N+1 integers.
    low = [comb(M, j)*(-5)**j*6**(M-j) for j in range(M+1)]
    high = low[::-1]
    support = [j for j, x in enumerate(low) if x]
    support += [j+m*M for j, x in enumerate(high) if x]
    assert n == 156 and all(f)
    assert support == list(range(14))+list(range(143, 157))
    print("Input degrees 0..156, transformed", support)
    # The branch coefficients 1, -c, rho*c, -rho are nonzero.
    print("Branch degrees", [0, 1, m, m+1])
    for x in range(n+1):
        powers = [(1, 0)]
        fx = 0
        for y in reversed(f):
            fx = fx*x+y
        for j in range(n):
            powers.append(cmul(powers[-1], (x-3, -2)))
        r = s = 0
        for j in support:
            u, v = powers[n-j]
            z = cmul(powers[j], (u, -v))
            h = (low[j]*-3, low[j]*-4) if j <= M else (5*high[j-m*M], 0)
            g, k = cmul(z, h)
            r, s = r+g, s+k
        # 5*(F^M - gamma*bar(F)^M) = (2-4i)*f.
        assert (r, s) == (2*fx, -4*fx)
    S = 1024
    grid = [3+Q(2*j, S-abs(j)) for j in range(1-S, S)]
    signs = [sign(f, x) for x in grid]
    assert all(signs)
    brackets = [(x, y) for x, y, t, u in zip(grid, grid[1:], signs, signs[1:]) if t != u]
    assert len(brackets) == n
    L, R = Q(3), Q(301, 100)
    assert sign(f, L)*sign(f, R) == -1
    assert sum(x < R and y > L for x, y in brackets) == 1
    # d(arg B)/d(arg z) <= m+(1+c)/(1-c). atan(4/3)<pi/2.
    assert (m+(1+c)/(1-c))*(R-L)*2/b < Q(6, M)
    print(len(brackets), "disjoint sign changes, signs at 3, 301/100",
          sign(f, L), sign(f, R), "phase index 0")


def absorbed():
    # x = pi_e*zeta_e^j, rho^M=p. Use integer rho-exponents as valuations
    # times M. Rational K coefficients have valuation zero in this test.
    p = 103
    primes = [211, 223, 227, 229, 233, 239, 241]
    assert all(e > 2*p and all(e % i for i in range(2, isqrt(e)+1))
               for e in primes)
    M = prod(primes)
    # Keys = (power of rho, power of x). The x terms cancel exactly.
    A = {(0, 0): 1, (1, 1): 1, (0, 2): 1, (1, 2): 1}
    B = {(0, 0): 1, (1, 1): 1, (0, 2): 1}
    diff_ab = {k: A[k]-B.get(k, 0) for k in A if A[k] != B.get(k, 0)}
    assert diff_ab == {(1, 2): 1}
    distances = []
    for e in primes:
        r = M//e
        assert e*r == M and all((i-j)*e % M for i in range(3) for j in range(i))
        def vals(P):
            return sorted(i+j*r for i, j in P)
        assert vals(A)[:2] == vals(B)[:2] == [0, 1+r]
        dist = Q(vals(diff_ab)[0], M)
        assert dist == Q(1, M)+Q(2, e)
        assert len({(2*j) % e for j in range(e)}) == e
        distances.append(dist)
        # Negative control. One separate coefficient rho^(-M/e) per e
        # moves the leading x term to valuation zero.
        assert vals({(-r, 1): 1}) == [0]
    assert len(set(distances)) == len(primes)
    print("Absorbed indices", primes, "M", M, "distinct distances", len(distances))


if __name__ == "__main__":
    drawing()
    absorbed()
