"""Proof-step checks for Wall-Paired-Readouts, standard library only."""
from fractions import Fraction as Q
from math import comb, gcd
from itertools import combinations


# Dense ascending coefficient lists. The zero polynomial is [].
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(*polys):
    h = [0]*max(map(len, polys))
    for a in polys:
        for j, x in enumerate(a):
            h[j] += x
    return trim(h)


def scale(a, c):
    return trim([x*c for x in a])


def mul(a, b):
    h = [0]*(len(a)+len(b)-1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            h[j+k] += x*y
    return trim(h)


def diff(a):
    return [j*x for j, x in enumerate(a) if j]


def val(a, t):
    c = 0
    for x in reversed(a):
        c = c*t+x
    return c


def divide(a, b):
    a = a[:]
    q = [0]*(len(a)-len(b)+1)
    while len(a) >= len(b):
        j = len(a)-len(b)
        q[j] = Q(a[-1], b[-1])
        for k, x in enumerate(b):
            a[j+k] -= q[j]*x
        trim(a)
    return q, a


def pgcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return scale(a, Q(1, a[-1]))


def operator(f):
    n = len(f)-1
    cols = []
    deriv = f
    for j in range(3):
        for k in range(j+3):
            cols.append([0]*k+deriv+[0]*(j+2-k))
        deriv = diff(deriv)
    assert len(cols) == 12 and all(len(a) == n+3 for a in cols)
    pivots = {}
    for row in zip(*cols):
        a = list(row)
        for i in range(12):
            if not a[i]:
                continue
            if i not in pivots:
                pivots[i] = a
                break
            b = pivots[i]
            a = [b[i]*x-a[i]*y for x, y in zip(a, b)]
            g = gcd(*a)
            if g > 1:
                a = [x//g for x in a]
    print("Operator rank", len(pivots))
    if len(pivots) == 12:
        return None
    sol = [Q(1)]*12
    for i in sorted(pivots, reverse=True):
        row = pivots[i]
        sol[i] = -sum(u*v for u, v in zip(sol[i+1:], row[i+1:]))/row[i]
    assert all(sum(x*y for x, y in zip(row, sol)) == 0 for row in zip(*cols))
    a1, a2 = trim(sol[3:7]), trim(sol[7:])
    g = pgcd(a1, a2)
    return divide(a1, g)[0], divide(a2, g)[0]


def recover(f):
    # The specified tests have the three relevant positions finite.
    n = len(f)-1
    op = operator(f)
    if op is None:
        return None
    H, V = op

    def group(r):
        return pgcd(V, add(H, scale(diff(V), -r)))

    l = group(2-2*n)
    d = mul(group(Q(1, 2)), group(-Q(1, 2)))
    assert len(l) == 2 and len(d) == 3
    pole = -l[0]
    # Compute the two endpoints in the coordinate t=1/(y-pole).
    # They are the roots of D(pole)*t^2+D'(pole)*t+1.
    m = -val(diff(d), pole)/(2*val(d, pole))
    h = (m*m-1/val(d, pole))/4
    assert h > 0
    u = add([1], scale(l, -m))
    lo, hi = [2], u
    hl2 = scale(mul(l, l), -h)
    for i in range(2, n+1):
        lo, hi = hi, add(mul(hi, u), mul(hl2, lo))
    lo = mul(lo, l)
    # f = r*hi + s*lo. Solve, then compare all coefficients.
    for i, j in combinations(range(n+1), 2):
        den = hi[i]*lo[j]-hi[j]*lo[i]
        if den:
            r = (f[i]*lo[j]-f[j]*lo[i])/den
            s = (hi[i]*f[j]-hi[j]*f[i])/den
            break
    assert r and s and f == add(scale(hi, r), scale(lo, s))
    print("Pole, center, h, relative Dickson weight", pole, m, h, s/r)
    return pole, m, h, s/r


def build(n, h):
    # Independent binomial expansion of 107*D_n + D_(n-1).
    u, l = [-2, 5], [3, 1]
    pu, pl = [[1]], [[1]]
    for _ in range(n):
        pu.append(mul(pu[-1], u))
        pl.append(mul(pl[-1], l))
    f = []
    for r, c in [(n, 107), (n-1, 1)]:
        for j in range(r//2+1):
            coef = c*(-h)**j*(comb(r-j, j)+(comb(r-j-1, j-1) if j else 0))
            k = r-2*j
            f = add(f, scale(mul(pu[k], pl[n-k]), coef))
    return f


def example():
    n = 54
    for h in [1, 3]:
        f = build(n, h)
        assert len(f) == n+1
        print("Input support", [i for i, x in enumerate(f) if x])
        assert recover(f) == (-3, Q(5, 17), Q(h, 289), Q(-1, 107*17))
        # The chosen recovered x is minus the original. The first positive
        # recovered x gives the largest y below 2/5.
        # Map the test interval into the first two consecutive positive arcs.
        # At 1/4 the recovered x is 3/(13 sqrt(h)), so refine as needed.
        step = Q(1, 1000)
        y = Q(2, 5)
        while val(f, y)*val(f, y-step) > 0:
            y -= step
            assert y > Q(1, 4)
        print("Rational sign bracket", y-step, y)
        assert val(f, y)*val(f, y-step) < 0
        # At the lower endpoint x^2 < (2/27)^2.
        # 2 sin(pi/54) > 2/27 by strict concavity.
        z = y-step
        assert (2-5*z)**2 < h*(z+3)**2*Q(4, 27**2)
        assert recover(add(f, [1])) is None


def disk():
    def loss(j):
        cost = 0
        while j:
            j //= 2
            cost += min(4, j)
        return cost
    for r in [Q(1, 2), Q(1)]:
        # Beyond 40 use loss <= 12+j/8.
        assert (r-Q(1, 8))*41-12 > 4*r
        cap = max(i for i in range(41) if i*r-loss(i) <= 4*r)
        assert cap == (34 if r < 1 else 12)
        print("Disk", r, "cap", cap)
    assert max(4*12, 3*34+2*12) == 2*63


if __name__ == "__main__":
    disk()
    example()
