"""Audit-Sine-Settings. Exact proof checks, standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, prod


def add(*ps):
    out = [0]*max(map(len, ps))
    for p in ps:
        for j, x in enumerate(p):
            out[j] += x
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out


def scale(p, c):
    return [c*x for x in p]


def mult(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def compose(p, q):
    out = [0]
    for x in reversed(p):
        out = add(mult(out, q), [x])
    return out


def cheb(n, A, B):
    v, u = [2], [0, 1]
    for _ in range(1, n):
        v, u = u, add([0]+u, scale(v, -1))
    return add(scale(u, A), scale(v, B))


def disguise(h, lam):
    # Product of h at (-lam +/- sqrt(lam^2+4Y))/2 via even and odd parts.
    n = len(h)-1
    t = compose([x*2**(n-i) for i, x in enumerate(h)], [-lam, 1])
    disc = [lam*lam, 4]
    e, o = compose(t[::2], disc), compose(t[1::2], disc)
    f = add(mult(e, e), scale(mult(disc, mult(o, o)), -1))
    assert all(c % 4**n == 0 for c in f)
    return [c//4**n for c in f]


def norm(h, lam):
    # Independent computation: reduce using X^2 = Y-lam*X.
    u, v = [0], [0]
    for c in reversed(h):
        u, v = add([c], [0]+v), add(u, scale(v, -lam))
    return add(mult(u, u), scale(mult(u, v), -lam), [0]+scale(mult(v, v), -1))


def sqrtq(x):
    if x >= 0:
        y = Q(isqrt(x.numerator), isqrt(x.denominator))
        if y*y == x:
            return y


def recover(f):
    n = len(f)-1
    s = Q(-f[-2], f[-1])
    s2 = s*s-2*Q(f[-3], f[-1])
    u = s-2*n
    a, b, c = 2*n-2, 6*n+u*u+(6-4*n)*u-s2, 2*n*u*u
    disc = sqrtq(b*b-4*a*c)
    assert disc is not None
    ans = []
    for v in {(-b+disc)/(2*a), (-b-disc)/(2*a)}:
        alpha = sqrtq(v)
        if not alpha or not 0 < alpha < 1:
            continue
        lam = alpha-u/alpha
        H = cheb(n, 1, alpha)
        cand = norm(H, lam)
        if scale(cand, f[-1]) == scale(f, cand[-1]):
            ans.append((alpha, lam))
    print("Recovered (a,lambda)", ans)
    return ans


def sign(f, x):
    a, b = x.numerator, x.denominator
    y, r = f[-1], b
    for c in reversed(f[:-1]):
        y = a*y+r*c
        r *= b
    return (y > 0)-(y < 0)


def crossing():
    n, A, B = 36, 71, 1
    m = 2*n-1
    assert A == m and all(A % j for j in range(2, isqrt(A)+1))
    h = cheb(n, A, B)
    f = disguise(h, 5)
    assert len(f) == n+1 and f[-1] == A*A
    assert recover(f) == [(Q(1, A), Q(5))]
    assert f == norm(h, 5)
    # Full pullback of (8) by X=z+1/z, including the lift degree.
    P = [0]*(2*n+1)
    for i, coeff in enumerate(h):
        for k in range(i+1):
            P[n+i-2*k] += coeff*comb(i, k)
    print("Degrees in input", [i for i, x in enumerate(f) if x])
    print("Degrees in lift", [i for i, x in enumerate(P) if x])
    assert P == [A, B]+[0]*(m-2)+[B, A]
    assert [x % 2 for x in P] == mult([1, 1], [1]+[0]*(m-1)+[1])
    assert m % 2
    # Equation (9), multiplied by A^2.
    dp = [i*x for i, x in enumerate(P) if i]
    lhs = add(mult([0, B, A], dp), scale(mult([m*B, (m+1)*A], P), -1))
    assert lhs == [-m*A*B, -(m+1)*A*A-(m-1)*B*B, -m*A*B]
    # The projective root at infinity mod A is simple.
    assert h[-1] % A == 0 and h[-2] % A != 0
    # Isolate independently of the trigonometric intervals.
    pts = [Q(k, 1024) for k in range(-2048, 2049)]
    signs = [sign(h, x) for x in pts]
    assert all(signs)
    brackets = [(x, y) for x, y, s, t in zip(pts, pts[1:], signs, signs[1:]) if s*t < 0]
    assert len(brackets) == n
    images = [(x*x+5*x, y*y+5*y) for x, y in brackets]
    assert all(sign(f, x)*sign(f, y) == -1 and x*y > 0 for x, y in images)
    assert all(y <= x for (_, y), (x, _) in zip(images, images[1:]))
    i = next(i for i, (x, y) in enumerate(images) if x > 0)
    assert n-1-i == 17
    print("Simple brackets", len(images), "first positive y", images[i], "angle index", 17)


def determinants():
    # Signed grouping of all 120 terms for both possible cuts.
    for groups in [((0, 1), (2,), (3, 4)), ((0,), (1, 2, 3), (4,))]:
        size = prod(factorial(len(group)) for group in groups)
        counts = Counter()
        for r in permutations(range(5)):
            sets = tuple(tuple(sorted(r[j] for j in group)) for group in groups)
            counts[sets] += 1
            within = sum(r[i] > r[j] for group in groups for i, j in combinations(group, 2))
            across = sum(i > j for g, h in combinations(sets, 2) for i in g for j in h)
            assert within+across == sum(i > j for i, j in combinations(r, 2))
        assert set(counts.values()) == {size}
        print("Row groups", len(counts), "terms per group", size)
    # (2) on the p=4 q=1 slice z^8-1, with a third root cluster allowed
    # at the generic b=0 divisor. The selected roots can all collapse.
    p, q = 4, 1
    k = p-q
    weight = (k+p+(p+q)+2*p)-1+comb(5, 2)-5*(2*p-1)+5*max(0, k-2)
    assert weight == 4-5*q == -1
    print("Regularized differential weight at collapse", weight)


def local():
    for ell, stop, cap in [(2, 38, 34), (3, 19, 14)]:
        def loss(j):
            val = 0
            while j:
                j //= ell
                val += min(4, j)
            return val
        assert max(j for j in range(stop) if j-2*loss(j) <= 4) == cap
        # Exact factorial loss for all compositions of j-d into d+1 parts.
        def vp(k):
            return 1+vp(k//ell) if k % ell == 0 else 0
        orders = [vp(factorial(i)) for i in range(stop)]
        for j in range(stop):
            for d in range(min(4, j)+1):
                for breaks in combinations(range(j), d):
                    h = [y-x-1 for x, y in zip((-1,)+breaks, breaks+(j,))]
                    assert orders[j]-sum(orders[x] for x in h) <= loss(j)
        print("Disk cap", ell, cap)


def det(a):
    A=[row[:] for row in a]
    denom=1
    sign=1
    for i in range(len(a)-1):
        r=next((j for j in range(i,len(a)) if A[j][i]),None)
        if r is None:
            return 0
        if i!=r:
            A[i],A[r]=A[r],A[i]
            sign=-sign
        pivot=A[i][i]
        for k in range(i+1,len(a)):
            A[k][i+1:]=[(v*pivot-w*A[k][i])//denom for v,w in zip(A[k][i+1:],A[i][i+1:])]
        denom=pivot
    return sign*A[-1][-1]


def discriminant(f):
    n=len(f)-1
    g=[k*x for k,x in enumerate(f) if k]
    return (-1)**(n*(n-1)//2)*det([[0]*i+f+[0]*(n-2-i) for i in range(n-1)]+[[0]*i+g+[0]*(n-1-i) for i in range(n)])//f[-1]


def sextic():
    def wave(k, A, B):
        f=[0]*7
        for i in range(3+k+1):
            for j in range(3-k+1):
                f[i+j]+=[A,B,-A,-B][(i+j)%4]*(-1)**j*comb(3+k,i)*comb(3-k,j)
        return f
    f=add(wave(3,23,2),wave(1,-7,-38),wave(0,-32,0))
    D=13*29*41*59*384187
    h = [c//-16 for c in reversed(f)]
    assert h == [3, 4, -16, 12, 28, 4, 1]
    assert discriminant(h) == 64*D
    assert all(all(n % i for i in range(2, isqrt(n)+1)) for n in (13, 29, 41, 59, 384187))
    g = [1, 0, 0, 1]
    assert h == add(mult(g, g), scale(g, 2), scale([0, 1, -4, 2, 7, 1], 4))
    # No monic factor of degree 1,2 or 3 mod 11.
    for degree in [1, 2, 3]:
        for lows in product(range(11), repeat=degree):
            a = h[:]
            for i in range(6-degree, -1, -1):
                t = a[i+degree]
                for j, b in enumerate(lows):
                    a[i+j] = (a[i+j]-t*b) % 11
            assert any(a[:degree])
    # Sturm variations at the two infinities.
    s = [h, [j*c for j, c in enumerate(h) if j]]
    while len(s[-1]) > 1:
        a, b = s[-2][:], s[-1]
        while len(a) >= len(b):
            a = add(a, [0]*(len(a)-len(b))+scale(b, -Q(a[-1], b[-1])))
        s.append(scale(a, -1))
    def variations(sign):
        leads = [p[-1]*sign**(len(p)-1) for p in s]
        return sum(x*y < 0 for x, y in zip(leads, leads[1:]))
    assert variations(-1)-variations(1) == 2
    print("Sextic irreducible mod 11, real count 2, integral basis discriminant", D)


def rh_check():
    from WALL_sine_settings_rh import lhs_rh, rhs_formula, block_coefficients_ok
    rows = [(p, q, n) for p in range(3, 13) for q in range(1, p)
            if gcd(p, q) == 1 for n in range(1, 2*p+1)]
    assert all(lhs_rh(*row) == rhs_formula(*row) for row in rows)
    failures = Counter(n for p, n, b, c in block_coefficients_ok(100))
    print("RH rows", len(rows), "numerical block failures by block count", failures)
    assert all(n < 8 for n in failures)


def old_coefficients():
    trials = [3*sum(all(m % k for k in range(2, isqrt(m)+1))
                    for m in range(2*n+1, 2*n+41)) for n in (5, 7, 9)]
    assert trials == [33, 30, 27]
    # Compare the parity formula with U^n in Q[sqrt(-2)].
    for n in (5, 7, 9, 11, 13):
        R, I = [1], [0]
        for _ in range(n):
            R, I = add([0]+R, scale(I, 2)), add([0]+I, scale(R, -1))
        assert not R[0]
        for s in (Q(0), Q(1, 31)):  # two values for an affine identity
            B, C = n*(1+(n-1)*s), n*(n+1)*s
            f = add(R, scale(R[1:], (C-B)/2), scale(I, (C+B)/2))
            for j in range((n+1)//2):
                c = (-2)**((n-1)//2-j)
                assert f[2*j+1] == c*comb(n, 2*j+1)
                assert f[2*j] == -c*comb(n, 2*j)*n*(n+1)*(1+4*j*s)/(2*(2*j+1))
    print("Old coefficient formula checked in both parities")


if __name__ == "__main__":
    old_coefficients()
    sextic()
    rh_check()
    determinants()
    local()
    crossing()
