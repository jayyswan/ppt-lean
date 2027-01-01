"""Exact coefficient and rank tests for Wall-Sine-Generators. No dependencies."""
from fractions import Fraction as Q
from math import comb, prod
from itertools import permutations, zip_longest


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def scale(a, c):
    return trim([x*c for x in a])


def add(*args):
    return trim([sum(t) for t in zip_longest(*args, fillvalue=0)])


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for j, y in enumerate(b):
        for i, x in enumerate(a):
            c[i+j] += x*y
    return trim(c)


def power(a, n):
    c = [1]
    for _ in range(n):
        c = mul(c, a)
    return c


def rem(a, b):
    a = a[:]
    while len(a) >= len(b):
        a = add(a, scale([0]*(len(a)-len(b))+b, -Q(a[-1], b[-1])))
    return a


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return scale(a, Q(1, a[-1]))


def coprime(a, b, p=1009):
    # Monic rational a, p-integral inputs. A modular Bezout witness suffices.
    def reduce_mod(g):
        return trim([x.numerator*pow(x.denominator, -1, p) % p for x in g])
    assert a[-1] == 1
    a, b = reduce_mod(a), reduce_mod(b)
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            scale_b = a[-1]*inv % p
            for j in range(1, len(b)+1):
                a[-j] = (a[-j]-scale_b*b[-j]) % p
            trim(a)
        a, b = b, a
    return len(a) == 1


def source(n, s):
    # (5), using U^n V=2Y U^n-U^(n+1)
    B, C = n*(1+(n-1)*s), n*(n+1)*s
    a = [0]*(n+1)
    for k in range(0, n, 2):
        a[n-k] = comb(n, k)*(-2)**(k//2)
        a[n-k-1] = -Q((-2)**(k//2), 2)*(
            (B-C)*comb(n+1, k+1)+2*C*comb(n, k+1))
    return a


def image(a, lam):
    h, g = [], []
    for x in reversed(a):
        h, g = add([x], [0]+g), add(h, scale(g, -lam))
    norm = add(mul(h, h), scale(mul(h, g), -lam), [0]+scale(mul(g, g), -1))
    return scale(norm, Q(1, norm[-1])), h, g


def sums(coeff, count):
    # Monic coefficients in Q[u], indexed by decreasing degree.
    S = [[len(coeff)-1]]
    for k in range(1, count+1):
        S.append(add(scale(coeff[k], -k),
                     *(scale(mul(coeff[j], S[k-j]), -1) for j in range(1, k))))
    return S


def recover(f):
    n = len(f)-1
    x = [a[0] if a else 0 for a in sums([[c] for c in reversed(f)], 3)]
    c = 2*n*(n-1)
    D = x[1]-c
    a0, a1 = source(n, Q(0)), source(n, Q(1))
    intercept, slope = -a0[-2], a0[-2]-a1[-2]
    pol = [add([b], scale([-intercept, 1], (t-b)/slope)) for b, t in zip(a0, a1)]
    S = sums(pol[::-1], 6)
    e3, e4 = scale(pol[-4], -1), pol[-5][0]
    quartic = add([c*D**2, 0, Q(c*c, 2)-4*e4+c*D+D**2-x[2]],
                   [0]+scale(e3, 6*D), [0]*3+scale(e3, -2))
    assert len(quartic) == 5
    ulam = [D, 0, -1]

    def equation(k):
        return add([0]*k+[-x[k]], *(
            [0]*(k-j)+scale(mul(S[2*k-j], power(ulam, j)), comb(k, j))
            for j in range(k+1)))

    assert equation(2) == quartic
    check = gcd(quartic, equation(3))
    print("Candidate degrees using two and three traces:", len(quartic)-1, len(check)-1)
    assert len(check) == 2
    u = -check[0]
    s, lam = (u-intercept)/slope, D/u-u
    assert 0 < s < Q(1, 2*n) and lam != 0
    a = source(n, s)
    b, A0, A1 = image(a, lam)
    assert b == f and coprime(f, A1)
    assert coprime(f, [i*f[i] for i in range(1, n+1)])
    # Substitution y=-A0/A1 into the quadratic, and inverse on every y-slot.
    assert not rem(add(mul(A0, A0), scale(mul(A0, A1), -lam),
                       [0]+scale(mul(A1, A1), -1)), f)
    def compose(g):
        h = []
        for a_i in reversed(g):
            h = add(mul(h, [0, lam, 1]), [a_i])
        return h
    assert not rem(add(compose(A0), [0]+compose(A1)), a)
    # Independent coefficient-wise expansion of both harmonics.
    B, C = n*(1+(n-1)*s), n*(n+1)*s
    real, imag = [1], []
    for _ in range(n):
        real, imag = add([0]+real, scale(imag, 2)), add([0]+imag, scale(real, -1))
    top = add([0]+real, scale(imag, 2), scale(add([0]+imag, scale(real, -1)), B))
    low = add([0]+real, scale(imag, -2), scale(add([0]+imag, real), C))
    assert add(top, low) == [0]+scale(a, 2)
    print("Recovered s, lambda:", s, lam, "inverse degrees", len(A0)-1, len(A1)-1)
    print("Input nonzero degrees:", [i for i, c in enumerate(f) if c])
    print("Circle support:", [0, 1, n, n+1], "frequencies", (n+1)//2, (n-1)//2)
    return s, lam


def rank_certificate(f, b, p):
    # Degree (n+b) columns: each mixed fifth derivative of f times degree (5+b).
    n = len(f)-1
    basis = {}
    for j in range(6):
        a = [int(f[i].numerator)*pow(f[i].denominator, -1, p)
             *comb(i, j)*comb(n-i, 5-j) % p for i in range(j, n-4+j)]
        for k in range(b+6):
            v = [0]*k+a+[0]*(b+5-k)
            assert len(v) == n+b+1
            for i, x in enumerate(v):
                if not x:
                    continue
                if i not in basis:
                    inv = pow(x, -1, p)
                    basis[i] = [c*inv % p for c in v]
                    break
                v = [(y-x*z) % p for y, z in zip(v, basis[i])]
    return len(basis)


def counterexample():
    p, r = 401, 131
    for v in (p, r, 53):
        assert all(v % i for i in range(2, v) if i*i <= v)
    es = [5, 7, 11, 13, 17]
    centers = [2*(j+p*i) for j, e in enumerate(es) for i in range(e)]
    assert len(set(centers)) == 53 and all(a % 2 == 0 for a in centers)
    assert [sum((a-2*j) % p == 0 for a in centers) for j in range(5)] == es
    assert [x for x in centers if sum((x-y) % r == 0 for y in centers) > 1] == [2, 12840]
    assert 2*p*r % 4 == 2 and p > 1+11*2*max(es)
    def evaluate(t):
        return prod(t-a for a in centers)-2*p*r
    assert all(evaluate(t-1)*evaluate(t+1) < 0 for t in centers)
    assert all(evaluate(2*j) % (p*p) != 0 for j in range(5))
    assert evaluate(2) % (r*r) != 0
    print("53 sign brackets, Eisenstein at 2, collision at 131, blocks at 401:", es)


def local_determinant():
    """Equation (11), with exponents deliberately identical mod 401."""
    p, e, precision = 401, 5, 24
    mod = p**precision
    assert all(p % n for n in range(2, 21)) and p > 1+11*2*17
    z = next(a for a in range(2, p) if pow(a, e, p) == 1)
    z = pow(z, p**(precision-1), mod)
    assert pow(z, e, mod) == 1 and z % p != 1

    # Arithmetic modulo p^precision and pi^e=p.
    one = [1]+[0]*(e-1)

    def times(a, b):
        v = [0]*e
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                v[(i+j) % e] += x*y*(p if i+j >= e else 1)
        return [x % mod for x in v]

    def exp(a, k):
        t = one
        while k:
            if k % 2:
                t = times(t, a)
            a = times(a, a)
            k //= 2
        return t

    def val(x):
        assert x
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v

    exps = [0, p, p**2, 2*p**2, p**2+p]
    rows = [[exp([1, pow(z, i, mod), 0, 0, 0], k) for k in exps] for i in range(e)]
    det = [0]*e
    pairs = [(i, j) for j in range(e) for i in range(j)]
    for perm in permutations(range(e)):
        term = one
        for i, j in enumerate(perm):
            term = times(term, rows[i][j])
        sign = (-1)**sum(perm[i] > perm[j] for i, j in pairs)
        det = [(x+sign*y) % mod for x, y in zip(det, term)]
    result = min(val(x)+Q(i, e) for i, x in enumerate(det) if x)
    expected = Q(len(pairs), e)+sum(val(exps[j]-exps[i]) for i, j in pairs)
    assert result == expected < precision
    print("v_401 of determinant:", result, "predicted", expected)


if __name__ == "__main__":
    n, r, lam = 83, 167, 7
    y = source(n, Q(1, r))
    data, _, _ = image(y, lam)
    assert recover(data) == (Q(1, r), lam)
    for b in reversed(range(10)):
        ranks = [rank_certificate(data, b, p) for p in (1009, 1013)]
        print("excess", b, "ranks", ranks, "of", 6*(b+6))
        if min(ranks) == 6*(b+6):
            break
    assert b == 9 and min(ranks) == 90
    counterexample()
    local_determinant()
