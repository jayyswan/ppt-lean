"""A prescribed-input control for Wall-Partner-Matched-Pair.md. Standard library."""
from fractions import Fraction as Q
from math import comb, gcd, isqrt, lcm

N = 11
C = [Q(n, 10000) for n in (39588, 36556, 31644, 26261, 21358, 17345, 14291, 12126, 10749, 10082)]


def add(a, b):
    c = [0]*max(len(a), len(b))
    for v in (a, b):
        for i, x in enumerate(v):
            c[i] += x
    return c


def scale(x, a):
    return [x*y for y in a]


def product(polys):
    ans = [1]
    for p in polys:
        out = [0]*(len(ans)+len(p)-1)
        for i, x in enumerate(ans):
            for j, y in enumerate(p):
                out[i+j] += x*y
        ans = out
    return ans


def value(p, x):
    v = 0
    for y in p[::-1]:
        v = v*x+y
    return v


f = add([-2], product([[-4*j, 1] for j in range(1, N+1)]))


def reduce_f(a):
    b = a[:] + [0]*max(N-len(a), 0)
    while len(b) > N:
        k = len(b)-N-1
        v = b.pop()
        for i in range(N):
            b[i+k] -= v*f[i]
    return b


def solve(cols, rhs):
    rows = [list(map(Q, row)) for row in zip(*cols, rhs)]
    det = 1
    for i in range(N):
        k = next(j for j in range(i, N) if rows[j][i])
        if i != k:
            rows[i], rows[k] = rows[k], rows[i]
            det *= -1
        det *= rows[i][i]
        rows[i] = scale(1/rows[i][i], rows[i])
        for j in range(N):
            if j != i:
                rows[j] = add(rows[j], scale(-rows[j][i], rows[i]))
    return [r[-1] for r in rows], det


def norm(a):
    cols = [reduce_f([0]*i+a) for i in range(N)]
    d = solve(cols, [0]*N)[1]
    assert d.denominator == 1
    return abs(int(d))


def primitive(p):
    v = scale(lcm(*(x.denominator for x in p)), p)
    return [int(x)//gcd(*map(int, v)) for x in v]


def linear_system(r, shifts, reduction, w4):
    # r = c0 + sum w_c*(r^2-1)/((c-1)*r^2+4-c), with w4 fixed.
    q = product([r, r])
    d = add(q, [-1])
    qs = [add(scale(c-1, q), [4-c]) for c in shifts]
    qs.append(scale(3,q))
    den = product(qs)
    cols = [reduction(den)]
    for i in range(len(shifts)):
        cols.append(reduction(product([d]+qs[:i]+qs[i+1:])))
    rhs = reduction(add(product([r, den]),scale(-w4,product([d]+qs[:-1]))))
    coeffs, det = solve(cols, rhs)
    assert det
    assert all(sum(x*y for x, y in zip(row, coeffs)) == z for row, z in zip(zip(*cols), rhs))
    return coeffs[0], coeffs[1:], [primitive(q) for q in qs[:-1]]


def independence(qs):
    # Integer norm with a private odd valuation at an unramified prime.
    ns = [norm(p) for p in qs]
    disc = norm([i*f[i] for i in range(1, N+1)])
    evidence = []
    for i, a in enumerate(ns):
        exclude = disc
        for j, v in enumerate(ns):
            if i != j:
                exclude *= v
        while (g := gcd(a, exclude)) != 1:
            a //= g
        assert a > 1 and isqrt(a)**2 != a
        evidence.append(a.bit_length())
    return evidence


def endpoint_test(q, ws):
    """Check the endpoint test polynomial and weighted sum of Section 4.2."""
    d = N//2
    S = sum((2*j+1)**2 for j in range(d))
    b = [[1], [3, -4]]
    while len(b) < d:
        b.append(add(product([[2, -4], b[-1]]), scale(-1, b[-2])))
    kernel = [0]
    for j in range(d):
        kernel = add(kernel, scale(Q(2*j+1, S), b[j]))
    P = product([kernel, kernel])
    assert P[0] == 1 and len(P)-1 <= N-2
    # Arcsine moments on [0,1] are binomial(2j,j)/4^j.
    integral = sum(x*Q(comb(2*j, j), 4**j) for j, x in enumerate(P, 1))
    assert integral == Q(1, 2*S)
    norm_q = solve([reduce_f([0]*i+q) for i in range(N)], [0]*N)[1]
    total = 0
    for c, w in zip(C+[Q(4)], ws):
        v = (4-c)/(3*c)
        a = add(scale(1-v, q), [4*v])
        norm_a = solve([reduce_f([0]*i+a) for i in range(N)], [0]*N)[1]
        rho = norm_q/norm_a
        assert 0 < rho <= 1
        total += w*value(P, v)*rho/c**2
    assert ws[-1]/16 <= total <= Q(3, 4*S)
    print("Endpoint test: polynomial degree, S, L0:", len(P)-1, S, 12/ws[-1])


def main():
    assert f[-1] == 1 and not any(x % 2 for x in f[:-1]) and f[0] % 4 == 2
    assert all(value(f, 4*j-1)*value(f, 4*j+1) < 0 for j in range(1, N+1))
    print("Eisenstein at 2. Disjoint positive isolating intervals:", N)
    w4 = Q(1, 1000)
    r0 = Q(3, 2)
    # First solve the confluent problem at the rational mark.
    _, ws, _ = linear_system([r0, 1], C, lambda a: a[:N], w4)
    assert min(ws) > 0
    print("Positive weights at the mark:", len(ws)+1)
    r = [r0, Q(1, 1024)]
    assert 1 < r0 and value(r, 4*N+1) < 2
    c0, ws, qs = linear_system(r, C, reduce_f, w4)
    assert min(ws) > 0
    L = 12/w4
    h2 = [L*w/(c*(c-1)) for c, w in zip(C, ws)]
    radius2 = L**2/4 + 1 + sum(h2) - L*c0
    assert 0 < min(h2) and 0 < radius2
    # Independently clear denominators of the averaged circle equation.
    q = product([r, r])
    denoms = [add(scale(c-1, q), [4-c]) for c in C+[4]]
    numerators = [add(scale(c*c-1, q), [4-c*c]) for c in C+[4]]
    lhs = product([add([L**2/4-radius2], scale(-L, r))]+denoms)
    for i, h in enumerate(h2+[1]):
        lhs = add(lhs, scale(h, product([numerators[i]]+denoms[:i]+denoms[i+1:])))
    assert not any(reduce_f(lhs))
    print("Exact averaged equation in Q[T]/f. Shifts:", len(C)+2)
    endpoint_test(q, ws+[w4])
    print("Squared radius is between", int(radius2), "and", int(radius2)+1)
    # A second obstruction is independent of all higher product relations.
    energy_bound = sum(c*h for c, h in zip(C, h2))
    assert L > 8 and (L-8)**2 * max(h2) > energy_bound**2
    print("Upper bound for the singleton energy:", int(energy_bound)+1)
    print("Lower bound for a mixed coefficient:", isqrt(int((L-8)**2*max(h2))))
    print("Private nonsquare norm bit lengths:", independence(qs))
    print("Each singleton shift has a private sign, so the actual circle misses every intended lift.")


if __name__ == "__main__":
    main()
