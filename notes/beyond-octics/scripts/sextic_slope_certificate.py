"""Exact slope-coordinate replay of Sextic-offset-inverse §5 (python-flint).

Build a fixture by taking a norm. The decoder gets just its univariate
polynomial and the two quadratic forms. No tangent or square roots supplied.
"""
from math import comb
from flint import fmpq_mat, fmpq_poly as Poly

s = Poly([0, 1])
one = s**0


def fixture(forms):
    # Group-ring entries indexed by parity of the two square roots.
    r = [s-p for p, b in forms]
    D = [v*v+b for v, (_,b) in zip(r, forms)]
    def multiply(u, v):
        t = [Poly([]) for _ in range(4)]
        for i, a in enumerate(u):
            for j, b in enumerate(v):
                t[i^j] += a*b*(D[0] if i&j&1 else one)*(D[1] if i&j&2 else one)
        return t

    # Clear w1^5 w2^5, then take the norm of q(2+3u1-2u2)-s.
    q = s**5+2*s**3-s*s+3*s
    g = q(s+2)
    h = [Poly([]) for _ in range(4)]
    for j in range(6):
        for i in range(j+1):
            a, b = 5-i, 5-(j-i)
            h[(a%2)+2*(b%2)] += ((g[j] if j else g[0]-s)*comb(j,i)
                                 *(3*r[0])**i*(-2*r[1])**(j-i)
                                 *D[0]**(a//2)*D[1]**(b//2))
    for mask in (1, 2):
        h = multiply(h, [-v if i&mask else v for i,v in enumerate(h)])
    assert not any(h[1:])
    return h[0]


def signed_root(f, p, b):
    # res_S(f(S),Y^2-Q(S)) via evaluation at S=p±sqrt(Y^2-b).
    g = f(s+p)
    D = s*s-b
    a, b0 = [sum(g[j]*D**(j//2) for j in range(parity, len(g), 2))
             for parity in (0,1)]
    _, factors = (a*a-D*b0*b0).factor()
    assert len(factors) == 2 and all(t.degree() == f.degree() and e == 1
                                     for t, e in factors)
    h = factors[0][0]
    Q = (s-p)**2+b
    a, b0 = [sum(h[j]*Q**(j//2) for j in range(parity, len(h), 2))
             for parity in (0,1)]
    g, inv, _ = b0.xgcd(f)
    assert g == one
    w = (-a*inv) % f
    assert (w*w-Q) % f == 0
    return w


def solve(cols, target, n):
    red, rank = fmpq_mat([[v[i] for v in cols+[target]] for i in range(n)]).rref()
    assert rank == len(cols)
    assert all(red[i,i] == 1 for i in range(rank))
    return [red[i,rank] for i in range(rank)]


def decode(f, forms):
    n = f.degree()
    assert n == 44 and f.leading_coefficient() == 1 and f.factor()[1] == [(f,1)]
    w = [signed_root(f,p,b) for p,b in forms]
    r = [s-p for p,b in forms]
    D = [v*v+b for v, (_,b) in zip(r, forms)]
    u = []
    for a,v in zip(r,w):
        g, inv, _ = v.xgcd(f)
        assert g == one
        u.append(a*inv % f)
    # Reduce function identities BEFORE evaluating in the root field.
    # Separate parities, clearing D1^2 D2^2 in the basis 1,u1,u2,u1*u2.
    terms, pivots = [], []
    for i in range(6):
        for j in range(6-i):
            h = r[0]**(2*(i//2))*r[1]**(2*(j//2))*D[0]**(2-i//2)*D[1]**(2-j//2)
            v = [h[d%9] if d//9 == i%2+2*(j%2) else 0 for d in range(36)]
            if fmpq_mat(pivots+[v]).rank() > len(pivots):
                pivots.append(v)
                terms.append((i,j))
    cols = [u[0]**i*u[1]**j % f for i,j in terms]
    coeff = dict(zip(terms, solve(cols, s, n)))
    weights = []
    for t in [(5,0),(0,5)]:
        roots = (s**5-coeff[t]).roots()
        assert len(roots) == 1
        weights.append(roots[0][0])
    V = sum(a*v for a,v in zip(weights,u)) % f
    R = Poly(solve([V**i % f for i in range(6)], s, n))
    assert R.degree() == 5 and R[5] == 1
    neg_c = R.roots()[0][0]
    q = R(s+neg_c)
    x = V-neg_c
    assert q[0] == 0 and q(x) % f == s
    assert f(0)*f(1) < 0
    print('irreducible degree', n, 'two verified squares, reduced basis', len(cols))
    print('recovered q, c, signed coefficients of V:', q, -neg_c, weights)
    return q, -neg_c, sorted(abs(a) for a in weights)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    forms = [(1,2),(-2,3)]
    f = fixture(forms)
    assert decode(f, forms) == (s**5+2*s**3-s*s+3*s, 2, [2,3])
