"""Square-ratio preparations followed by an exact Jacobian test.
Run with python-flint and SymPy. No decimal approximations.
"""
from math import comb, gcd, lcm
from itertools import product
from functools import lru_cache
from fractions import Fraction as Fr
from sympy import Matrix
from flint import nmod_mat, nmod_poly
from WALL_offset_inverse_hypersurface import (
    X, one, p, n, settings, target, mat, helper, inverse, norm)


def jets():
    # v(z) = (1-z)/sqrt(1-2z+2z^2) at infinity, metrics p=i, b=i^2.
    def infinity_coeff(i):
        def t(m):
            return sum(Fr((-1)**l*comb(2*l, l)*comb(l, m-l)*(-2)**(2*l-m)*2**(m-l), 4**l)
                       for l in range((m+1)//2, m+1))
        return t(i)-t(i-1)
    assert infinity_coeff(1) == 0
    degrees = [0]+list(range(2, 12))
    jet = Matrix([[infinity_coeff(i)*j**i for j in range(1, 12)] for i in degrees])
    assert jet.det()
    a = jet.inv()[:, -1]
    assert all(a)
    assert list(jet*a) == [0]*10+[1]
    print('Exact jet order 11 at infinity, all 11 weights nonzero.')


@lru_cache(None)
def contact_direction():
    # The small replay has just six metrics. Use contact of order six.
    # Coefficients of (1-cz)/sqrt(1-2cz+(c^2+r^2)z^2).
    def column(c, r):
        def coeff(m):
            return sum(Fr((-1)**l*comb(2*l, l)*comb(l, m-l)
                          *(-2*c)**(2*l-m)*(c*c+r*r)**(m-l), 4**l)
                       for l in range((m+1)//2, m+1))
        return [coeff(i)-c*coeff(i-1) for i in [0, 2, 3, 4, 5, 6]]
    jet = Matrix([column(c, r) for c, r, a in settings(1, -1)]).T
    a = jet.inv()[:, -1]
    den = lcm(*(int(v.q) for v in a))
    a = [int(v*den) for v in a]
    div = gcd(*a)
    a = [v//div for v in a]
    check = list(jet*Matrix(a))
    assert all(a) and check[:-1] == [0]*5 and check[-1] and int(check[-1]) % p
    # Reduce the integer direction for modular evaluation of the sign product.
    return [v % p for v in a]


def derivative(g, direction):
    # Interpolate the weight derivative of the unnormalized half product.
    vand = nmod_mat([[pow(i, j, p) for j in range(33)] for i in range(33)], p)
    diff = [int(v) for v in vand.inv().tolist()[1]]
    base = settings(1, -1)
    def shifted(i):
        s = [(t, r, a+i*c) for (t, r, a), c in zip(base, direction)]
        return nmod_poly([int(w) % p for w in norm(s)], p)
    return sum(c*shifted(i) for i, c in enumerate(diff)) % g


def charpoly(v, g):
    powers = helper.power_matrix(v, g, n+1)
    ker, r = powers.transpose().nullspace()
    assert r == 1
    poly = helper.mono(nmod_poly([int(ker[i, 0]) for i in range(n+1)], p))
    assert poly.degree() == n and poly.compose_mod(v, g) == 0
    inv = nmod_poly([int(c) for c in helper.power_matrix(v, g, n).inv().tolist()[1]], p)
    assert inv.compose_mod(v, g) == X
    return poly, inv


def prepare(depth, g, s, q1, q2, dy):
    m = 4**depth
    h = n//(4*m)-(2 if depth == 0 else 1)
    u = nmod_poly([pow(31, i*i+1, p) for i in range(h+1)], p)
    v = nmod_poly([pow(43, i*i+i, p) for i in range(h+1-(2 if depth else 0))], p)
    x = (s*u*inverse(v, g)) % g
    a, b = q1*u*u, q2*v*v
    w = x
    for _ in range(depth):
        w = (w*w-1)**2*inverse(4*w*(w*w+1), g) % g
        a, b = (a-b)**4, 16*a*b*(a+b)**2
    assert (w*w*b-a) % g == 0
    assert a.gcd(b) == 1
    assert (a.degree(), b.degree()) == ((94, 94) if not depth else (96, 92))
    t = w+3
    z = (t-t*t*pow(6, -1, p)) % g
    a = (9*b-a)*pow(6, -1, p)
    assert (a-z*b) % g == 0
    f, invx = charpoly(x, g)
    transformed, invz = charpoly(z, g)
    assert f.compose_mod(x.compose_mod(invz, transformed), transformed) == 0
    assert g.compose_mod(invx, f) == 0
    print('Depth', depth, 'map degrees', a.degree(), b.degree(),
          'inverse degrees', invx.degree(), invz.degree())
    for name, poly in [('input', f), ('transformed', transformed), ('offset', g)]:
        print(name, 'support 0..192 except', [i for i in range(n+1) if not poly[i]])
    # Projective map tangent after clearing B^2, then the two weight motions.
    W = a.derivative()*b-a*b.derivative()
    cols = [X**i for i in range(n-3)]+[W*u % g for u in dy]
    assert mat(cols).rank() == n-1
    assert mat(cols+[(t*b)**2 % g]).rank() == n
    assert mat(cols+[a*b % g]).rank() == n-1
    print('Weight and map rank 191, with quadratic 192, affine control 191.')
    prepared, _ = charpoly(t, g)
    assert all(prepared[i] for i in range(n+1))
    assert decode(prepared, a.degree(), b.degree()) == [(0, 0, t, p-6)]
    print('Recovered sole match on grid, 1/lambda = -6.', flush=True)


def extract(t, g, da, db):
    # One given embedding. Recover the hidden coefficient without A or B.
    # The part above degree da of (t+lambda*t^2)B must vanish.
    def high(r):
        cols = [(r*X**i) % g for i in range(db+1)]
        return nmod_mat([[int(col[j]) for col in cols] for j in range(da+1, n)], p)
    m, l = high(t), high(t*t % g)
    assert m.rank() == db+1
    # Left inverse from the pivot rows. Eigenvalues of -m_left*l are 1/lambda.
    echelon, rank = m.transpose().rref()
    idx = [next(j for j in range(n-da-1) if echelon[i, j]) for i in range(rank)]
    sub = lambda v: nmod_mat([[int(v[i, j]) for j in range(db+1)] for i in idx], p)
    eig = (-sub(m).solve(sub(l))).charpoly()
    hits = []
    for a, _ in eig.roots():
        if a and (m*int(a)+l).rank() < db+1:
            hits.append(int(a))
    return hits


@lru_cache(None)
def grid():
    trials = []
    for u, v in product(range(-1, 2), repeat=2):
        data = [(c, r, a+(u if i == 2 else 0)+v*contact_direction()[i])
                for i, (c, r, a) in enumerate(settings(1, -1))]
        poly = nmod_poly([int(w) % p for w in norm(data)], p)
        if poly.degree() == n and [a.degree() for a, e in poly.factor()[1]] == [n]:
            trials.append((u, v, helper.mono(poly)))
    return trials


def decode(f, da, db):
    # No multiplier, shift, lambda, weight point, or embedding is supplied.
    assert [a.degree() for a, e in f.factor()[1]] == [n]
    hits = []
    for u, v, g in grid():
        first = helper.one_root(f, g)
        for t in helper.orbit(first, g):
            for eig in extract(t, g, da, db):
                hits.append((u, v, t, eig))
    print('Irreducible grid entries', len(grid()), 'embeddings', n*len(grid()), flush=True)
    return hits


def main():
    jets()
    g = helper.mono(target(1, -1))
    assert [a.degree() for a, e in g.factor()[1]] == [n]
    (p1, r1, _), (p2, r2, _) = settings(1, -1)[:2]
    q1, q2 = (X-p1)**2+r1**2, (X-p2)**2+r2**2
    f = target(1, -1)
    grad = [derivative(g, [int(i == j) for i in range(6)]) for j in range(3)]
    grad.append(derivative(g, contact_direction()))
    s = (X-p1)*grad[1]*inverse((X-p2)*grad[0], g) % g
    assert (s*s*q2-q1) % g == 0
    dy = [-w*inverse(f.derivative(), g) % g for w in grad[2:]]
    for depth in (0, 1, 2):
        prepare(depth, g, s, q1, q2, dy)


if __name__ == '__main__':
    main()
