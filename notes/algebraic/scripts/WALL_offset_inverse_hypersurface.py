"""Exact mod-p reconstruction and tangent checks. Run from the repository root.
Uses python-flint and SymPy. The weight grid is finite in this control.
"""
import json
from pathlib import Path
from functools import lru_cache
from itertools import product
from flint import nmod_poly as polynomial, nmod_mat
from sympy import isprime
from WALL_projective_real import norm
import WALL_offset_hypersurface as helper

p = 3643
assert isprime(p)
X = polynomial([0, 1], p)
one = X**0
n, q, d = 192, 2, 94
helper.p, helper.X, helper.ONE = p, X, one
vec, inverse = helper.vec, helper.inverse
steps = [(3, -2, 7, 4, 0, 9), (1, 5, 3, -8, 17, 0)]
origin = (-1, 13, 32, 204, 1313, 7767)


def settings(s, t):
    return [(i+1, 6**(2*i+2), a+s*steps[0][i]+t*steps[1][i])
            for i, a in enumerate(origin)]


@lru_cache(None)
def target(s, t):
    return polynomial([int(x) % p for x in norm(settings(s, t))], p)


def mat(cols):
    return nmod_mat([vec(c, n) for c in cols], p).transpose()


def plant():
    old = json.loads(Path(__file__).with_name('WALL_projective_real.json').read_text())
    g = helper.mono(polynomial([int(i) % p for i in old['coefficients_ascending']], p))
    assert g == helper.mono(target(1, -1))
    assert [m.degree() for m, e in g.factor()[1]] == [n]
    a = polynomial([pow(31, i*i+1, p) for i in range(d+1)], p)
    b = polynomial([pow(43, i*i+i, p) for i in range(d+1)], p)
    assert a.gcd(b) == 1
    x = a*inverse(b, g) % g
    ker, r = helper.power_matrix(x, g, n+1).transpose().nullspace()
    assert r == 1
    f = helper.mono(polynomial([int(ker[i, 0]) for i in range(n+1)], p))
    assert f.degree() == n and f.compose_mod(x, g) == 0
    return f


def low_fraction(x, g):
    # Stop at the first Euclidean remainder with degree <= d.
    u, v, a, b = g, x, 0*X, one
    while v.degree() > d:
        c, w = divmod(u, v)
        u, v, a, b = v, w, b, a-c*b
    if b.degree() > d or v == 0:
        return None
    assert v == b*x % g and v.gcd(b) == 1
    scale = int(1/b[b.degree()])
    return scale*v, scale*b


def recover(f):
    assert [m.degree() for m, e in f.factor()[1]] == [n]
    hits = []
    tries = 0
    for s, t in product(range(-1, 2), repeat=2):
        z = target(s, t)
        if z.degree() != n or [m.degree() for m, e in z.factor()[1]] != [n]:
            continue
        g = helper.mono(z)
        print('Testing the embeddings at', s, t, flush=True)
        root = helper.one_root(f, g)
        for x in helper.orbit(root, g):
            tries += 1
            pair = low_fraction(x, g)
            if pair:
                hits.append((s, t, g, x, *pair))
    print('Embedding tests, hits', tries, len(hits), flush=True)
    (s, t, g, x, a, b), = hits
    assert (s, t) == (1, -1) and a.degree() == b.degree() == d
    assert f.compose_mod(x, g) == 0 and x == a*inverse(b, g) % g
    h = polynomial([int(c) for c in helper.power_matrix(x, g, n).inv().tolist()[1]], p)
    assert h.compose_mod(x, g) == X and g.compose_mod(h, f) == 0
    assert (a.compose_mod(h, f)-X*b.compose_mod(h, f)) % f == 0
    print('Weights', [w for _, _, w in settings(s, t)])
    print('Degrees of numerator, denominator, inverse', a.degree(), b.degree(), h.degree())
    for name, z in [('input', f), ('endpoint', g)]:
        print(name, 'degrees 0 through', n, 'except', [i for i in range(n+1) if not z[i]])
    return g, a, b


def tangent(g, a, b):
    # The unnormalized sign product has degree <=32 along each line.
    vand = nmod_mat([[pow(i, j, p) for j in range(33)] for i in range(33)], p)
    diff = [int(v) for v in vand.inv().tolist()[1]]
    directions = []
    for u, v in [(1, 0), (0, 1)]:
        dv = sum(c*target(1+i*u, -1+i*v) for i, c in enumerate(diff))
        directions.append(-dv*inverse(target(1, -1).derivative(), g) % g)
    powers = [X**i for i in range(2*d+1)]
    assert mat(powers[:3]+directions).rank() == 5
    w = a.derivative()*b-a*b.derivative()
    inv = inverse(b*b, g)
    cols = [v*inv % g for v in powers+[w*u % g for u in directions]]
    assert mat(cols).rank() == n-1
    # The weighted pairing is coefficient n-1 of the reduced product.
    eq = nmod_mat([[int(((w*u % g)*X**i % g)[n-1]) for i in range(q+1)]
                   for u in directions], p)
    ker, dim = eq.nullspace()
    assert dim == 1
    r = polynomial([int(ker[i, 0]) for i in range(q+1)], p)
    normal = b*b*r % g
    assert normal.gcd(g) == 1
    assert all((normal*v % g)[n-1] == 0 for v in cols)
    print('Tangent rank, residual normal degree', mat(cols).rank(), r.degree())


def changed_slots():
    # The last four slots are altered. Construct the two rational normal
    # evaluation spaces directly, with the same denominator 1.
    y = list(range(1, n+1))
    z = y[:-4]+[t+800 for t in y[-4:]]
    def powers(values):
        return [[pow(t, j, p) for j in range(d+1)] for t in values]
    a, b = powers(y), powers(z)
    rank = nmod_mat([u+v for u, v in zip(a, b)], p).rank()
    h = 2*(d+1)-rank
    assert h == d+1-4
    c = nmod_mat([[t*w % p for w in u]+u for t, u in zip(z, a)], p)
    assert 2*(d+1)-c.rank() == d-4
    print('Changed slots, intersection, linear multiplier space', 4, h, d-4)
    # Nonlinear change z=y^2. A single multiplication test has many
    # solutions, but the thirteenth power contradicts the dimension
    # required by the large intersection in section 2.3.
    for j in (1, 6*q+1):
        test = nmod_mat([[pow(t, 2*j, p)*w % p for w in u]+u
                         for t, u in zip(y, a)], p)
        actual = 2*(d+1)-test.rank()
        required = d+1-6*q-j
        print('Power, actual dimension, required lower bound', j, actual, required)
        assert actual == d+1-2*j and (actual < required) == (j > 6*q)


if __name__ == '__main__':
    f = plant()
    tangent(*recover(f))
    changed_slots()
