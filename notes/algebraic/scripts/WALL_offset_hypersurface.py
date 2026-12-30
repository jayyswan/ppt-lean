"""Exact test for Wall-Offset-Hypersurface.md, using python-flint.
Only the dense input and a fixed pencil are passed to the decoder.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import json
import sys
from flint import (nmod_poly, nmod_mat, fmpz_mod_poly_ctx, fq_default_ctx,
                   fq_default_poly_ctx)
from WALL_projective_real import norm

p = 1031
assert all(p % d for d in range(2, 33))
X = nmod_poly([0, 1], p)
ONE = X**0


def vec(v, n):
    return [int(v[i]) for i in range(n)]


def matrix(rows):
    return nmod_mat(rows, p)


def mono(poly):
    return poly*int(1/poly[poly.degree()])


def inverse(v, f):
    g, a, _ = v.xgcd(f)
    assert g == 1
    return a % f


def pencil():
    """Interpolate in T = first weight squared. The unnormalized degree is 16."""
    samples = []
    for j in range(18):
        z = norm([(i+1, 6**(2*i+2), 6**i if i else j) for i in range(6)])
        samples.append([int(z[i]) % p for i in range(193)])
    a = matrix([[pow(j*j, i, p) for i in range(17)] for j in range(17)])
    c = a.solve(matrix(samples[:17]))
    assert (matrix([[pow(17**2, i, p) for i in range(17)]])*c).tolist()[0] == samples[-1]
    return [nmod_poly([int(x) for x in row], p) for row in c.tolist()]


def at(pen, t):
    return sum(pow(t, i, p)*z for i, z in enumerate(pen))


def power_matrix(v, f, n):
    val, rows = ONE, []
    for _ in range(n):
        rows.append(vec(val, f.degree()))
        val = val*v % f
    return matrix(rows)


def dickson(j, f):
    # D_j(u+1/u) = u^j+1/u^j
    a, b = 2*ONE, X
    for bit in bin(j)[2:]:
        mid = (a*b-X) % f
        if bit == '0':
            a, b = (a*a-2) % f, mid
        else:
            a, b = mid, (b*b-2) % f
    return a


def plant(pen):
    g, = [z for z, e in at(pen, 1).factor()[1] if z.degree() == 172]
    n = g.degree()
    d = n-3
    assert gcd(d, p**(2*n)-1) == 1
    x = dickson(pow(d, -1, p**(2*n)-1), g)
    rows = power_matrix(x, g, n+1).transpose()
    ker, dim = rows.nullspace()
    assert dim == 1
    f = mono(nmod_poly([int(ker[i, 0]) for i in range(n+1)], p))
    assert f.degree() == n and f.compose_mod(x, g) == 0
    return f


def orbit(y, f):
    for _ in range(f.degree()):
        yield y
        y = y.pow_mod(p, f)


def one_root(g, f):
    """One embedding, by splitting with the finite field trace of x*Y."""
    n = f.degree()
    F = fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(vec(f, n+1)))
    R = fq_default_poly_ctx(F)
    G = R(vec(g, n+1))
    u, v = [matrix([vec(y, n) for y in orbit(X, z)]) for z in (f, g)]
    w = v.transpose()*u
    coeffs = [F([int(a) for a in row]) for row in w.tolist()]
    trace = R(coeffs)
    for j in range(p):
        lin = (trace-j).gcd(G)
        if lin.degree() == 1:
            root = nmod_poly([int(a) for a in (-lin[0]/lin[1]).to_list()], p)
            assert g.compose_mod(root, f) == 0
            return root
    raise AssertionError('trace did not isolate a slot')


def decode(f, pen):
    """Test *all* F_p settings and all embeddings for this input."""
    n = f.degree()
    assert [a.degree() for a, m in f.factor()[1]] == [n]
    hits, count, pole_checked = [], 0, False
    for t in range(p):
        poly = at(pen, t)
        if poly.degree() != 192 or poly.gcd(poly.derivative()) != 1:
            continue
        for g, mult in poly.factor()[1]:
            if g.degree() != n:
                continue
            count += 1
            root = one_root(g, f)
            choices = list(orbit(root, f))
            for h in choices:
                if h.degree() <= n-2:
                    hits.append((t, h, g))
            if not pole_checked and all(h.degree() == n-1 for h in choices):
                check_single_pole(f, pen, t, choices, g)
                pole_checked = True
    assert pole_checked
    print('Good degree-n factors:', count, 'one-row matches:', len(hits), flush=True)
    exact = [(t, h, g) for t, h, g in hits if h.degree() <= n-3]
    print('Two-row matches:', [(t, h.degree()) for t, h, g in exact])
    (t, h, g), = exact
    assert h.degree() == n-3 and at(pen, t).compose_mod(h, f) == 0
    assert all(y.degree() > n-3 for y in list(orbit(h, f))[1:])
    a = power_matrix(h, f, n)
    back = nmod_poly([int(c) for c in a.inv().tolist()[1]], p)
    assert back.compose_mod(h, f) == X and h.compose_mod(back, g) == X
    assert f.compose_mod(back, g) == 0
    return t, h, g


def check_single_pole(f, pen, t, choices, g):
    n = f.degree()
    poles = [int((X*h % f)[n-1]/h[n-1]) for h in choices]
    counts = Counter(poles)
    poly = at(pen, t)
    pt = at([i*b for i, b in enumerate(pen)][1:], t)
    # This test is independent of the choice of a starting embedding.
    for u in sorted(counts):
        if counts[u] != 1:
            continue
        h = choices[poles.index(u)]
        rate = -pt.compose_mod(h, f)*inverse(poly.derivative().compose_mod(h, f), f) % f
        derivative = int(((X-u)*rate % f)[n-1])
        if derivative:
            break
    else:
        raise AssertionError('no unique transverse pole')
    a = (X-u)*h % f
    assert a.degree() == n-2 and a*inverse(X-u, f) % f == h
    assert sum(((X-u)*v % f).degree() <= n-2 for v in choices) == 1
    back = nmod_poly([int(c) for c in power_matrix(h, f, n).inv().tolist()[1]], p)
    assert f.compose_mod(back, g) == 0 and back.compose_mod(h, f) == X
    print('Single pole T, u, derivative:', t, u, derivative, flush=True)
    print('Single-pole endpoint degrees 0 through', n, 'except',
          [i for i, a in enumerate(g) if not a], flush=True)


def check_tangent(f, pen, t, h):
    n, d = f.degree(), h.degree()
    z = at(pen, t)
    ydot = -at([i*b for i, b in enumerate(pen)][1:], t).compose_mod(h, f)
    ydot = ydot*inverse(z.derivative().compose_mod(h, f), f) % f
    dh = h.derivative()
    assert dh.gcd(dh.derivative()) == 1
    # The conormal multiplies h' by the linear polynomial cancelling ydot.
    assert ydot[n-1]
    w = X-int((X*ydot % f)[n-1]/ydot[n-1])
    c = dh*w
    assert c.degree() == n-3 and c.gcd(f) == 1
    assert (c*ydot*inverse(dh, f) % f).degree() < n-1
    assert all((c*X**i*inverse(dh, f) % f).degree() < n-1 for i in range(d+1))
    print('Conormal degree:', c.degree(), 'critical divisor degree:', dh.degree())
    # On the normalized h-variation, check the injective map in the proof
    # with an arbitrary W/V of largest permitted degree one.
    def integ(t):
        return nmod_poly([0]+[int(t[i]/(i+1)) for i in range(t.degree()+1)], p)
    V, W = X+8, X+9
    cols = [V*integ(X**i*W)-W*integ(X**i*V) for i in range(d-1)]
    assert matrix([vec(a, n) for a in cols]).rank() == d-1
    print('Common-factor variation rank:', d-1)


def main():
    pen = pencil()
    path = Path(__file__).with_suffix('.json')
    if '--input' in sys.argv:
        src = json.loads(Path(sys.argv[sys.argv.index('--input')+1]).read_text())
        assert src['prime'] == p
        f = nmod_poly(src['coefficients_ascending'], p)
    else:
        f = plant(pen)
    print('Input degree, nonzero coefficients:', f.degree(), sum(bool(a) for a in f))
    t, h, g = decode(f, pen)
    for label, poly in [('Endpoint', g), ('Full pencil', at(pen, t))]:
        print(label, 'degrees 0 through', poly.degree(), 'except',
              [i for i, a in enumerate(poly) if not a])
    check_tangent(f, pen, t, h)
    if '--emit' in sys.argv:
        path.write_text(json.dumps(dict(prime=p, coefficients_ascending=vec(f, f.degree()+1)))+'\n')


if __name__ == '__main__':
    main()
