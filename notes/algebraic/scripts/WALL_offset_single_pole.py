"""Rational recovery from a squared set of roots. Requires python-flint and SymPy."""
import json
from pathlib import Path
from flint import fmpq_poly, fmpz_poly, nmod_poly
from WALL_projective_real import norm, isolate
from sympy import primerange

X = fmpz_poly([0, 1])
original = Path(__file__).with_name('WALL_projective_real.json')


def split(g):
    return [fmpz_poly([g[i] for i in range(j, g.degree()+1, 2)]) for j in range(2)]


def squares(g):
    e, o = split(g)
    return e*e-X*o*o


def settings(weight):
    return [(i+1, 6**(2*i+2), 6**i if i else weight) for i in range(6)]


def interpolate(xs, ys):
    # Over Q with exact coefficient division
    f = fmpq_poly()
    basis = fmpq_poly([1])
    for a, b in zip(xs, ys):
        f += basis*((b-f(a))/basis(a))
        basis *= fmpq_poly([-a, 1])
    return f.numer()


def recover(f):
    n = f.degree()
    assert n == 192
    # The unnormalized norm has degree <=16 in T, and its square transform <=32.
    xs = [i*i for i in range(34)]
    samples = [squares(norm(settings(i))) for i in range(34)]
    common = X*0
    for j in reversed(range(n)):
        values = [s[j]*f[n]-s[n]*f[j] for s in samples]
        if not any(values):
            continue
        rel = interpolate(xs, values)
        assert rel.degree() <= 32
        common = common.gcd(rel)
        print('Compared coefficient', j, 'gcd degree', common.degree(), flush=True)
        if common.degree() <= 1:
            break
    assert common.degree() == 1
    t, r = divmod(-int(common[0]), int(common[1]))
    assert r == 0 and t == 1
    data = settings(1)
    g = norm(data)
    g = g//int(g.content())
    if g[n] < 0:
        g = -g
    check = squares(g)
    assert check*f[n] == f*check[n]
    e, o = split(g)
    # Over Q it suffices to prove the two leading coefficient assertions
    # by one good reduction, since the pole formula cancels the top term.
    def reduce(h):
        return nmod_poly([int(v) % p for v in h], p)
    for p in primerange(1009, 5000):
        fm = reduce(f)
        x = reduce(X)
        if fm.degree() != n or fm.gcd(fm.derivative()) != 1:
            continue
        unit, inv, _ = reduce(o).xgcd(fm)
        if unit != 1 or reduce(o).degree() != o.degree():
            continue
        y = -reduce(e)*inv % fm
        assert y*y % fm == x
        if y.degree() != n-1:
            continue
        u = (x*y % fm)[n-1]/y[n-1]
        numerator = (x-int(u))*y % fm
        if numerator.degree() == n-2 and fm(int(u)) != 0:
            break
    else:
        raise AssertionError('no good reduction for the single pole')
    print('Weight squared', t, 'single pole modulo', p, int(u))
    for label, a in [('input', f), ('endpoint', g)]:
        print(label, 'degrees 0 through', n, 'except', [i for i in range(n+1) if not a[i]])
    return g, isolate(data)


if __name__ == '__main__':
    cert = json.loads(original.read_text(encoding='utf-8'))
    source = fmpz_poly([int(c) for c in cert.pop('coefficients_ascending')])
    # The decoder receives only the transformed polynomial, not the planted weight.
    recovered, crossing = recover(squares(source))
    assert recovered == source
    assert json.loads(json.dumps(crossing)) == cert
    print('Recovered the previous polynomial and every certified crossing.')
