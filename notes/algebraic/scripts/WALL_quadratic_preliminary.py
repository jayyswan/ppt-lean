"""Arb interval proof of a quadratic preliminary transformation.
No floating-point root selection. Requires python-flint.
"""
from math import prod
from pathlib import Path
import json
import sys
from flint import arb, arb_mat, ctx, fmpq_mat, fmpq_poly, fmpz_poly

ctx.prec = 1408
n, d = 37, 17
k = 4*n+4
N = 2*n
one = arb(1)
scale = 10**260
rho = arb(10)**-112


def norm(a):
    return max(sum(abs(x).abs_upper() for x in row).abs_upper()
               for row in a.tolist())


def floor_scaled(v, scale):
    return int((v.mid()*scale).mid().floor().unique_fmpz())


def roots():
    x = fmpz_poly([0, 1])
    f = prod(x-2*i for i in range(1, n+1))-2
    assert f[0] % 4 == 2 and all(f[i] and f[i] % 2 == 0 for i in range(n))
    out = []
    for i in range(1, n+1):
        a = arb(2*i, one/128)
        def fixed(t):
            return 2*i+2/prod(t-2*j for j in range(1, n+1) if j != i)
        # A fixed point exists by the intermediate value theorem.
        assert a.contains_interior(fixed(a))
        for _ in range(12):
            a = fixed(a)
        assert a.rad() < arb(10)**-375
        out.append(a)
    return f, out


def exact_checks(f):
    # Test actual inverse by powers at the seed, before rounding the weights.
    X = fmpq_poly([0, 1])
    z, modulus = X+X**2, fmpq_poly(f)
    powers = [fmpq_poly([1])]
    for _ in range(1, n):
        powers.append((powers[-1]*z) % modulus)
    change = fmpq_mat([[v[i] for v in powers] for i in range(n)])
    coeff = change.solve(fmpq_mat([[int(i == 1)] for i in range(n)]))
    inv = fmpq_poly([coeff[i, 0] for i in range(n)])
    assert inv(z) % modulus == X
    print('Degree of inverse at seed', inv.degree())

    # For z=x (lambda=0), take delta lambda=1 and use the tangent
    # of R/(1-t*R), scaled to preserve B(0)=1. Check after clearing B.
    A, B = X**d+3*X+2, 1+X**(d-1)
    da, db = A[0]*A, A[0]*B-A
    assert db[0] == 0 and A.gcd(B).degree() == 0
    assert da*B-A*db-A**2 == 0
    # An identity seed inside the degree-d parameter space has a kernel
    # even with lambda held fixed, by multiplication by (1+t*Y).
    A, B = X, fmpq_poly([1])
    da, db = X**2, X
    assert db[0] == 0 and da and da*B-A*db == 0
    print('Zero-parameter and identity-map singular controls verified.')


def metrics(y):
    mids = [1]+[(a+b)/2 for a, b in zip(y, y[1:])]
    p = [floor_scaled(arb(t), 10**6) for t in mids]
    p += [(200+2*j)*10000 for j in range(k-n)]
    r = [1000]*n+[200000+37*j for j in range(k-n)]
    assert len(set(p)) == k
    return p, r


def offset(y, p, r):
    dx = y-p
    q = dx*dx+r*r
    root = q.sqrt()
    return dx/root, r*r/(q*root)


def line(y, p, r):
    h = [[offset(t, a, b)[0] for a, b in zip(p, r)] for t in y]
    c = [one*(j+1)/10000 for j in range(k-n)]
    mat = arb_mat([row[:n] for row in h])
    rhs = arb_mat([[-sum(v*w for v, w in zip(row[n:], c))] for row in h])
    v = mat.solve(rhs)
    a = [v[i, 0] for i in range(n)]+c
    # The actual rational line has direction e_0. No unknown exact weight
    # or unknown slope is retained in its definition.
    return [floor_scaled(t, scale) for t in a]


def evaluate(box, x, p, r, weights):
    lam, t = box[0], box[1]
    # A = Y^17 + sum a_j Y^j, B = 1 + sum b_j Y^j (j >= 1).
    a = box[2:2+d+1]
    b = box[2+d+1:n]
    y = box[n:]
    values, extra = [], []
    jac = [[arb(0) for j in range(N)] for i in range(N)]
    for i, (s, u) in enumerate(zip(x, y)):
        z = s+lam*s*s
        v = [u**j for j in range(d+1)]
        A = v[d]+sum(c*q for c, q in zip(a, v))
        B = 1+sum(c*q for c, q in zip(b, v[1:]))
        Ap = d*v[d-1]+sum(j*a[j]*v[j-1] for j in range(1, d+1))
        Bp = sum(j*b[j-1]*v[j-1] for j in range(1, d+1))
        assert B > 0 and Ap-z*Bp > 0
        h, hp = arb(0), arb(0)
        for j, (c, l, w) in enumerate(zip(p, r, weights)):
            v0, v1 = offset(u, c, l)
            if j == 0:
                jac[i][1] = v0
                w = w+t
            assert not w.contains(0)
            h += w*v0
            hp += w*v1
        assert not hp.contains(0)
        values.append([h])
        jac[i][n+i] = hp
        jac[n+i][0] = -s*s*B
        jac[n+i][2:2+d+1] = v
        jac[n+i][2+d+1:n] = [-z*q for q in v[1:]]
        jac[n+i][n+i] = Ap-z*Bp
        extra.append([A-z*B])
    return arb_mat(values+extra), arb_mat(jac)


def main():
    f0, x = roots()
    exact_checks(f0)
    y = [(a+a*a).root(d) for a in x]
    path = Path(__file__).with_suffix('.json')
    if '--replay' in sys.argv:
        data = json.loads(path.read_text())
        centres, radii = data['centres_millionths'], data['radii_millionths']
        assert int(data['weight_denominator']) == scale
        assert data['direction_index_zero_based'] == 0
        nums = [int(v) for v in data['weight_numerators']]
    else:
        centres, radii = metrics(y)
    p = [arb(a)/10**6 for a in centres]
    r = [arb(a)/10**6 for a in radii]
    if '--replay' not in sys.argv:
        nums = line(y, p, r)
    assert len(set(centres)) == len(p) == len(r) == len(nums) == k
    assert all(b > 0 for b in radii)
    weights = [arb(a)/scale for a in nums]
    center = [one]+[arb(0) for j in range(n-1)]+[a.mid() for a in y]
    box = [a+arb(0, rho) for a in center]
    assert all(0 < a and a < b for a, b in zip(box[n:], box[n+1:]))
    assert all(not u.overlaps(c) for c in p for u in box[n:])
    assert 1+box[2+d] > 0
    f, jac = evaluate(center, x, p, r, weights)
    _, full = evaluate(box, x, p, r, weights)
    c = jac.mid().inv().mid()
    identity = arb_mat([[int(i == j) for j in range(N)] for i in range(N)])
    err = c*f
    contraction = norm(identity-c*full)
    step = norm(err)
    assert contraction < 1 and step+rho*contraction < rho
    # Enclose the fixed point once more, now relative to the first Newton step.
    error = step*contraction/(1-contraction)
    change = -err[0, 0]+arb(0, error)
    assert not change.contains(0)
    assert all(x[i]+box[0]*x[i]**2 < x[i+1]+box[0]*x[i+1]**2 for i in range(n-1))
    for slots in (x, [s+box[0]*s*s for s in x], box[n:]):
        poly = [arb(1)]
        for s in slots:
            poly = [a-s*b for a, b in zip([arb(0)]+poly, poly+[arb(0)])]
        assert len(poly) == n+1 and all(not c.contains(0) for c in poly)
    print('Eisenstein input, transformed and slope degrees 0 through', n)
    print('Offsets', k, 'unknowns', N, 'box radius', rho.str(4))
    print('Step <=', step.str(6), 'contraction <=', contraction.str(6))
    print('Certified lambda minus 1', change.str(14))
    print('All transformed slots distinct, positive and regular.')
    if '--emit' in sys.argv:
        out = dict(centres_millionths=centres, radii_millionths=radii,
                   weight_denominator=str(scale), weight_numerators=[str(a) for a in nums],
                   direction_index_zero_based=0)
        path.write_text(json.dumps(out, indent=1)+'\n')


if __name__ == '__main__':
    main()
