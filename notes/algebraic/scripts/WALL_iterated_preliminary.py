"""Mixed-signature test of translation, duplication and both offset rows.
Python 3 and python-flint.  --search uses double arithmetic for seeds only.
"""
import cmath
import itertools
from math import prod
import random
import sys
from flint import acb, arb, ctx, acb_mat, fmpz_poly

centres = [0, 2, 4, -2, -4]
n = 11


def duplicate(t):
    return (t*t-1)**2/(4*t*(t*t+1))


def transform(x, a, depth):
    z = x/20+a
    v = 1
    for _ in range(depth):
        z2 = z*z
        v *= (z2-1)*(z2*z2+6*z2+1)/(4*z2*(z2+1)**2)
        z = duplicate(z)
    return z, v


def equation(y, T, signs, sqrt):
    h, hp = 0, 0
    for p, s, w in zip(centres, signs, [1, 1/8, 1/16, 1/32, T]):
        r = y-p
        u = sqrt(r*r+1)
        h += s*w*r/u
        hp += s*w/(u**3)
    return h, hp, s*r/u


def seed_y(T, signs, j):
    y = 0j if j < 9 else 2+1j+1j/(128*((2+1j)**2/((2+1j)**2+1)))
    if j == 10:
        y = y.conjugate()
    for _ in range(10):
        h, hp, v = equation(y, T, signs, cmath.sqrt)
        if abs(hp) < 1.e-14:
            raise ValueError
        y -= h/hp
    h, hp, v = equation(y, T, signs, cmath.sqrt)
    if abs(h) > 1.e-8 or (j > 8 and abs(y.imag) < 0.5):
        raise ValueError
    return y, -v/hp


def roots(iters, precise=False):
    base = [2*j for j in range(1, 10)]+[2j, -2j]
    if precise:
        base = list(map(acb, base))
    for i, v in enumerate(base):
        x = v
        for _ in range(iters):
            x = v+2/prod(x-u for j, u in enumerate(base) if i != j)
        yield x


def two_rows(y, z, dy, dz):
    # Derivatives in T and a. y varies with T and z with a.
    m0 = m1 = t0 = t1 = a0 = a1 = 0
    for i, (s, r, ds, dr) in enumerate(zip(y, z, dy, dz)):
        w = 1/prod(r-u for j, u in enumerate(z) if i != j)
        dw = -w*sum((dr-dz[j])/(r-u) for j, u in enumerate(z) if i != j)
        m0 += s*w
        m1 += s*r*w
        t0 += ds*w
        t1 += ds*r*w
        a0 += s*dw
        a1 += s*(r*dw+dr*w)
    return m0, m1, a0, a1, t0, t1


def search():
    rng = random.Random(101)
    x = list(roots(5))
    signs = [(1,)+v for v in itertools.product((-1, 1), repeat=4)]
    allowed = []
    for s in signs:
        try:
            seed_y(1/64, s, 9)
            allowed.append(s)
        except ValueError:
            pass
    for trial in range(4000):
        depth = 2
        row = rng.sample(signs, 9)+[rng.choice(allowed)]*2
        a, t = rng.uniform(0.15, 1.85), 1/64
        for _ in range(12):
            try:
                z, dz = zip(*(transform(v, a, depth) for v in x))
                y, dy = zip(*(seed_y(t, s, i) for i, s in enumerate(row)))
                u, v, p, q, r, s = (h.real for h in two_rows(y, z, dy, dz))
                det = p*s-q*r
                da, dt = (r*v-s*u)/det, (q*u-p*v)/det
                if abs(da)+abs(dt) < 1.e-11:
                    if min(abs(b-c) for b, c in itertools.combinations(y, 2)) > 1.e-5:
                        print(trial, depth, a, t, [signs.index(q) for q in row])
                        return
                    break
                a, t = a+da, t+dt
                if not (0.05 < a < 2 and 0.0001 < abs(t) < 0.2):
                    break
            except (ArithmeticError, ValueError):
                break
    raise RuntimeError('no seed')


def certified_roots():
    X = fmpz_poly([0, 1])
    f = (X**2+4)*prod(X-2*j for j in range(1, 10))-2
    assert f.degree() == n and f[0] % 4 == 2 and all(f[i] % 2 == 0 for i in range(n))
    radius = arb(10)**-220
    out = []
    for c in roots(60, True):
        c = c.mid()
        u = c+acb(arb(0, radius), arb(0, radius))
        # Fixed-derivative Newton map on a closed complex disk.
        err = (f(c)/f.derivative()(c)).abs_upper()
        lip = (1-f.derivative()(u)/f.derivative()(c)).abs_upper()
        assert err+lip*radius < radius
        out.append(u)
    assert all(not a.overlaps(b) for a, b in itertools.combinations(out, 2))
    assert all(u.imag.contains(0) for u in out[:9])
    assert out[-2].imag > 0 and out[-1].imag < 0
    return f, out


def signed_root(t):
    assert t.real > 0 or not t.imag.contains(0)
    return t.sqrt()


def system(x, box, rows, verify=False):
    a, t, *y = box
    z, dz = zip(*(transform(v, a, 2) for v in x))
    assert all(v.is_finite() for v in (*z, *dz))
    assert all(not b.overlaps(c) for b, c in itertools.combinations(z, 2))
    assert all(not b.overlaps(c) for b, c in itertools.combinations(y, 2))
    h, hp, ht = zip(*(equation(v, t, s, signed_root) for v, s in zip(y, rows)))
    assert all(not v.contains(0) for v in hp)
    m0, m1, a0, a1, t0, t1 = two_rows(y, z, [-v/w for v, w in zip(ht, hp)], dz)
    if verify:
        det = a0*t1-a1*t0
        assert not det.contains(0) and not t.contains(0)
        print('Two-row determinant', det.real.str(9))
        assert all(not (y[j]-p).contains(0) for j in range(n) for p in centres)
    w = [1/prod(r-u for j, u in enumerate(z) if i != j) for i, r in enumerate(z)]
    jac = [[a0, 0]+w, [a1, 0]+[s*q for s, q in zip(z, w)]]
    for j in range(n):
        jac.append([0, ht[j]]+[hp[j] if i == j else 0 for i in range(n)])
    return acb_mat([[v] for v in (m0, m1, *h)]), acb_mat(jac), z


def norm(matrix):
    return max(sum(x.abs_upper() for x in line).abs_upper() for line in matrix.tolist())


def support(slots):
    poly = [acb(1)]
    for s in slots:
        poly = [a-s*b for a, b in zip([acb(0)]+poly, poly+[acb(0)])]
    assert all(not c.contains(0) for c in poly)
    return list(range(len(poly)))


def prove():
    ctx.prec = 1024
    f, x = certified_roots()
    signs = [(1,)+v for v in itertools.product((-1, 1), repeat=4)]
    rows = [signs[i] for i in [1, 3, 0, 9, 5, 7, 10, 13, 4, 3, 3]]
    a, t = 1.5554812833111276, 0.017451468611744146
    center = [acb(a), acb(t)]+[acb(seed_y(t, s, i)[0]) for i, s in enumerate(rows)]
    for _ in range(7):
        vals, jac, _ = system(x, center, rows)
        step = jac.mid().solve(vals.mid())
        center = [(v-step[i, 0]).mid() for i, v in enumerate(center)]
    # Center invariant under conjugation with the last two marks exchanged.
    center = [acb(v.real) for v in center[:-2]]+[center[-2], center[-2].conjugate()]
    vals, jac, _ = system(x, center, rows)
    C = jac.mid().inv().mid()
    rho = arb(10)**-86
    box = [c+acb(arb(0, rho), arb(0, rho)) for c in center]
    _, full, z = system(x, box, rows, True)
    identity = acb_mat([[int(i == j) for j in range(n+2)] for i in range(n+2)])
    step, lip = norm(C*vals), norm(identity-C*full)
    assert step+rho*lip < rho
    print('Newton step', step.str(6), 'Lipschitz bound', lip.str(6))
    print('a, T', *(c.real.str(17) for c in box[:2]))
    y = box[2:]
    # The first two interpolation rows are zero at the fixed point.
    # The remaining coefficients, including the top one, are all nonzero.
    powers = lambda v: acb_mat([[s**i for i in range(n)] for s in v])
    col = lambda v: acb_mat([[s] for s in v])
    b = powers(z).solve(col(y))
    assert all(not b[i, 0].contains(0) for i in range(n-2))
    assert all(b[i, 0].contains(0) for i in range(n-2, n))
    # Inverse interpolation at the slope and at the preliminary generator.
    for slots in [y, z]:
        inv = powers(slots).solve(col(x))
        assert not inv[n-1, 0].contains(0)
    print('Input degrees', [i for i in range(n+1) if f[i]])
    print('Transformed and slope degrees', support(z), support(y))
    print('Interpolation degree', n-3, 'both inverse degrees', n-1)
    # Control. Moving by a translation z -> z+u changes the two rows
    # to M0 and M1+u M0. Thus its derivative vanishes at the solution.
    _, _, p, q, _, _ = two_rows(y, z, [0]*n, [1]*n)
    assert p.contains(0) and q.contains(0)
    print('Translation control consistent with an exactly singular direction.')


if __name__ == '__main__':
    search() if '--search' in sys.argv else prove()
