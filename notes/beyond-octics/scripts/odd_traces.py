"""Exact tests for Odd-traces-11-12.md. Python 3, standard library."""
from fractions import Fraction as F
from math import comb, isqrt
from itertools import product


def triples(d):
    return [(i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)]


def powers(coeffs, stop):
    # Coefficients of monic f in descending order starting with 1.
    n = len(coeffs)-1
    p = [n]
    for j in range(1, stop+1):
        p.append(-sum(coeffs[k]*p[j-k] for k in range(1, min(n, j-1)+1))
                 - (j*coeffs[j] if j <= n else 0))
    return p


def choose3(k, a, b, c):
    return comb(k, a)*comb(k-a, b)


def forms(coeffs):
    p = powers(coeffs, 21)
    n = p[0]
    # y = a*(nx-p1) + b*(nx^2-p2) + c*(nx^3-p3)
    forms = []
    for d in (3, 5, 7):
        h = {}
        for e in triples(d):
            val = 0
            for i in product(*[range(m+1) for m in e]):
                u = p[sum((r+1)*j for r, j in enumerate(i))]
                for r, (m, j) in enumerate(zip(e, i)):
                    u *= comb(m, j)*n**j*(-p[r+1])**(m-j)
                val += u
            h[e] = val*choose3(d, *e)
        forms.append(h)
    return forms


def macaulay(hs, D):
    mons = triples(D)
    rows = []
    for d, h in zip((3, 5, 7), hs):
        for m in triples(D-d):
            rows.append([h.get(tuple(u-v for u, v in zip(e, m)), 0) for e in mons])
    return rows


def rref(rows, p=0):
    a = [[v % p if p else F(v) for v in row] for row in rows]
    pivots = []
    for j in range(len(a[0])):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        base = a[k][j]
        if p:
            inv = pow(base, -1, p)
            a[k] = [x*inv % p for x in a[k]]
        else:
            a[k] = [x/base for x in a[k]]
        for l in range(len(a)):
            if l == k or a[l][j] == 0:
                continue
            t = a[l][j]
            a[l] = [(x-t*y) % p if p else x-t*y for x, y in zip(a[l], a[k])]
        pivots.append(j)
    return a, pivots


def seed(n):
    # Product of (X^2-j^2) with a small supported perturbation.
    f = [1]
    for j in range(1, 1+n//2):
        f = [x-j*j*y for x, y in zip(f+[0, 0], [0, 0]+f)]
    if n == 11:
        f.append(0)
        f[-3] += 1
        f[-1] += 1
    else:
        f[-4] += 1
        f[-2] += 1
    return f


def polynomial(roots):
    f = [1]
    for x in roots:
        f = [a-x*b for a, b in zip(f+[0], [0]+f)]
    return f


def evaluate(f, x):
    a = 0
    for b in f:
        a = a*x+b
    return a


def support(f):
    return [len(f)-1-i for i, a in enumerate(f) if a]


def recover(f, p):
    h = forms(f)
    D = 13
    rows = macaulay(h, D)
    a, pivots = rref(rows, p)
    assert len(pivots) == 104 and len(rows[0]) == 105
    v = [1]*105
    free, = set(range(105))-set(pivots)
    for i, j in enumerate(pivots):
        v[j] = -a[i][free] % p
    assert all(sum(x*y for x, y in zip(row, v)) % p == 0 for row in rows)
    values = dict(zip(triples(D), v))
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    axis = next(e for e in axes if values[tuple(D*i for i in e)])
    z = [values[tuple((D-1)*i+j for i, j in zip(axis, e))] for e in axes]
    scale = pow(z[axes.index(axis)], -1, p)
    z = [x*scale % p for x in z]
    for g in h:
        assert sum(t*z[0]**i*z[1]**j*z[2]**k for (i, j, k), t in g.items()) % p == 0
    return z


def degree_check(n):
    f = seed(n)
    print("seed", f)
    mids = [F(-11+2*i, 2) for i in range(12)] if n == 11 else [
        F(i, 2) for i in range(-13, 14, 2) if abs(i) != 1] + [F(0)]
    mids.sort()
    assert len(mids) == n+1
    assert all(evaluate(f, x)*evaluate(f, y) < 0 for x, y in zip(mids, mids[1:]))
    h = forms(f)
    assert all(g[d, 0, 0] == 0 for d, g in zip((3, 5, 7), h))
    p = 1000003
    assert all(p % i for i in range(2, isqrt(p)+1))
    assert recover(f, p) == [1, 0, 0]
    assert support(f + [0]*(12-n)) == [12, 10, 8, 6, 4, 3, 2, 1]+([0] if n == 12 else [])
    print("totally real, rank 104 mod", p, "padded support", support(f+[0]*(12-n)))

    # Two distinct points u,v with u^3-3u=v^3-3v from the line of
    # slope m through (1,1) on u^2+uv+v^2=3. Use u and -v.
    roots = [F(0)] if n == 11 else []
    for m in range(4, 4+n//2):
        d = F(-3*(1+m), 1+m+m*m)
        roots.extend([1+d, -1-m*d])
    assert len(set(roots)) == n
    g = polynomial(roots)
    assert g[1] != 0
    reduced = [int(t.numerator)*pow(t.denominator, -1, p) % p for t in g]
    z = recover(reduced, p)
    assert z == [1, 0, pow(-3, -1, p)]
    changed = polynomial([x**3-3*x for x in roots])
    assert len({x**3-3*x for x in roots}) == n
    assert support(changed+[0]*(12-n)) == list(range(12, 1 if n == 11 else -1, -2))
    print("hidden cubic [-3:0:1] recovered, support", support(changed+[0]*(12-n)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for n in (11, 12):
        degree_check(n)
