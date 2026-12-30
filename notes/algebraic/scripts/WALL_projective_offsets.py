"""Exact checks for Wall-Projective-Offsets.md. Python 3, numpy and python-flint."""
from itertools import combinations_with_replacement, product
from math import comb, prod
import numpy as np
from flint import nmod_poly, nmod_mat


P = 786433
assert all(P % d for d in range(2, 888))
G = next(g for g in range(2, 100) if pow(g, (P-1)//2, P) != 1
         and pow(g, (P-1)//3, P) != 1)
X = nmod_poly([0, 1], P)
I = pow(G, (P-1)//4, P)
CENTRES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
RADII = [7, 2, 11, 6, 5, 17, 4, 13, 19, 3, 8]
WEIGHTS = [2**j for j in range(11)]


def field_table():
    # z^2 = G models F_(p^2). Store u+v*z as (u,v).
    roots = np.empty((P, 2), dtype=np.int64)
    j = np.arange((P+1)//2, dtype=np.int64)
    roots[j*j % P] = np.stack((j, 0*j), -1)
    roots[G*j*j % P] = np.stack((0*j, j), -1)
    a, b = roots.T
    assert np.all((a*a+G*b*b) % P == np.arange(P)) and not np.any(a*b)
    inv = np.zeros(P, dtype=np.int64)
    for i in range(1, P):
        inv[i] = pow(i, -1, P)
    return roots, inv


def mul(a, b):
    u, v = a[..., 0], a[..., 1]
    r, s = b[..., 0], b[..., 1]
    return np.stack(((u*r+G*v*s) % P, (u*s+v*r) % P), -1)


def sign_norm(values, k):
    # Products, and their derivatives at every leaf, including zero leaves.
    levels = [values]
    for _ in range(k-1):
        a = levels[-1]
        levels.append(mul(a[:, ::2], a[:, 1::2]))
    d = np.zeros_like(levels[-1])
    d[..., 0] = 1
    for a in reversed(levels[:-1]):
        d = mul(np.repeat(d, 2, axis=1), a[:, np.arange(a.shape[1]) ^ 1])
    return levels[-1][:, 0], d


def interpolate(samples, omega, scale, n):
    # Inverse number-theoretic transform, row-wise. No floating point.
    m = samples.shape[-1]
    assert pow(omega, m//2, P) == P-1
    order = [int(format(i, '0%db' % (m.bit_length()-1))[::-1], 2) for i in range(m)]
    a = samples[:, order].copy()
    for e in range(1, m.bit_length()):
        step = 2**e
        u = a.reshape(-1, step)
        l, r = np.split(u, 2, axis=1)
        w = np.array([pow(omega, -j*(m//step), P) for j in range(step//2)])
        b = r*w % P
        r[:] = (l-b) % P
        l[:] = (l+b) % P
    a = a*pow(m, -1, P) % P
    a = a*np.array([pow(scale, -j, P) for j in range(m)]) % P
    assert not np.any(a[:, n+1:])
    return [nmod_poly(row.tolist(), P) for row in a]


def norm_data(centres, radii, weights, tables):
    roots, inv = tables
    k = len(centres)
    n = k*2**(k-1)
    m = 1 << n.bit_length()
    omega = pow(G, (P-1)//m, P)
    bad = [(a+i*b) % P for a, b in zip(centres, radii) for i in [I, -I]]
    assert len(set(bad)) == 2*k
    scale = next(c for c in range(1, P)
                 if all(pow(c, m, P) != pow(t, m, P) for t in bad))
    points = np.array([scale*pow(omega, i, P) % P for i in range(m)], dtype=np.int64)
    signs = np.array([[1, *s] for s in product([1, -1], repeat=k-1)], dtype=np.int64)
    out = []
    # Operations below have intermediates bounded by (G+1)*P^2 or 1024*P.
    assert (G+1)*P**2 < 2**63
    for x in np.array_split(points, max(1, m//256)):
        r = (x[:, None]-centres) % P
        q = (r*r+np.array(radii)**2) % P
        assert np.all(q)
        terms = roots[inv[q]]*r[..., None] % P
        a = terms*np.array(weights)[None, :, None] % P
        clear = np.ones(len(x), dtype=np.int64)
        for j in range(k):
            clear = clear*q[:, j] % P
        for _ in range(k-2):
            clear = clear*clear % P
        value, d = sign_norm(np.einsum('ij,bjs->bis', signs, a) % P, k)
        grad = mul(np.einsum('bis,ij->bjs', d, signs) % P, terms)
        vals = np.concatenate((value[:, None, :], grad), axis=1)
        assert not np.any(vals[..., 1])
        out.append(vals[..., 0]*clear[:, None] % P)
    return interpolate(np.concatenate(out).T, omega, scale, n)


def inverse(a, f):
    g, b, _ = a.xgcd(f)
    assert g == 1
    return b % f


def rows(vecs, f):
    return nmod_mat([[int(v[i]) for i in range(f.degree())] for v in vecs], P)


def basis(vecs, f):
    a, d = rows(vecs, f).rref()
    return [nmod_poly([int(v) for v in row], P) for row in a.tolist()[:d]]


def kernel(vecs, f):
    a, d = rows(vecs, f).transpose().nullspace()
    return [[int(a[i, j]) for i in range(len(vecs))] for j in range(d)]


def shifts(vecs, d, f):
    return [X**j*v % f for v in vecs for j in range(d+1)]


def make_case(centres, radii, weights, tables, ranks=True):
    k = len(weights)
    f, *grad = norm_data(centres, radii, weights, tables)
    assert f.degree() == k*2**(k-1) and f.gcd(f.derivative()) == 1
    r = [X-p for p in centres]
    q = [t**2+b*b for t, b in zip(r, radii)]
    assert prod(r+q).gcd(f) == 1
    # Weight derivatives supply a COMMON unit times z_i, no roots needed.
    z = [g*inverse(t*u, f) % f for g, t, u in zip(grad, r, q)]
    c = z[0]**2*q[0]**3 % f
    assert c.gcd(f) == 1 and all(v*v*u**3 % f == c for v, u in zip(z, q))
    h = [t*u*v % f for t, u, v in zip(r, q, z)]
    assert sum(a*w for a, w in zip(weights, h)) % f == 0
    t = basis(z+shifts(z, 1, f)+h, f)
    assert len(t) == 3*k-1
    if ranks:
        l = rows(shifts(z, 6, f), f).rank()
        b = rows(shifts([u*v % f for u, v in combinations_with_replacement(z, 2)], 6, f), f).rank()
        print('k, degree, ranks:', k, f.degree(), l, b, flush=True)
        assert (l, b) == (7*k-4, 7*comb(k, 2)+2*k+1)
    return f, t


def det_poly(matrix, degree):
    out, basis_poly = X*0, X**0
    for i in range(degree+1):
        out += basis_poly*int((matrix(i).det()-out(i))/basis_poly(i))
        basis_poly *= X-i
    return out


def recover(f, tangent):
    """No labelled derivatives, metrics, signs or weights. Work over F_p."""
    k = (len(tangent)+1)//3
    rel = kernel([X*v % f for v in tangent]+tangent, f)
    v = [sum(c*t for c, t in zip(row, tangent)) for row in rel]
    assert len(v) == k
    single, = kernel(shifts(v, 3, f), f)
    ell = [nmod_poly(single[4*i:4*i+4], P) for i in range(k)]
    pairs = list(combinations_with_replacement(range(k), 2))
    ker = kernel(shifts([v[i]*v[j] % f for i, j in pairs], 6, f), f)
    assert len(ker) == 5*k-1

    def border(row, s):
        mat = nmod_mat(k+1, k+1, P)
        for h, (i, j) in enumerate(pairs):
            val = nmod_poly(row[7*h:7*h+7], P)(s)
            mat[i, j] = mat[j, i] = (1+(i == j))*int(val)
        for i, a in enumerate(ell):
            mat[i, k] = mat[k, i] = a(s)
        return mat

    g = X*0
    for seed in range(2, 12):
        row = [sum(a*pow(seed, i, P) for i, a in enumerate(col)) % P for col in zip(*ker)]
        g = g.gcd(det_poly(lambda s: border(row, s), 6*k))
        if g.degree() == 4*k:
            break
    roots = g.roots()
    assert g.degree() == 4*k and len(roots) == 2*k and all(e == 2 for _, e in roots)
    axes = {}
    for s, _ in roots:
        # Intersect the conditions M(s)u in span(ell(s)), ell(s)^t u=0.
        l = [int(e(s)) for e in ell]
        j = next(i for i, a in enumerate(l) if a)
        eq = [l]
        for row in ker:
            m = border(row, s)
            eq += [[int(l[j]*m[h, i]-l[h]*m[j, i]) for i in range(k)]
                   for h in range(k) if h != j]
        u, dim = nmod_mat(eq, P).nullspace()
        assert dim == 1
        a = next(u[i, 0] for i in range(k) if u[i, 0])
        axis = tuple(int(u[i, 0]/a) for i in range(k))
        axes.setdefault(axis, []).append(int(s))
    assert len(axes) == k and all(len(pair) == 2 for pair in axes.values())
    dual = nmod_mat(list(axes), P).inv()
    result = {}
    for i, (axis, (s, t)) in enumerate(axes.items()):
        q = (X-s)*(X-t)
        p = int(-q[1]/2)
        b = int(q[0]-p*p)
        w = sum(int(dual[j, i])*v[j] for j in range(k))
        a = sum(c*d for c, d in zip(axis, ell))
        assert a == int(a[3])*(X-p)*q
        result[p] = b, (a[3]**2*w**2*q**3) % f
    ref = result[min(result)][1]
    ratios = {}
    for p, (b, val) in result.items():
        q = val*inverse(ref, f) % f
        assert q.degree() == 0
        ratios[p] = b, int(q[0])
    return ratios


if __name__ == '__main__':
    tables = field_table()
    for k in range(6, 11):
        f, t = make_case(CENTRES[:k], RADII[:k], WEIGHTS[:k], tables)
        if k == 6:
            settings = recover(f, t)
            print('Recovered from f and tangent:', settings, flush=True)
            assert settings == {c: (r*r, w*w) for c, r, w in
                                zip(CENTRES[:k], RADII[:k], WEIGHTS[:k])}
            # Differentiate f = kept * lost and reduce modulo kept.
            lost, = [a for a, e in f.factor()[1] if a.degree() == 73]
            kept, rem = divmod(f, lost)
            assert not rem and kept.degree() == 119
            multiplier = inverse(lost, kept)
            restricted = basis([v*multiplier % kept for v in t], kept)
            assert len(restricted) == len(t)
            short = recover(kept, restricted)
            assert short == settings
            print('Recovered after deleting 73 roots, degree', kept.degree(), flush=True)
