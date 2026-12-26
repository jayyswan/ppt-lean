"""Exact modular checks for Sextic-offset-inverse.md. Python + python-flint."""
from itertools import combinations, combinations_with_replacement
from math import comb, prod

from flint import nmod_mat, nmod_poly


def inverse(a, f):
    g, b, _ = a.xgcd(f)
    assert g == 1
    return b % f


def shift_poly(h, num, den):
    """Return den^(deg h / 2) h(Y+sqrt(num/den)) split as A + sqrt(num/den) B.
    Start the recurrence with the exceptional linear case by hand.
    """
    d = len(h)-1
    a, b = [], []
    powers = [num**j * den**(d//2-j) for j in range(d//2+1)]
    for i in range(d+1):
        for parity, out in enumerate([a, b]):
            out.append(sum((comb(j, i)*h[j]*powers[(j-i)//2]
                            for j in range(i+parity, d+1, 2)), den*0))
    return a, b


def square(h):
    return [sum(h[i]*h[j-i] for i in range(max(0, j-len(h)+1), min(j+1, len(h))))
            for j in range(2*len(h)-1)]


def polynomial_and_radicals(x, c, r, D, weights):
    f, roots = None, []
    for last in range(len(D)):
        order = [j for j in range(len(D)) if j != last]
        i = order[0]
        h = [-(weights[i]*r[i])**2, x*0, D[i]]
        for i in order[1:]:
            num = (weights[i]*r[i])**2
            a, b = shift_poly(h, num, D[i])
            h = [u - num*(v//D[i]) for u, v in zip(square(a), square(b))]
        i = last
        num = (weights[i]*r[i])**2
        a, b = shift_poly(h, num, D[i])
        u, v = (sum(t*(x-c)**j for j, t in enumerate(L)) for L in [a, b])
        g = u*u-num*(v*v//D[i])
        if f is None:
            f = g
            assert f.gcd(f.derivative()) == 1
        assert f == g
        # u + v a_i r_i / sqrt(D_i) vanishes on the selected sheet.
        w = -u*inverse(v*weights[i]*r[i], f) % f
        assert w*w*D[i] % f == 1
        roots.append(w)
    assert (x-c+sum(a*t*w for a, t, w in zip(weights, r, roots))) % f == 0
    return f, roots


def rows(cols, f):
    n, p = f.degree(), f.modulus()
    return nmod_mat([[int(v[i]) for i in range(n)] for v in cols], p)


def shifts(cols, bound, f):
    x = nmod_poly([0, 1], f.modulus())
    return [v*x**j % f for v in cols for j in range(bound+1)]


def example(m, p, k):
    x = nmod_poly([0, 1], p)
    q = x**m + sum((i+1)*x**i for i in range(1, m))
    c = 13
    centers = [2, 3, 5, 7, 11][:k]
    heights = [7, 5, 4, 6, 3][:k]
    weights = [3, -2, 5, 8, -7][:k]
    r = [q-t for t in centers]
    D = [u*u+b for u, b in zip(r, heights)]
    B = prod(D)
    assert B.gcd(B.derivative()) == 1
    f, w = polynomial_and_radicals(x, c, r, D, weights)
    assert f.degree() == (m*k+1)*2**k and f.gcd(B) == 1
    z = [v**3 % f for v in w]
    one = x**0
    cols1 = [one]+shifts(z, 8*m-1, f)
    cols2 = ([one, x]+shifts([v*v % f for v in z], 6*m-1, f)
             + shifts([v*t % f for v, t in combinations(z, 2)], 6*m, f))
    ranks = [rows(C, f).rank() for C in (cols1, cols2)]
    print('mod', p, 'm,k,N', m, k, f.degree(), 'ranks', ranks,
          'out of', len(cols1), len(cols2), flush=True)
    assert ranks == [len(cols1), len(cols2)]
    Z = sum(a*b*v for a, b, v in zip(weights, heights, z))
    U = f.derivative()*inverse(1+q.derivative()*Z, f) % f
    tangent = [one] + z + [t*v for t, v in zip(r, z)] + [t*w0 for t,w0 in zip(r, w)]
    tangent += [x**j*Z for j in range(1, m)]
    tangent = [U*v % f for v in tangent]
    mat, rank = rows(tangent, f).rref()
    assert rank == len(tangent) == 3*k+m
    return f, [nmod_poly([int(v) for v in row], p) for row in mat.tolist()]


def kernel(cols, f):
    v, d = rows(cols, f).transpose().nullspace()
    return [[int(v[i, j]) for i in range(len(cols))] for j in range(d)]


def basis(cols, f):
    red, rank = rows(cols, f).rref()
    return [nmod_poly([int(x) for x in row], f.modulus())
            for row in red.tolist()[:rank]]


def recover(f, tangent, m, k):
    """Input monic norm and unlabelled tangent basis. No parameters/witnesses."""
    p = f.modulus()
    x = nmod_poly([0, 1], p)
    span = basis(shifts(tangent, 2*m-1, f), f)
    rel = kernel([v*x**(5*m-1) % f for v in tangent]+span, f)
    W = [sum(a*v for a, v in zip(row, tangent)) for row in rel]
    assert len(W) == k
    pairs = list(combinations_with_replacement(range(k), 2))
    ker = kernel(shifts([u*v % f for u, v in combinations_with_replacement(W, 2)],
                        6*m, f), f)
    assert len(ker) == k-1

    def matrix(row, j):
        M = nmod_mat(k, k, p)
        for i, (a, b) in enumerate(pairs):
            M[a,b] = M[b,a] = (1+(a == b))*row[i*(6*m+1)+j]
        return M

    for t in range(1, k*k+2):
        row = [sum(v*t**j for j, v in enumerate(col)) % p for col in zip(*ker)]
        M = matrix(row, 6*m)
        if M.det():
            break
    assert M.det()
    A = matrix(row, 5*m)*M.inv()
    roots = A.charpoly().roots()
    assert len(roots) == k and all(e == 1 for _, e in roots)
    columns = []
    for ev, _ in roots:
        v, dim = (A-nmod_mat([[int(ev)*(a == b) for a in range(k)]
                              for b in range(k)], p)).nullspace()
        assert dim == 1
        columns.append([int(v[i,0]) for i in range(k)])
    d = [sum(a*v for a, v in zip(col, W)) for col in columns]
    dual = nmod_mat(columns, p).transpose().inv()
    mats = [dual*matrix(row, j)*dual.transpose() for j in range(6*m+1)]
    D = []
    for i in range(k):
        cube = nmod_poly([int(t[i,i]/mats[-1][i,i]) for t in mats], p)
        unit, factors = cube.factor()
        assert unit == 1 and all(e == 3 for _,e in factors)
        D.append(prod(g for g,e in factors))
    delta = D[1]-D[0]
    q = (delta-int(delta[0]))*pow(int(delta[m]), -1, p)
    assert q.degree() == m
    centers = [int((q*q-Di)[m])*pow(2,-1,p) % p for Di in D]
    r = [q-h for h in centers]
    b = [int(Di[0]-t[0]**2) for Di, t in zip(D, r)]
    assert D == [t*t+j for t,j in zip(r,b)]
    C = [v*v*Di**3 % f for v,Di in zip(d,D)]
    pivot = next(i for i in range(f.degree()) if C[0][i])
    scalars = [int(h[pivot]/C[0][pivot]) for h in C]
    assert all(h == a*C[0] for a,h in zip(scalars,C))
    V = [v*t*Di % f for v, t, Di in zip(d,r,D)]
    lin = kernel([C[0]*x**j % f for j in range(3)]
                 + [V[i]*V[j] % f for i,j in pairs], f)
    assert len(lin) == 1 and lin[0][2]
    lin = [a*pow(lin[0][2],-1,p) % p for a in lin[0]]
    c = -lin[1]*pow(2,-1,p) % p
    assert c*c % p == lin[0]
    weights2 = [-scalars[i]*lin[3+pairs.index((i,i))] % p for i in range(k)]
    return q, c, sorted(zip(centers, b, weights2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for p in [1000003, 1000033]:
        for k in (4,5):
            for m in range(1, 6):
                f, T = example(m, p, k)
                if m == 5 or (p == 1000003 and k == 4):
                    q, c, data = recover(f, T, m, k)
                    assert q == nmod_poly([0]+list(range(2,m+1))+[1],p)
                    assert c == 13 and data == [(2,7,9),(3,5,4),(5,4,25),
                                                (7,6,64),(11,3,49)][:k]
                    print('decoded', q, c, data, flush=True)
