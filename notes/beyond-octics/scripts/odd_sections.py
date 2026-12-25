"""Finite section tests, Python 3 with NumPy and SymPy. Run with assertions.

Use the degree 13 homogeneous Macaulay matrix over F_p and multiplication
by the first/last projective coordinate in the 105-dimensional quotient.
All matrix steps are integer operations reduced modulo p.
"""
import itertools
import math
import numpy as np
import sympy as s
from odd_traces import seed, powers, triples, forms, macaulay, rref, support


def example(n):
    # Perturb the supported seed to leave the odd-trace locus.
    f = seed(n)
    f[-3] += 5
    f[-4] += 10
    f[-5] -= 5
    f[-6] += 7
    return f


def mons(d):
    return [(*v, i) for i in range(d+1) for v in triples(d-i)]


def equations(f, pad, p):
    n = len(f)-1
    ps = [t % p for t in powers(f, 28)]
    assert not pad or n == 11
    # Four coefficient directions. When padded, use x, x^2, x^3, 1
    # and the twelfth slot is minus the trace. Otherwise use x..x^4
    # and subtract the mean.
    for d in (3, 5, 7):
        g = {}
        for e in mons(d):
            if pad:
                c = ps[sum((i+1)*j for i, j in enumerate(e[:3]))]
                c -= math.prod(ps[(i+1) % 4]**j for i, j in enumerate(e))
            else:
                c = 0
                for a in itertools.product(*[range(j+1) for j in e]):
                    u = ps[sum((i+1)*j for i, j in enumerate(a))]
                    for i, j in enumerate(a):
                        u *= math.comb(e[i], j)*n**j*(-ps[i+1])**(e[i]-j)
                    c += u
            g[e] = c*(math.factorial(d)//math.prod(math.factorial(j) for j in e)) % p
        yield d, g


def multiplication(f, pad, p):
    # p <= 10007. Each pivot update has entries bounded by p^2,
    # and even the matrix-vector products below by 560*p^2.
    assert 12 < p <= 10007 and s.isprime(p)
    D = 13
    idx = {m: i for i, m in enumerate(mons(D))}
    rows = []
    for d, form in equations(f, pad, p):
        for a in mons(D-d):
            row = [0]*len(idx)
            for b, c in form.items():
                row[idx[tuple(i+j for i, j in zip(a, b))]] = c
            rows.append(row)
    a = np.array(rows, dtype=np.int64)
    piv, free = [], []
    for j in range(a.shape[1]):
        k = len(piv)
        candidates = np.flatnonzero(a[k:, j])
        if not len(candidates):
            free.append(j)
            continue
        i = k+int(candidates[0])
        a[[i, k]] = a[[k, i]]
        a[k, j:] = a[k, j:]*pow(int(a[k, j]), -1, p) % p
        sel = np.flatnonzero(a[k+1:, j])+k+1
        a[sel, j:] = (a[sel, j:]-a[sel, j, None]*a[k, j:]) % p
        piv.append(j)
    if len(free) != 105 or free[0] < len(triples(D)):
        return None
    # The first block consists of every monomial with last exponent 0.
    # Hence there is no solution at infinity, even over the algebraic closure.
    red = np.zeros((len(idx), len(free)), dtype=np.int64)
    red[free] = np.eye(len(free), dtype=np.int64)
    for k in reversed(range(len(piv))):
        j = piv[k]
        red[j] = (-a[k, j+1:] @ red[j+1:]) % p
    assert not np.any(a @ red % p)
    b = [v for v in idx if idx[v] in free]
    return red[[idx[(i+1, j, k, l-1)] for i, j, k, l in b]]


def charpoly(M, p):
    # Similarity to upper Hessenberg, then last column expansion.
    a = M.copy()
    n = len(a)
    for k in range(n-1):
        c = np.flatnonzero(a[k+1:, k])
        if not len(c):
            continue
        i, j = k+1, k+1+int(c[0])
        a[[i, j]] = a[[j, i]]
        a[:, [i, j]] = a[:, [j, i]]
        v = a[i+1:, k]*pow(int(a[i, k]), -1, p) % p
        a[i+1:] = (a[i+1:]-v[:, None]*a[i]) % p
        a[:, i] = (a[:, i]+a[:, i+1:] @ v) % p
    assert not np.any(np.tril(a, -2))
    pol = [np.array([1], dtype=np.int64)]
    for j in range(n):
        v = np.zeros(j+2, dtype=np.int64)
        v[1:] = pol[j]
        b = 1
        for i in range(j, -1, -1):
            v[:i+1] -= int(a[i, j])*b % p * pol[i]
            if i:
                b = b*int(a[i, i-1]) % p
        pol.append(v % p)
    return list(map(int, pol[-1][::-1]))


def cycles(poly, p):
    # Distinct-degree factorization. Reduce Frobenius iterates on
    # the remaining squarefree polynomial, removing smaller degrees.
    from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_quo, gf_sub
    ZZ = s.ZZ
    poly = [i % p for i in poly]
    dif = [(len(poly)-i-1)*v % p for i, v in enumerate(poly[:-1])]
    if gf_gcd(poly, dif, p, ZZ) != [1]:
        return []
    rem = poly
    u = X = [1, 0]
    answer = []
    for j in range(1, len(poly)):
        if len(rem)-1 < 2*j:
            if len(rem) > 1:
                answer.append(len(rem)-1)
            break
        u = gf_pow_mod(u, p, rem, p, ZZ)
        g = gf_gcd(rem, gf_sub(u, X, p, ZZ), p, ZZ)
        assert (len(g)-1) % j == 0
        answer += [j]*((len(g)-1)//j)
        rem = gf_quo(rem, g, p, ZZ)
    assert sum(answer) == len(poly)-1
    return answer


def orbit_sizes(c):
    possible = {0}
    for j in c:
        possible |= {x+j for x in possible}
    return possible


def positive_examples():
    # Irreducible input, an (n-1)-cycle, and a transposition after
    # powering by the lcm of the odd cycles imply the full S_n.
    g = seed(12)
    assert sum(g) == 2
    g[-1] -= 2
    assert support(g) == [12, 10, 8, 6, 4, 3, 2, 1, 0]
    d = [1]
    for c in g[1:-1]:
        d.append(c+d[-1])
    assert d[-1] != 0 and -d[-1] == g[-1]
    for f, tests in [
        (seed(11), {29: [11], 19: [1, 10], 17: [1, 1, 2, 7]}),
        (seed(12), {23: [12], 59: [1, 11], 19: [1, 2, 9]}),
        (d, {37: [11], 19: [1, 10], 79: [1, 1, 2, 7]})
    ]:
        assert s.Poly.from_list(f, s.Symbol("X")).count_roots(-s.oo, s.oo) == len(f)-1
        assert all(s.isprime(p) and cycles(f, p) == c for p, c in tests.items())
        print("totally real S_n", f, tests, flush=True)
    p = 1000003
    assert s.isprime(p)
    inverse = [v*pow(d[-1], -1, p) % p for v in reversed(d)]
    assert len(rref(macaulay(forms(inverse), 13), p)[1]) == 105
    print("padded inverse succeeds with support", support(g), "centered cubic rank 105", flush=True)


def check(n, pad, expected):
    f = example(n)
    z = s.Symbol("z")
    assert s.Poly.from_list(f, z).count_roots(-s.oo, s.oo) == n
    print("n", n, "padded", pad, "f", f, flush=True)
    input_tests = {11: {23: [11], 37: [1, 10], 17: [2, 9]},
                   12: {43: [12], 109: [1, 11], 19: [1, 1, 2, 3, 5]}}[n]
    for p, c in input_tests.items():
        assert s.isprime(p) and cycles(f, p) == c
    print("totally real, S_n input", input_tests, flush=True)
    possible = set(range(106))
    prime_cycle = False
    odd = False
    for p, wanted in expected.items():
        assert cycles(f, p)
        m = multiplication(f, pad, p)
        assert m is not None
        h = charpoly(m, p)
        # Independent exact characteristic polynomial check.
        assert h == [int(v) % p for v in s.Matrix(m.tolist()).charpoly().all_coeffs()]
        c = cycles(h, p)
        assert c == wanted
        print(p, c, flush=True)
        possible &= orbit_sizes(c)
        prime_cycle |= any(52 < i <= 102 and s.isprime(i) for i in c)
        odd |= (105-len(c)) % 2 == 1
    assert prime_cycle and odd and possible == {0, 105}
    print("transitive, prime cycle, odd permutation -> S105", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    positive_examples()
    check(11, False, {1013: [1, 6, 98], 1039: [2, 11, 25, 67]})
    check(11, True, {1009: [1, 1, 12, 91], 1013: [3, 17, 22, 63],
                     1069: [1, 4, 7, 15, 19, 59]})
    check(12, False, {1019: [3, 33, 69], 1033: [1, 20, 23, 61]})
