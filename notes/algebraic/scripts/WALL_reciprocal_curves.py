"""Exact projective and geometric checks for Wall-Reciprocal-Sections.md.

Run in the scripts directory with Python 3.10+, SymPy and python-flint.
No point search. The rank checks certify smoothness over the algebraic closure.
"""
from functools import lru_cache
from itertools import combinations
import sympy as sp
from flint import nmod_poly, nmod_mat
from WALL_reciprocal_sections import norm_polynomial, magnitude_bounds, Q


@lru_cache(None)
def monomials(count, degree):
    if degree < 0:
        return ()
    if count == 1:
        return ((degree,),)
    return tuple((i,) + rest for i in range(degree+1)
                 for rest in monomials(count-1, degree-i))


def smooth_certificate(k, p, degree):
    m = k+1
    t = [6**(2*i) % p for i in range(k)]
    assert sp.isprime(p) and len(set(t)) == k
    a = [6**(k+i) % p for i in range(k)] + [1]
    w = sp.symbols(f'w0:{m}')
    # w_i^2 = X + t_i V + t_i^2 Z, w_k^2=Z. Eliminate X,V.
    squares = {}
    quadrics = []
    for i in range(2,k):
        d = (t[i]-t[0])*pow(t[1]-t[0],-1,p) % p
        squares[i] = {0:(1-d) % p, 1:d, k:(t[i]-t[0])*(t[i]-t[1]) % p}
        quadrics.append(w[i]**2-sum(c*w[j]**2 for j,c in squares[i].items()))
    section = sum(a[i]*sp.prod(w[j] for j in range(m) if j != i)
                  for i in range(m))
    jac = sp.Matrix(quadrics+[section]).jacobian(w)
    # Use every maximal minor of the complete intersection Jacobian.
    equations = [section]
    for cols in combinations(range(m), m-2):
        equations.append(jac[:,list(cols)].det(method="domain-ge"))
    def normal_basis(h):
        return [v for v in monomials(m,h) if all(v[i] < 2 for i in squares)]

    @lru_cache(None)
    def reduce_monomial(v):
        for i, values in squares.items():
            if v[i] < 2:
                continue
            coeffs = {}
            for j, scalar in values.items():
                u = list(v)
                u[i] -= 2
                u[j] += 2
                for target, scale in reduce_monomial(tuple(u)):
                    coeffs[target] = (coeffs.get(target,0) + scalar*scale) % p
            return tuple(coeffs.items())
        return ((v,1),)

    basis = normal_basis(degree)
    index = {v:i for i,v in enumerate(basis)}
    rows = []
    for equation in equations:
        f = sp.Poly(equation,*w,modulus=p)
        if f.is_zero:
            continue
        terms = [(v,int(c)) for v,c in f.terms()]
        assert f.is_homogeneous
        for mon in normal_basis(degree-f.total_degree()):
            row = [0]*len(index)
            for power, c in terms:
                for target, scale in reduce_monomial(tuple(x+y for x,y in zip(power,mon))):
                    r = index[target]
                    row[r] = (row[r] + c*scale) % p
            if any(row):
                rows.append(row)
    rank = nmod_mat(rows,p).rank()
    print(f"m={m}, mod {p}, degree {degree}: rank {rank}, {len(rows)} by {len(index)}")
    assert rank == len(index)


def partition(f,p):
    g = nmod_poly([int(x)%p for x in reversed(f.all_coeffs())],p)
    assert g.degree() == f.degree()
    fac = g.factor()[1]
    assert all(e == 1 for h,e in fac)
    return sorted(h.degree() for h,e in fac)


def geometry_certificate(k, primes, v, other):
    N = k*2**(k-1)
    t = [6**(2*i) for i in range(k)]
    a = [6**(k+i) for i in range(k)]
    b = [x*x for x in t]
    f = norm_polynomial(b,a,1)
    assert f.degree() == N and f.LC() == 1
    expected = [[N],[1,N-1],[1,2,N-3]]
    assert [partition(f,p) for p in primes] == expected
    for j,x in enumerate(b+[(2*sum(a))**2]):
        bounds = [magnitude_bounds(Q(u*u,x+y)) for u,y in zip(a,b)] + [(1,1)]
        assert bounds[j][0] > sum(h for i,(_,h) in enumerate(bounds) if i != j)
    f1 = norm_polynomial([x*x+v*x for x in t],a,1)
    assert partition(f1,primes[0]) == other and len(other)%2 == 0
    print(f"S_{N}: {primes} at 0. At {v} mod {primes[0]}: {other}. All {N} sheets real at 0.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    geometry_certificate(4,[79,23,19],2,[1,3,4,24])
    geometry_certificate(5,[1153,53,173],3,[4,10,29,37])
    smooth_certificate(4,79,12)
    smooth_certificate(5,1153,16)
