"""Exact controls for Wall-Adaptive-Cosine-Pairs (python-flint).

pair_column(f,h,e) tests (3) in the disjoint fields defined by monic f,h.
e is a supplied class, not a routine for enumerating the class group.
The S-unit inversion takes a supplied solution, not a lattice search.
"""
from itertools import product
from math import gcd
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat, nmod_poly

X = Poly([0, 1])


def identity(n):
    return Mat(n, n, [int(i == j) for i in range(n) for j in range(n)])


def companion(f):
    n = f.degree()
    assert n > 0 and f[n] == 1
    return Mat(n, n, [-f[i] if j == n-1 else int(i == j+1)
                      for i in range(n) for j in range(n)])


def tensor(a, b):
    r, s = a.nrows(), b.nrows()
    return Mat(r*s, r*s, [a[i, j]*b[k, l] for i in range(r) for k in range(s)
                          for j in range(r) for l in range(s)])


def evaluate(f, a):
    n = a.nrows()
    unit, out = identity(n), Mat(n, n)
    for c in reversed(f.coeffs()):
        out = a*out + unit*c
    return out


def primitive_root_square(t, a, b):
    """Extract an exact square root in Q[a,b] or return None.

    The columns are multiplication matrices, with 1 first in the basis.
    Make t*s^2 primitive by trying s=1+j*(a+k*b) for a separating k.
    """
    n = t.nrows()
    unit = identity(n)
    if t == Mat(n, n):
        return t
    assert t.det()
    u = t
    s = unit
    if u.minpoly().degree() < n:
        k = 1
        while (a + b*k).minpoly().degree() < n:
            k += 1
        theta = a + b*k
        for j in range(1, n*(n-1)+2):
            s = unit + theta*j
            u = t*s*s
            if u.minpoly().degree() == n:
                break
        else:
            raise AssertionError("no separating multiplier")
    p = u.charpoly()
    factors = p(X**2).factor()[1]
    if len(factors) == 1:
        return None
    assert len(factors) == 2 and all(g.degree() == n and e == 1 for g, e in factors)
    f = factors[0][0].coeffs()
    even, odd = Poly(f[::2]), Poly(f[1::2])
    root = -(s*evaluate(odd, u)).solve(evaluate(even, u))
    assert root*root == t
    return root


def pair_column(f, h, e):
    """Return W in the basis a^i b^j (j runs fastest), and a trace weight.

    Output W is a list of n polynomials in b, the weight a single
    polynomial in b. Returns None on the wrong twist or a nonsquare.
    Requires irreducible disjoint presentations, n odd and m>n.
    """
    n, m = f.degree(), h.degree()
    assert n % 2 and m > n
    a = tensor(companion(f), identity(m))
    b = tensor(identity(n), companion(h))
    t = (-evaluate(f, b)*evaluate(e, a)).solve(a-b)
    root = primitive_root_square(t, a, b)
    if root is None:
        return None
    # Tr_{KF/K}(q(b)/w)=0 is a rational system in m unknowns.
    # Each (i,0) block of multiplication by q/w contributes its trace.
    col = root.inv()
    eq = Mat(n, m)
    for j in range(m):
        for i in range(n):
            eq[i, j] = sum(col[i*m+k, k] for k in range(m))
        col = col*b
    red, rank = eq.rref()
    pivots = [next(j for j in range(m) if red[i, j]) for i in range(rank)]
    j = next(k for k in range(m) if k not in pivots)
    q = [Q(0)] * m
    q[j] = Q(1)
    for i, k in enumerate(pivots):
        q[k] = -red[i, j]
    assert eq*Mat(m, 1, q) == Mat(n, 1)
    return [Poly([root[i*m+k, 0] for k in range(m)]) for i in range(n)], Poly(q)


def cheb(m):
    a, b = Poly([2]), X
    for _ in range(m):
        a, b = b, X*b-a
    return a


def support(f):
    return [j for j, c in enumerate(f.coeffs()) if c]


def check_pair():
    # y has three positive conjugates. Take a=1/y and e=a/N(a)=5a.
    g = X**3 - 8*X**2 + 14*X - 5
    f = X**3 - Q(14, 5)*X**2 + Q(8, 5)*X - Q(1, 5)
    assert g.discriminant() == 733 and len(g.factor()[1]) == 1
    assert [g(i) for i in (0, 1, 2, 6)] == [-5, 2, -1, 7]
    assert companion(g).inv().charpoly() == f
    h0 = cheb(4) + Q(1, 7)*cheb(3)
    # w0=t+zy+y^2, t cancels the quadratic coefficient.
    # w0^2=A+B*y, A(a-b)=a*w0^2. The nonlinear readout b uses y's polynomial.
    z = X + 20
    t = -(z**2 + 16*z + 50)/2
    A, B = t**2 + 10*z + 40, 2*t*z - 28*z - 107
    assert A.gcd(h0).degree() == 0
    # For 18<z<22, 6B+A>0 by interval bounds below and B<0.
    lo = -t(-2)
    assert lo > 6*(2*22+(28*22+107)/lo)
    c = companion(h0)
    shift = -evaluate(A, c).solve(evaluate(B, c))
    h = shift.charpoly()
    assert shift.minpoly().degree() == 4
    assert len(h.factor()[1]) == 1
    assert gcd(733, int(h0.discriminant().numerator)) == 1
    assert support(f) == list(range(4)) and support(h) == list(range(5))
    # Give only f,h,e to the extractor. Then check the symmetric product
    # directly in the 3*4*4 algebra, without quotienting out the diagonal.
    w, q = pair_column(f, h, 5*X)
    assert q and pair_column(f, h, Poly([1])) is None
    E = identity(4)
    a = tensor(companion(f), identity(16))
    bs = [tensor(identity(3), tensor(p, r))
          for p, r in ((companion(h), E), (E, companion(h)))]
    v = a*5
    lhs, rhs = identity(48), identity(48)
    for b in bs:
        W = sum((a**i * evaluate(p, b) for i, p in enumerate(w)), Mat(48, 48))
        v = v*W
        lhs = lhs*(-evaluate(f, b))
        rhs = rhs*(a-b)
    assert v*v*lhs == rhs
    assert v*v != rhs
    # Force the nonprimitive radicand branch with 4 in the same field.
    a0, b0 = tensor(companion(f), E), tensor(identity(3), companion(h))
    assert primitive_root_square(identity(12)*4, a0, b0) in (identity(12)*2, -identity(12)*2)
    print("column and pair certified; wrong twist rejected; supports:",
          support(f), support(h0), support(h), "trace-weight degree:", q.degree())


def recover_coefficient(t, r):
    """Formula (7) over a rational matrix algebra for a supplied t."""
    I = identity(t.nrows())
    A, B = r[1]-r[0], r[2]-r[0]
    Z = (t-I).solve(I*B-t.inv()*A)
    return I*r[0] + (Z+I*B)**2*Z.inv()/4


def check_inverse():
    m, c = 12, Q(1, 23)
    r = [-cheb(m)(x)/cheb(m-1)(x) for x in (3, 4, 5)]
    xs = [tensor(identity(2**j), tensor(companion(X**2+v-c), identity(2**(2-j))))
          for j, v in enumerate(r)]
    x, y, z = xs
    u = (x-z).solve(x-y)
    assert recover_coefficient(u, r) == identity(8)*c
    assert recover_coefficient(u + identity(8), r) != identity(8)*c
    print("three-slot inversion and perturbation checked in rank 8")


def check_local():
    # F_9 represented by pairs a+b*i, i^2=-1. Compute C_2 by squaring.
    def double(x):
        a, b = x
        return ((a*a-b*b-2) % 3, 2*a*b % 3)

    def character_after_sign(x, sign):
        a, b = x
        return (a*a+(b+sign)**2) % 3

    nonrat = [{(a, 1), (a, 2)} for a in range(3)]
    for j in range(3):
        for k in range(j):
            good = next(S for S in (nonrat[j], nonrat[k]) if (0, 1) not in S)
            image = {double(x) for x in good}
            assert image == nonrat[1] == {double(x) for x in image}
            for s in (1, -1):
                assert {character_after_sign(x, s) for x in image} == {1, 2}
    assert [double((a, 0))[0] for a in (0, 1)] == [1, 2]
    # For the two rational rows in each residue, some contact is exactly 1.
    reps = [(a, 1) for a in range(9)] + [(1, a) for a in (0, 3, 6)]
    for u, v in reps:
        assert sorted((u*y-v*x) % 9 for x, y in reps if (u*y-v*x) % 3 == 0) == [0, 3, 6]
    for d in (2, 4, 8, 16, 32, 64):
        cd = nmod_poly([int(x) for x in cheb(d).coeffs()], 3)
        assert len(cd.factor()[1]) == 1 and cd.gcd(cd.derivative()).degree() == 0
        assert cd == nmod_poly([int(x) for x in cheb(d//2).coeffs()], 3)**2-2
        assert (cheb(5*d) % cheb(d)).is_zero()
    # Test the projective level count by actual kernels of row maps.
    for j in range(1, 4):
        p = 3**j
        lines = {tuple((u*a % p, u*b % p) for u in range(1, p) if u % 3)
                 for a, b in product(range(p), repeat=2) if a % 3 or b % 3}
        assert len({min(line) for line in lines}) == 4*3**(j-1)
    for m in (15, 27, 41):
        assert cheb(m).derivative()(2) == m*m
        assert abs(cheb(m).derivative()(0)) == m
        H = cheb(m)-cheb(m-1)
        assert H(2) == 0 and H.derivative()(2) == 2*m-1
    print("3-adic contacts, quadratic characters, orbit and derivative controls passed")


if __name__ == "__main__":
    check_local()
    check_inverse()
    check_pair()
