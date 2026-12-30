"""Exact controls for Wall-Global-Factors §§4,7,8. No inference from sampling."""
from itertools import combinations, product
from math import prod

import sympy as s

X, U, Y, Z = s.symbols("X U Y Z")


def valuation(x, p):
    assert x != 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def local_moments():
    """Check actual integral Hensel corrections through p^24 for g=2."""
    r = 3
    jac = lambda v: s.Matrix([[a*x**(a-1) for x in v] for a in range(1, r+1)])
    block = list(range(1, r+1))
    delta = int(jac(block).det())
    assert delta == 12
    for p in [2, 3, 5, 7]:
        if p <= r+2:
            v = block * p**(2*valuation(delta, p)+2)
        else:
            b = list(range(7))
            assert len(b) == r*(r+1)//2+1
            v = [(x*j) % p for j in range(1, r+3) for x in b]
            v.sort()
            for j in range(1, r+1):
                v.remove(j)
            v = block+v
        e = valuation(delta, p)
        m = p**24
        for i in range(8):
            sums = s.Matrix([sum(x**a for x in v) for a in range(1, r+1)])
            assert all(h % p**(2*e+1) == 0 for h in sums)
            if all(h % m == 0 for h in sums):
                break
            J = jac(v[:r])
            assert valuation(int(J.det()), p) == e
            step = -J.inv()*sums
            for j, a in enumerate(step):
                num, den = map(int, a.as_numer_denom())
                v[j] = (v[j] + num*pow(den, -1, m)) % m
        else:
            raise AssertionError("lift failed")
        # Three distinct entries suffice for a Vandermonde minor.
        assert min(len(set(v[:a]+v[a+1:b]+v[b+1:]))
                   for a, b in combinations(range(len(v)), 2)) >= r
        print("moments", p, "slots", len(v), "Newton corrections", i,
              "residues", [int(x % m) for x in sums])


def all_equal(rows):
    """From a nonzero word produce a nonzero constant by sums of permutations."""
    if len(set(rows)) == 1:
        return rows
    i = next(i for i, x in enumerate(rows) if x != rows[0])
    pair = list(rows)
    pair[i], pair[0] = pair[0], pair[i]
    pair = [a ^ b for a, b in zip(rows, pair)]
    a, b, *zeros = sorted(pair, reverse=True)
    assert a == b != 0 and not any(zeros)
    return [a, b]*(len(rows)//2)


def flips():
    for rows in product(range(16), repeat=4):
        if not any(rows):
            continue
        same = all_equal(rows)
        cols = [sum(((x >> j) & 1) << i for i, x in enumerate(same)) for j in range(4)]
        assert all_equal(cols) == [15]*4
    even = [v for v in range(64) if v.bit_count() % 2 == 0]
    hits = sum(1 for a,b in product(even, repeat=2) if a in [0,63] or b in [0,63])
    assert hits == 124 < 2**(2-6)*2*len(even)**2
    for name, op in (("C4", lambda i,j: (i+j)%4), ("V4", lambda i,j: i^j)):
        subs = [i for i in range(1,4) if op(i,i) == 0]
        for kernel in subs:
            for inertia in subs:
                if inertia != kernel:
                    assert name == "V4" and {0,kernel,inertia,op(inertia,kernel)} == set(range(4))
    print("flips 65535 matrices, good columns", hits, "/ 1024, inertia complements OK")


def support(poly):
    return sorted(i for (i,) in poly.monoms())


def cubic_helper():
    # h(1)=2. The residual cubic is inert at 13. This checks the
    # conjugate-witness identity directly, without a class group oracle.
    h = 3-X
    f = X**3+X**2-10*X-4
    assert s.expand(X**4-10*X**2+13-h**2-(X-1)*f) == 0
    assert s.Poly(f, X, modulus=13).is_irreducible
    assert s.discriminant(f,X) > 0
    # Q(sqrt(13)), u=10+2sqrt(13), t=X/h. Clear denominators in w^2=1+ut^2.
    assert 10**2 > 4*13
    for sign in [1,-1]:
        u = 10+sign*2*Z
        residual = (X**2+sign*Z)**2 - h**2 - u*X**2
        assert s.rem(s.rem(residual, Z**2-13, Z), f, X) == 0
    cp = s.Poly(s.resultant(f, h*Y-X, X), Y).monic()
    assert cp.is_irreducible and cp.degree() == 3
    # Verify the inverse after reduction to the input basis.
    t = s.rem(X*s.invert(h,f,X),f,X)
    assert s.rem((1+t)*X-3*t,f,X) == 0
    D = s.Poly(s.resultant(cp.as_expr(), 1+U*Y**2, Y),U)
    assert D.degree() == 3 and D.is_sqf
    wnorm = s.resultant(f,X**2+Z,X)/s.resultant(f,h,X)
    assert s.rem(wnorm**2-D.eval(10+2*Z),Z**2-13,Z) == 0
    # Independently check the power-residue prescription for cyclic degree 4.
    # The test list is illustrative only, not asserted to detect a class group.
    T = [3,5]
    q = next(p for p in s.primerange(17,10000) if p%8 == 1 and
             all(pow(a, (p-1)//4, p) == 1 for a in T) and
             s.Poly(f,X,modulus=p).is_irreducible)
    print("conjugate helper: input/t supports", support(s.Poly(f,X)), support(cp),
          "D", D.as_expr(), "quartic inert q", q, "split", T)


def offset():
    # Dense original input, chosen t=X-1. Use Y for a slope, t^3=2.
    f = Y**3-2
    orig = s.Poly(f.subs(Y,X-1), X)
    cp = s.Poly(s.resultant(orig.as_expr(),Y-(X-1),X),Y)
    assert cp.as_expr() == f and s.rem((Y+1-1)**3-2,f,Y) == 0
    centres, forms, columns = [], [], []
    for r in range(1,5):
        centre = -s.Rational(1,4*r*r)
        Q = Y**2-2*centre*Y+r*r
        w = (Y**2+2*r*r)/(2*r)
        assert s.rem(w**2-Q,f,Y) == 0 and r*r-centre**2 > 0
        col = s.Poly(s.rem((Y-centre)*s.invert(w,f,Y),f,Y),Y)
        columns.append([col.nth(i) for i in range(3)])
        forms.append(Q)
        centres.append(centre)
    M = s.Matrix(columns).T
    assert M.rank() == 3
    a = M.nullspace()[0]
    a = list(a*s.ilcm(*[x.q for x in a]))
    assert all(a) and M*s.Matrix(a) == s.zeros(3,1)
    # Multiply each squared term by the common denominator first.
    b,c,d,e = [s.Poly(A**2*(Y-p)**2*prod(forms[:i]+forms[i+1:]),Y)
               for i,(A,p) in enumerate(zip(a,centres))]
    half = ((b+c-d-e)**2-4*b*c-4*d*e)**2-64*b*c*d*e
    assert half.degree() == 32 and half.rem(cp).is_zero
    assert half.diff().gcd(cp).degree() == 0
    assert support(half) == list(range(33))
    R = s.Poly(prod(s.resultant(f,Q.subs(Y,U*Y),Y) for Q in forms),U)
    assert R.degree() == 24 and R.is_sqf
    assert s.sqrt(R.eval(1)).is_Rational
    print("offset: input/slope/half supports", support(orig),support(cp),support(half))
    print("weights", a, "rank", M.rank(), "degree", R.degree(), "sqrt R(1)", s.sqrt(R.eval(1)))
    # Original quadratic family of (2), with a nonzero preparation shift.
    V = U*(Y+1)+(U*(Y+1))**2
    qs = [(V-j)**2+3*j*j for j in range(1,5)]
    R = s.Poly(prod(s.resultant(f,Q,Y) for Q in qs),U)
    assert R.degree() == 48 and R.is_sqf and R.eval(0) == prod((2*j)**6 for j in range(1,5))
    # A good prime has an isolated hit. Duplicating the hit hides it in the product.
    for p in s.primerange(7,500):
        Rp = s.Poly(R.as_expr(),U,modulus=p)
        if Rp.degree() != 48 or not Rp.is_sqf:
            continue
        u = next((i for i in range(p) if R.eval(i)%p == 0 and R.eval(i)%(p*p)),None)
        if u is None:
            continue
        bad = [s.gcd(s.Poly(f,Y,modulus=p),s.Poly(Q.subs(U,u),Y,modulus=p)).degree()
               for Q in qs]
        assert sum(bad) == 1 and valuation(int(R.eval(u)),p) == 1
        assert not (Rp**2).is_sqf and valuation(int(R.eval(u))**2,p) == 2
        print("quadratic norm", R.degree(), "good prime",p,"u",u,"slot degrees",bad,
              "collided product valuation 2")
        break
    else:
        raise AssertionError("no single-slot control")


def rational_substitution():
    # Formula (11) with t^3=2, k=4. This probes good and bad valuations,
    # not completeness of a specific class group test list.
    D = s.resultant(X**3-2, 1+U*X**2, X)
    assert D == 1+4*U**3
    R = s.Poly(prod(D.subs(U,j*U) for j in range(1,5)),U)
    B = set(s.factorint(abs(int(R.discriminant()*R.LC())))) | {2,3,5}
    delta = prod(B)
    M = delta**3
    L = 1+delta*Z**2
    G = s.Poly(prod(L**3+4*(M*j)**3 for j in range(1,5)),Z)
    C = s.Poly(L*(L**3+4*M**3),Z)
    for curve, degree in [(G,24),(C,8)]:
        assert curve.degree() == degree and curve.is_sqf
        assert s.sqrt(curve.LC()).is_Integer
        assert all(i%2 == 0 for i in support(curve))
    assert not s.sqrt(G.eval(0)).is_Rational
    for p in B:
        for e in range(-3,4):
            z = s.Rational(p)**e
            l = L.subs(Z,z)
            v = valuation(int(l.p),p)-valuation(int(l.q),p)
            assert v == min(0,1+2*e) and valuation(M,p)-v >= 3
    p, z = next((p,z) for p in s.primerange(7,300) if p not in B
                for z in range(1,p) if (1+delta*z*z)%p == 0 and (1+delta*z*z)%(p*p))
    assert valuation(1+delta*z*z,p) == 1
    assert all((int(L.subs(Z,z))**3+4*(M*j)**3)%p for j in range(1,5))
    # Odd pole of each A_j, invisible in their ratios and the product.
    print("substitution (11)/(13) degrees",G.degree(),C.degree(),"B",sorted(B),
          "odd pole p,z",p,z)
    # Exact finite branch in the one-slot normalization, M a multiple of 2^3.
    assert (1+24)*(1+48) == 35**2 and s.Rational(1+48,1+24) == s.Rational(7,5)**2


if __name__ == "__main__":
    local_moments()
    flips()
    cubic_helper()
    offset()
    rational_substitution()
