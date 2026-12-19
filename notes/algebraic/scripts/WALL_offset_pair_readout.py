"""Exact pair and phase resolvents, Wall-Offset-Pair-Readout.md.

Use exact real algebraic coefficients. The phase routine takes q=X^2+lambda,
b in the root algebra and uses the positive norm root.
No splitting of f is used in either resolvent builder. The tests also
use split examples solely to verify the decoding identities.
"""
from itertools import combinations, permutations, product
from math import comb
import sympy as sp

X, T = sp.symbols("X T")


def newton(moments, field):
    """Monic polynomial and its variation from (power sum, derivative)."""
    a = [(field.one, field.zero)]
    for j in range(1, len(moments)):
        c = v = field.zero
        for k in range(1, j+1):
            b, db = a[j-k]
            p, dp = moments[k]
            c -= b*p
            v -= b*dp + db*p
        a.append((c/field.convert(j), v/field.convert(j)))
    return tuple(sp.Poly.from_list(list(col), T, domain=field) for col in zip(*a))


def algebraic_input(f, *extra):
    expressions = [sp.sympify(p).as_expr() for p in (f,)+extra]
    if any(p.has(sp.Float) for p in expressions):
        raise ValueError("Use exact input without floats")
    coeffs = [c for p in expressions for c in sp.Poly(p,X).all_coeffs()]
    field, _ = sp.construct_domain(coeffs, extension=True, field=True)
    if not (field.is_QQ or field.is_AlgebraicField):
        raise ValueError("Use rational or real algebraic coefficients")
    f = sp.Poly(expressions[0], X, domain=field).monic()
    if not f.is_sqf or f.degree() < 4 or f.degree() % 2:
        raise ValueError("Need even separable f of degree at least four")
    return f


def pair_resolvent(f):
    """Roots alpha_i+alpha_j. gcd(f(X), f(label-X)) gives the pair."""
    f = algebraic_input(f)
    field = f.domain
    n = f.degree()
    N = comb(n, 2)
    a = [field.convert(c) for c in f.all_coeffs()]
    tr = [field.convert(n)]
    for j in range(1, N+1):
        p = -sum((a[k]*tr[j-k] for k in range(1, min(n,j-1)+1)), field.zero)
        tr.append(p - field.convert(j)*a[j] if j <= n else p)
    moments = [(field.convert(N), field.zero)]
    for j in range(1, N+1):
        s = sum((field.convert(comb(j,k))*tr[k]*tr[j-k] for k in range(j+1)), field.zero)
        moments.append(((s - field.convert(2**j)*tr[j])/field.convert(2), field.zero))
    return newton(moments, field)[0]


def det_variation(a, da, f):
    """Norm and directional derivative in the root algebra, even for nonunits."""
    def mult(p):
        cols = []
        for _ in range(f.degree()):
            cols.append([p.nth(i) for i in range(f.degree())])
            p = (p * X).rem(f)
        return sp.Matrix(cols).T
    det = f.resultant(a)
    if det:
        return det, det*mult((a.invert(f)*da).rem(f)).trace()
    A, V = mult(a), mult(da)
    total = sp.S.Zero
    for j in range(f.degree()):
        M = A.copy()
        M[:,j] = V[:,j]
        total += M.det(method='domain-ge')
    return det, total


def phase_resolvent(f, lam=1, b=1):
    """Return D(W), d_u D(W) for b -> b+u(b^2+q). Positive norm sign.

    At a simple root w in (-2,2), tau=d_u D(w)^2/(4(4-w^2)D'(w)^2).
    The coefficient field includes the positive norm square root.
    """
    f = algebraic_input(f, lam, b)
    d = f.degree()
    N = 2**(d-2)
    q = sp.Poly(X**2+lam, X, domain=f.domain)
    b = sp.Poly(b, X, domain=f.domain).rem(f)
    rho = sp.sqrt(f.resultant(q))
    if rho.is_positive is False or rho == 0 or b.gcd(f).degree() != 0:
        raise ValueError("Need positive norm and unit b")
    field = algebraic_input(f, rho, b.as_expr(), lam).domain
    inv = (b*b+q).invert(f)
    a, h = ((b*b-q)*inv).rem(f), (2*b*inv).rem(f)
    A, H = f.one, f.zero
    signed = [(field.convert(2*N), field.zero)]
    for k in range(1, N+1):
        A, H = (A*a-q*H*h).rem(f), (H*a+A*h).rem(f)
        assert (A*A+q*H*H).rem(f) == f.one
        x, y = det_variation(A, (2*k*q*H).rem(f), f)
        z, v = det_variation(H, -2*k*A, f)
        g = (-1)**(d//2)*rho
        signed.append((field.convert(2*N*(x+g*z)), field.convert(2*N*(y+g*v))))
    moments = []
    for j in range(N+1):
        moments.append(tuple(sum((field.convert(comb(j,k))*signed[abs(j-2*k)][t]
                                  for k in range(j+1)), field.zero)/field.convert(2)
                             for t in (0,1)))
    return newton(moments, field)


def support(p):
    return sorted(m[0] for m in p.monoms())


K = sp.QQ_I
I = K(0, 1)


def conj(z):
    return K(z.x, -z.y)


def rows(m):
    # alpha=(t-1/t)/2, r=(t+1/t)/2, so r^2=alpha^2+1.
    params = [K(2+j, 1+j*j) for j in range(m)]
    ts = [u for t in params for u in (t, conj(t))]
    return [(t-1/t)/2 for t in ts], [(t+1/t)/2 for t in ts]


def test_pairs():
    a, r = rows(5)
    factors = [sp.Poly(X**2-2*z.x*X+(z*conj(z)).x, X, domain=sp.QQ) for z in a[::2]]
    f = sp.prod(factors)
    p = pair_resolvent(f)
    labels = {u+v for u,v in combinations(a, 2)}
    assert len(labels) == 45 and sum(z.y == 0 for z in labels) == 5
    assert p.is_sqf and p.degree() == 45
    for factor in factors:
        t = -factor.nth(1)
        assert not p.eval(t)
        assert f.gcd(f.compose(sp.Poly(t-X,X,domain=sp.QQ))) == factor
    assert sum(r).y == 0 and sum(r).x > 0
    print("Pair labels and gcd decoder OK. Pair polynomial support", support(p))


def test_affine():
    # Directions in F_2^3 are the seven nonzero translations.
    canonical = tuple(tuple((x, x^u) for x in range(8) if x < (x^u))
                      for u in range(1,8))

    def transform(structure, perm):
        return tuple(sorted(tuple(sorted(tuple(sorted((perm[i],perm[j])))
                                         for i,j in M)) for M in structure))

    orbits = [set(), set()]
    for p in permutations(range(8)):
        parity = sum(i>j for i,j in combinations(p,2)) % 2
        orbits[parity].add(transform(canonical, p))
    assert all(len(o)==15 for o in orbits) and orbits[0].isdisjoint(orbits[1])
    c = [i^1 for i in range(8)]
    a, _ = rows(4)
    # On these test data sums of pair products distinguish matchings.
    match = {M:sum(a[i]*a[j] for i,j in M) for o in orbits for S in o for M in S}
    assert len(set(match.values())) == len(match) == 105
    code = {S:sp.prod(K(2)-match[M] for M in S) for o in orbits for S in o}
    assert len(set(code.values())) == 30
    centralizer = []
    for perm in permutations(range(4)):
        for flips in product(range(2), repeat=4):
            if sum(flips)%2==0:
                centralizer.append([2*perm[j//2]+(j%2 ^ flips[j//2]) for j in range(8)])
    assert len(centralizer) == 192
    c_matching = tuple((j,j+1) for j in range(0,8,2))
    remaining = set(match)
    sizes = []
    while remaining:
        M = next(iter(remaining))
        orbit = {transform((M,),p)[0] for p in centralizer}
        remaining.difference_update(orbit)
        sizes.append(len(orbit))
    assert sorted(sizes) == [1,6,6,12,24,24,32], sizes
    for o in orbits:
        translate, = [S for S in o if c_matching in S]
        M = next(M for M in translate if M!=c_matching)
        assert {transform((M,),p)[0] for p in centralizer} == set(translate)-{c_matching}
        fixed = [S for S in o if S == transform(S,c)]
        assert len(fixed) == 7 and sum(code[S].y == 0 for S in o) == 7
        for S in fixed:
            real = [M for M in S if match[M].y == 0]
            assert len(real) in (3,7)
            for M in real:
                # Each quartic has the four pair sums as roots, stable under c.
                sums = {a[i]+a[j] for i,j in M}
                assert len(sums)==4 and {conj(z) for z in sums} == sums
                for t in sums:
                    assert len([(i,j) for i,j in combinations(range(8),2)
                                if a[i]+a[j]==t]) == 1
    print("Two affine orbits of 15, seven real labels each, all real directions decode OK")
    # Linear part of AGL(3,2). Verify generation by the elements of order seven.
    identity = tuple(range(8))
    def compose(p,q):
        return tuple(p[i] for i in q)
    linear = set()
    for u,v,w in permutations(range(1,8),3):
        p = (0,u,v,u^v,w,u^w,v^w,u^v^w)
        if len(set(p)) == 8:
            linear.add(p)
    order7 = []
    for p in linear-{identity}:
        q = identity
        for _ in range(7):
            q = compose(p,q)
        if q==identity:
            order7.append(p)
    generated, todo = {identity}, [identity]
    while todo:
        p = todo.pop()
        for g in order7:
            q = compose(p,g)
            if q not in generated:
                generated.add(q)
                todo.append(q)
    assert len(linear)==168 and len(order7)==48 and generated==linear
    print("Centralizer orbits", sorted(sizes), "and GL(3,2) generation OK")


def test_rays(m):
    a, r = rows(m)
    phases = [(1+I*t)/(1-I*t) for t in r]
    for j in range(0,2*m,2):
        assert phases[j+1] == 1/conj(phases[j])
    vals = {}
    for e in product((1,-1),repeat=2*m):
        if sp.prod(e) != 1:
            continue
        z = sp.prod(p if s==1 else 1/p for p,s in zip(phases,e))
        assert z not in vals
        vals[z] = e
        w = z+1/z
        compatible = all(e[j]==e[j+1] for j in range(0,2*m,2))
        assert (w.y==0 and -2 < w.x < 2) == compatible
        if compatible:
            assert sum(s*t for s,t in zip(e,r)).x != 0
    ray = [z for z,e in vals.items() if all(e[j]!=e[j+1] for j in range(0,2*(m-m%2),2))
           and (not m%2 or e[-2:]==(1,1))]
    assert len(ray)==2**(m-m%2)
    assert all((z/ray[0]).y==0 and (z/ray[0]).x>0 for z in ray)
    print("Phase separation and ray OK, d =", 2*m, "ray size", len(ray))


def test_phase():
    for m, b in ((4, 1), (3, X+2)):
        a, r = rows(m)
        f = sp.prod(X**2-2*z.x*X+(z*conj(z)).x for z in a[::2])
        D, E = phase_resolvent(f, 1, b)
        def val(p,z):
            t = K(0)
            for h in p.all_coeffs():
                t = t*z + K(h)
            return t
        assert D.is_sqf
        for rest in product((1,-1), repeat=2*m-1):
            if sp.prod(rest) != 1:
                continue
            roots = [t*s for t,s in zip(r,(1,)+rest)]
            h = [K(1) if b==1 else z+2 for z in a]
            z = sp.prod((u+I*t)/(u-I*t) for u,t in zip(h,roots))
            w = z+1/z
            assert val(D,w)==K(0)
            assert val(E,w)**2 == 4*(4-w*w)*val(D.diff(),w)**2*sum(roots)**2
        print("Phase polynomial and all projective decodings OK, b =",b,"support",support(D))


def test_matrix():
    a, _ = rows(4)
    for p,q in ((5,2),(7,1)):
        for exps in ((-p,-q,0,q,p),(-p,-q,q,p),(-p,0,p),(-p,p)):
            for b in (a, [1/z for z in a]):
                pivots = {}
                for i,u in enumerate(a):
                    for j,t in enumerate(b):
                        if i==j:
                            continue
                        row = [(u*t)**k for k in exps]
                        for h in range(len(row)):
                            if row[h]==K(0):
                                continue
                            if h not in pivots:
                                pivots[h] = [v/row[h] for v in row]
                                break
                            row = [v-row[h]*w for v,w in zip(row,pivots[h])]
                    if len(pivots)==len(exps):
                        break
                assert len(pivots)==len(exps)
    print("Off-diagonal power columns independent for products and ratios OK")


def test_algebraic():
    f = X**4+sp.sqrt(2)*X+3
    C = pair_resolvent(f)
    assert C.as_expr() == T**6-12*T**2-2
    D, E = phase_resolvent(f)
    # Constant variation of f's coefficient field is harmless.
    assert D.nth(3) == (-384*sp.sqrt(2)-72)/53 and E.nth(3)==sp.Rational(1216,53)
    # Positive algebraic norm root outside the coefficient field.
    D, E = phase_resolvent(X**4+X+3)
    assert D.domain.is_AlgebraicField and D.degree()==4 and E.degree()==3
    print("Algebraic input and positive norm extension OK")


def test_offset_support():
    s, t, u, v = sp.symbols("s t u v")
    # Two independent displacement directions and a quadratic cut.
    x = X*u*v + s*v + (s-1)*u
    y = s*X*u*v - v + (s-2)*u
    cut = sp.Poly(x*x+2*x*y+3*y*y+u*u*v*v, X,s,u,v)
    for w,Q in ((v,(s-1)**2+1),(u,s**2+1)):
        rest = tuple(a for a in cut.gens if a!=w)
        expr = sp.Poly(cut.as_expr(),w,*rest)
        rem = expr.rem(sp.Poly(w*w-Q,w,*rest)).as_expr()
        a, b = rem.subs(w,0), rem.coeff(w)
        cut = sp.Poly(a*a-Q*b*b,*rest)
    L = 8
    assert cut.gens==(X,s) and not cut.is_zero
    assert all(j<=L and k<=2*L+j for j,k in cut.monoms())
    assert len(cut.monoms()) <= (L+1)*(2*L+1+L//2)
    U, V = 1+3*t**7+t**-3, 2-t**7+5*t**-3
    deriv = sp.expand(t*(9*U*sp.diff(V,t)-5*V*sp.diff(U,t)))
    assert {z.as_powers_dict()[t] for z in sp.Add.make_args(deriv)} == {7,-3,14,4,-6}
    print("Power log derivative and two-offset norm support OK")


if __name__ == "__main__":
    test_algebraic()
    test_offset_support()
    test_pairs()
    test_affine()
    test_rays(4)
    test_rays(5)
    test_phase()
    test_matrix()
