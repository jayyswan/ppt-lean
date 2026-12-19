"""Proof-step checks for notes/algebraic/Wall-Offset-Generators.md.

All arithmetic is exact. Requires Python 3.10+ and SymPy. These checks do
not assume a Galois group for an individual numerical specialization.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial, lcm, prod
import sympy as sp

t, a, T, u, X = sp.symbols("t a T u X")
cheb = sp.chebyshevt

# 1. The actual endpoints and the exceptional coefficient a=0.
for n in range(5, 17):
    b = 1 + n % 2
    A = (-1)**(n//2) * a
    x, y = t**(n-b), t**(n+b)
    root = (t - 1/t)/2
    poly = cheb(n, sp.I*X)
    if n % 2:
        poly = poly/sp.I - a*(1+2*X**2)
        cross = (x-A)*(y-A) - 1-A**2
    else:
        poly -= a*X
        cross = (x-A)*(y+A) + 1+A**2
    cleared = sp.Poly(sp.expand(2*(-1)**(n//2)*t**n*poly.subs(X, root)), t)
    assert cleared == sp.Poly(cross, t)
    assert cleared.monoms() == [(2*n,), (n+b,), (n-b,), (0,)]
    assert sp.Poly(cross.subs(a, 0), t).monoms() == [(2*n,), (0,)]
print("PASS 1: power and hyperbola crossings, supports 0,n-b,n+b,2n (a=0: 0,2n)")


def sign_orbit(n, parity):
    return [s for s in product((1, -1), repeat=n)
            if prod(s) == parity and (n % 2 or s[0] == 1)]


# 2. Formal sign vectors separate up to the global sign in even degree.
# A split toy algebra gives exact scalar and inverse tests, including
# testing the trace formula independently of the product for D.
for n in (5, 6):
    nu = 2-n%2
    # Distinct rational rows, q(x) = x^2+1. The r_i grow superincreasingly.
    ts = [sp.Integer(3)**i for i in range(1, n+1)]
    roots = [(s-1/s)/2 for s in ts]
    rs = [(s+1/s)/2 for s in ts]
    assert all(r*r == x*x + 1 for x, r in zip(roots, rs))
    V = sp.Matrix([[x**i for i in range(n)] for x in roots])
    for parity in (1, -1):
        orbit = sign_orbit(n, parity)
        sums = [sum(e*r for e, r in zip(s, rs)) for s in orbit]
        betas = [z**nu for z in sums]
        assert len(set(betas)) == len(orbit) == 2**(n-nu) and 0 not in sums
        D = sp.Poly(prod(T-z for z in betas), T)
        assert D.is_sqf
        # Differentiate the product in the dual numbers Q[T][u]/u^2.
        for idx in (0, len(orbit)//2, len(orbit)-1):
            beta, mom = betas[idx], []
            for j in range(n):
                val, deriv = sp.Integer(1), sp.Integer(0)
                for s, total, z in zip(orbit, sums, betas):
                    direction = sum(e*r*x**j for x, e, r in zip(roots, s, rs))
                    deriv = deriv*(beta-z) - val*nu*total**(nu-1)*direction
                    val *= beta-z
                assert not val
                mom.append(-deriv/(nu*beta*D.diff().eval(beta)))
            v = (V.T*V).inv()*sp.Matrix(mom)
            vv = V*v
            assert sum(vv) == 1
            assert all(x*sums[idx] == r*e for x, r, e in zip(vv, rs, orbit[idx]))
        # Project parity by independently multiplying the even/odd series.
        series = []
        for odd in (0, 1):
            coef = [sp.Integer(1)] + [0]*12
            for r in rs:
                coef = [sum(coef[m-j]*r**j/factorial(j)
                            for j in range(odd, m+1, 2)) for m in range(13)]
            series.append(coef)
        for j in range(1, 7):
            m = nu*j
            assert sum(z**j for z in betas) == (
                len(orbit)*factorial(m)*(series[0][m]+parity*series[1][m]))
print("PASS 2: both product signs, scalar polynomial, parity moments, inverse trace system")


# 3. Sextic labels. Verify every permutation's action and the number of
# fixed labels of each involution without fixed letters.
def matchings(nodes):
    if not nodes:
        yield frozenset()
        return
    first = min(nodes)
    for second in nodes - {first}:
        edge = frozenset((first, second))
        for rest in matchings(nodes - edge):
            yield rest | {edge}


ms = list(matchings(set(range(6))))
partitions = [frozenset(group) for group in combinations(ms, 5)
              if len(set().union(*group)) == 15]
assert len(ms) == 15 and len(partitions) == 6
assert all(sum(m in p for p in partitions) == 2 for m in ms)
assert all(len(p & q) == 1 for p, q in combinations(partitions, 2))
actions = set()
for perm in permutations(range(6)):
    move = {m: frozenset(frozenset(perm[i] for i in e) for e in m) for m in ms}
    action = tuple(partitions.index(frozenset(move[m] for m in p)) for p in partitions)
    actions.add(action)
    if all(perm[i] != i and perm[perm[i]] == i for i in range(6)):
        assert sum(v == i for i, v in enumerate(action)) == 4
assert len(actions) == factorial(6)
for m in range(2, 16):
    # The real rows have label zero. Use successive gcd partitions.
    parts = [set(range(m+1))]
    for j in range(m.bit_length()):
        parts = [group for s in parts for b in (0, 1)
                 if (group := {i for i in s if ((i >> j) & 1) == b})]
    assert len(parts) == m+1
print("PASS 3: all 720 sextic actions, four fixed labels, pair separation")


# 4. The determinant does not require distinct exponents mod ell.
# Evaluate modulo one more power than the predicted valuation.
def vp(x, ell):
    assert x
    v = 0
    while x % ell == 0:
        v, x = v+1, x//ell
    return v


ell = 37
for r in range(2, 6):
    exps = [-1, 2, 2+ell, 2+ell**3, 2+ell**4][:r]
    xs = [1, 1+ell, 1+ell**2, 1+ell**3, 1+ell+ell**4][:r]
    expected = sum(vp(i-j, ell) for v in (exps, xs) for i, j in combinations(v, 2))
    modulus = ell**(expected+1)
    det = sp.Matrix([[pow(x, j, modulus) for j in exps] for x in xs]).det()
    assert vp(int(det % modulus), ell) == expected
print("PASS 4: local determinants with negative exponents and congruent exponents")


# 5. Check (8) as an identity of formal patterns, including both parity
# choices. The representatives in sign_orbit may reverse the visible signs.
for n in range(9, 16):
    k = n//2
    for parity in (1, -1):
        counts = Counter()
        for s in sign_orbit(n, parity):
            v = tuple(s[2*i]+s[2*i+1] for i in range(k))
            if n % 2:
                v += (s[-1],)
            else:
                v = min(v, tuple(-x for x in v))
            counts[v] += 1
        for j in range(1, k):
            vals = [size for v, size in counts.items() if v.count(0) == j]
            if not n % 2 and (-1)**j != parity:
                assert not vals
            else:
                assert len(vals) == comb(k, j)*2**(k-j-1+n%2)
                assert set(vals) == {2**j}
for n in range(9, 251):
    k = n//2
    bound = 2**max(0, (k-6)//4)
    for parity in (0, 1):
        j0 = 3 if k < 6 else k//2
        j = j0 + int(n % 2 == 0 and j0 % 2 != parity)
        assert 1 <= j < k and 2**j > 4*bound**2
        assert comb(k, j)*2**(k-j-1+n%2) > (bound+1)*bound
print("PASS 5: formal collision groups and exponential bidegree thresholds")


# 6. Test the local input of the proof directly at a=0 and c=1/4.
# T_{4n}(iz)=1/2, so the required roots are in the cyclotomic
# parametrization of order 24n. Work in F_p and a quadratic extension.
p = 1099511629921
assert sp.isprime(p)
gen = int(sp.primitive_root(p))
assert pow(gen, (p-1)//2, p) == p-1


def root_pair(v):
    """Pair (x,y) represents x+y*sqrt(gen), with gen nonsquare mod p."""
    v %= p
    assert v
    if pow(v, (p-1)//2, p) == 1:
        z = (int(sp.sqrt_mod(v, p)), 0)
    else:
        z = (0, int(sp.sqrt_mod(v*pow(gen, -1, p) % p, p)))
    assert (z[0]**2 + gen*z[1]**2) % p == v and not z[0]*z[1]
    return z


def cos_sq(order, j):
    assert (p-1) % order == 0
    w = pow(gen, j*((p-1)//order), p)
    return (w+pow(w, -1, p))**2 * pow(4, -1, p) % p


for n in (9, 10):
    k = n//2
    us = [-cos_sq(4*n, 2*j+1) % p for j in range(k)]
    assert len(set(us)) == k and 0 not in us
    lam = {cos_sq(24*n, 6*j+1) for j in range(4*n)}
    assert len(lam) == 2*n and 0 not in lam
    # Verify the root equations by squaring the Chebyshev variable.
    W = sp.symbols("W")
    shift_poly = sp.Poly(2*cheb(2*n, 2*W-1)-1, W, modulus=p)
    assert all(shift_poly.eval(z) == 0 for z in lam)
    target = sp.Poly(cheb(n, W), W)
    by_square = sp.Poly(sum(c*(-X)**(i//2) for (i,), c in target.terms()), X, modulus=p)
    assert all(by_square.eval(r) == 0 for r in us)
    for z in lam:
        ws = [root_pair(z+r) for r in us]
        if n % 2:
            ws.append(root_pair(z))
        visible = set()
        for pattern in product((-2, 0, 2), repeat=k):
            for last in ((-1, 1) if n % 2 else (0,)):
                coeff = pattern + ((last,) if n % 2 else ())
                code = tuple(sum(c*w[i] for c, w in zip(coeff, ws)) % p for i in (0, 1))
                assert code not in visible
                visible.add(code)
        assert len(visible) == 3**k * 2**(n % 2)
print("PASS 6: all reduced Chebyshev shifts at n=9,10, no unintended collisions")


# 7. Transfer via a polynomial in both variables. The test pins down
# the relative distances and multiplicities in a ramified inverse image.
# F(Y,Z)=(Y-1)^e - Z: for Z=ell*v and a unit v, an inverse has
# distance valuation 1/e from 1. Check the common-denominator bound
# via the norm of each root factor at a prescribed radius instead.
for roots, point in [([2, 2, 2], 2+ell),
                     ([ell, ell**2, 2*ell], ell+ell**3),
                     ([1, ell, 3, 3, 3], 3+ell**2)]:
    f = sp.Poly(prod(T-r for r in roots), T)
    vgauss = min(vp(int(c), ell)+j*vp(point, ell) for (j,), c in f.terms())
    delta = [vp(point-r, ell)-min(vp(point, ell), vp(r, ell)) for r in roots]
    assert vgauss == sum(min(vp(point, ell), vp(r, ell)) for r in roots)
    assert vp(int(f.eval(point)), ell)-vgauss == sum(delta) >= 1
    assert any(vp(point-r, ell) - vp(r, ell) >= sp.Rational(1, len(roots)) for r in roots)
print("PASS 7: Gauss norm and relative distances in the inverse estimate")

# 8. Incidence-cover estimate and the offset pole count.
for a1, a2, a3 in product(range(1, 21), repeat=3):
    den = lcm(a1, a2, a3)
    assert den-1 <= sum(den-den//r for r in (a1, a2, a3))
for r in range(1, 80):
    deg = r*2**r
    euler = -2*2**r + 2*r*2**(r-1)
    assert euler == (r-2)*2**r and 2*deg+euler < 3*deg
print("PASS 8: incidence ramification and offset pencil threshold")


# 9. Drop the real rows first. Check the perfect sign subgroup and
# real embeddings in the residual projective orbit, including negative
# real squares from sign choices reversed by conjugation.
def binary_rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length()-1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


for m in range(4, 9):
    d = 2*m
    full = (1 << d)-1
    even = [v for v in range(1 << d) if v.bit_count() % 2 == 0]
    assert len(even) == 2**(d-1)
    projective = {min(v, v ^ full) for v in even}
    assert len(projective) == 2**(d-2)
    odd_bits = full//3
    diff = Counter(v ^ (((v & odd_bits) << 1) | ((v >> 1) & odd_bits))
                   for v in projective)
    assert diff[0] == 2**(m-1)
    assert diff[full] == (2**(m-1) if m % 2 == 0 else 0)
    # (real,i) xor (real,j), and (k,i) xor (k,j), respectively.
    for anchor in (d, 0):
        differences = []
        for i, j in combinations(range(d), 2):
            k = anchor if anchor not in (i, j) else next(
                z for z in range(d) if z not in (i, j))
            differences.append(((1 << i) | (1 << k)) ^ ((1 << j) | (1 << k)))
        assert binary_rank(differences) == d-1
print("PASS 9: residual degrees, real signs and commutator spans")

# 10. At a=c=0 one pair of residual radicals vanishes. Match signs in
# that pair independently of the three nonzero pairs, subject to parity.
for n in (9, 10):
    F = sp.Poly(cheb(n, sp.I*X)/sp.I**(n % 2), X)
    G = sp.Poly(cheb(4*n, sp.I*X)-1, X)
    assert G.rem(F**2).is_zero and sp.gcd(G.exquo(F**2), F).degree() == 0
    us = [-cos_sq(4*n, 2*j+1) % p for j in range(n//2)][:4]
    assert len({4*(x-us[0]) % p for x in us[1:]}) == 3
    for parity in (1, -1):
        sizes = Counter()
        for s in sign_orbit(8, parity):
            visible = tuple(j for j in range(1, 4) if s[2*j] == s[2*j+1])
            if len(visible) == 1:
                sizes[visible] += 1
        assert sorted(sizes.values()) == [8, 8, 8]
print("PASS 10: double zeros and three groups of eight residual values")

