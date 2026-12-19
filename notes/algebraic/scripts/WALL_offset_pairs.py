"""Exact proof-step checks for notes/algebraic/Wall-Offset-Pairs.md.

Python 3 and SymPy. All the small degrees below test steps in the proof.
No point search or floating point computations.
"""
from itertools import combinations, product
import sympy as sp


def insert(basis, x):
    """Insert a packed GF(2) vector, returning whether it increased the span."""
    while x:
        j = x.bit_length() - 1
        if j not in basis:
            basis[j] = x
            return True
        x ^= basis[j]
    return False


def rank(rows):
    basis = {}
    for row in rows:
        insert(basis, row)
    return len(basis)


def act(x, cycle, width=1):
    """Move packed rows around one cycle, leaving the other rows alone."""
    y = x
    mask = (1 << width) - 1
    for i, j in zip(cycle, cycle[1:] + cycle[:1]):
        part = ((x >> (i*width)) ^ (x >> (j*width))) & mask
        y ^= part << (j*width)
    return y


def orbit_span(x, gens, width=1):
    basis, stack = {}, [x]
    while stack:
        y = stack.pop()
        if insert(basis, y):
            stack.extend(act(y, g, width) for g in gens)
    return list(basis.values())


def span(rows):
    vectors = [0]
    for row in rows:
        vectors += [x ^ row for x in vectors]
    return vectors


# Lemma 2. Check ALL possible generators of a cyclic submodule with two
# columns at the minimum odd and even degrees. This includes diagonal signs.
for n in (5, 6):
    gens = [(0, 1, k) for k in range(2, n)]
    for rows in product(range(4), repeat=n-1):
        last = 0
        for row in rows:
            last ^= row
        matrix = sum(row << (2*i) for i, row in enumerate(rows + (last,)))
        dim = rank(row ^ last for row in rows)
        module = orbit_span(matrix, gens, width=2)
        # Separate trivial factors can occur at even n. When every column
        # combination varies, all copies of the even space must occur.
        if dim == 2:
            assert len(module) == 2*(n-1)
        # Check the filtration projections independently by enumerating the span.
        coords = sum(1 << (2*i) for i in range(n))
        proj1 = rank(x & coords for x in module)
        proj2 = rank(x >> 1 for x in span(module) if x & coords == 0)
        assert proj1 + proj2 == len(module)
print("PASS 1: coupled sign modules and column filtrations in degrees 5 and 6")

# Sections 1.2-1.3. Exact projective orbit sizes, irreducibility, and the
# moving-pair criterion even when the final group only moves five letters.
for n in (5, 6, 7, 8):
    ones = (1 << n) - 1
    even = [v for v in range(1 << n) if v.bit_count() % 2 == 0]
    canonical = {min(x, x ^ ones) for x in even}
    d = n-1 if n % 2 else n-2
    assert len(canonical) == 2**d
    gens = [(0, 1, k) for k in range(2, n)]
    for x in even:
        if x not in (0, ones):
            assert len(orbit_span(x, gens)) == n-1
    moves_five = gens[:3]
    for i, j in combinations(range(n), 2):
        pair = (1 << i) + (1 << j)
        moved = any(act(pair, g) ^ pair not in (0, ones) for g in moves_five)
        assert moved == (i < 5)
    assert rank(v & 31 for v in even) == (4 if n == 5 else 5)
print("PASS 2: projective degrees, irreducibility, moving pairs and proper orbits")

# Sections 2.1-2.2. Compute in Q[a,c,x,y] and quotient rings exactly.
x, y, a, c, A, Z, t, u = sp.symbols("x y a c A Z t u")
T = sp.chebyshevt


def zero(expr):
    assert sp.cancel(sp.expand(expr)) == 0, expr


def rem(expr, poly, var):
    return sp.rem(expr, poly, var, domain="EX")


for n in (5, 6, 7, 8):
    odd = n % 2
    m = n if odd else 2*n
    h = T(4 if odd else 2, sp.I*x).expand()
    ax = a*(1 + 2*x*x) if odd else a*x
    f = (T(n, sp.I*x)/(sp.I if odd else 1) - ax).expand()
    H = T(m, y) - 4*(1-2*c)*a*a*(y+1) + 8*c*c-1
    g = H.subs(y, h).expand()
    w = (ax**2 + (c if odd else -c))/2**(2*n-2)
    assert sp.Poly(g, x).degree() == 4*n
    assert sp.Poly(g, x).LC() == 2**(4*n-1)
    zero(rem(g/2**(4*n-1) - w**2, f, x))
    D = (1+a*a*(y+1))**2 - (1+T(m,y))/2
    zero(H/2-(2*c+a*a*(y+1))**2+D)
    zero(rem(D.subs(y, h), f, x))
    assert sp.Poly(D, y).is_sqf
    if not odd:
        zero(rem(T(n, h)+1+a*a*(h+1), f, x))
        zero(H.subs(c, sp.Rational(1, 2))-2*T(n, y)**2)
        zero(sp.diff(D, y).subs(y, -1) - (2*a*a + sp.Rational(m**2, 2)))
    else:
        assert D.subs(y, -1) == 1
    den = T(2 if odd else 1, y)
    num = T(n, y)
    wr = num.diff(y)*den - num*den.diff(y)
    delta = (2 if odd else 1)**2 - n**2
    zero((1-y*y)*wr.diff(y) - y*wr - delta*num*den)
    assert sp.Poly(wr, y).is_sqf
    critical = sp.resultant(wr, num-t*den, y)
    assert sp.Poly(critical, t).is_sqf
print("PASS 3: monic products, double covers, target branch images and critical values")

# Check both possible scalar classes at the even exceptional fibre.
# Z is the square root of A^2 - t^2. The second computation isolates
# the simple branch sets in the two degree-n factors.
zero(rem((Z-A+t)**2 - 2*(A-t)*(A-Z), Z**2 - A**2 + t**2, Z))
for n in (6, 8):
    lin = 1+a*a*(y+1)
    parts = [sp.Poly(lin + eps*T(n,y), y) for eps in (-1,1)]
    assert all(p.degree() == n and p.is_sqf for p in parts)
    assert sp.gcd(*parts).degree() == 0
    # Every linear perturbation of 2T^2 has the same polynomial part
    # of its square root at infinity. Test the high-coefficient recursion.
    root = 0
    target = T(n, y)**2 + a*y+c
    for j in range(n, -1, -1):
        coeff = (target-root**2).expand().coeff(y, n+j)
        root += (sp.sqrt(coeff) if j == n else coeff/2**n)*y**j
    zero(root-T(n, y))
    zero(target-root**2-a*y-c)
print("PASS 4: even exceptional fibre, divisor factors and square-class identity")

# Odd case. Check the two specializations, the critical fibres of T_4,
# and the support argument for every pattern on four letters.
for n in (5, 7):
    H = T(n,y)-4*(1-2*c)*A*(y+1)+8*c**2-1
    pos = H.subs(A, c**2/(1-2*c)).cancel()
    neg = H.subs(c, -sp.Rational(1,2))
    zero(pos - (T(n,y)-1-4*c**2*(y-1)))
    zero(neg - (T(n,y)+1-8*A*(y+1)))
    zero(H.diff(c).subs(y, 1)-16*(c+A))
    zero(H.diff(c).subs({c:-sp.Rational(1,2), y:-1})+8)
    for poly, value in ((pos, 1), (neg, -1)):
        assert sp.Poly(poly, y).is_sqf
        assert poly.subs(y, value).expand() == 0
        assert poly.subs(y, -value).expand() != 0
zero(T(4,u)-1-8*u*u*(u*u-1))
zero(T(4,u)+1-2*(2*u*u-1)**2)
for mask in range(1,15):
    def swap_halves(v):
        return act(act(v, (0,2)), (1,3))
    diff = [mask ^ act(mask, (0,1)), mask ^ swap_halves(mask)]
    basis = {}
    while diff:
        v = diff.pop()
        if insert(basis, v):
            diff.extend((act(v, (0,1)), swap_halves(v)))
    assert 15 in span(basis.values())
print("PASS 5: odd branch loops and the four-letter support argument")

# Two-letter blocks. Only two mixed-block flags matter for a double flip.
for first in (1, 2):
    for other in range(4):
        mask = first + (other << 2)
        delta = mask ^ act(act(mask, (0,1)), (2,3))
        assert delta in (3, 15)
# Verify ranks after taking the quotient by the unique full-product line.
for n in (5, 6, 7, 8):
    m = 4*n
    all_shifts = (1 << m)-1
    pairs = [3 << j for j in range(0, m, 2)]
    assert rank([all_shifts] + pairs) - 1 == 2*n-1
    assert rank([all_shifts] + pairs[:n-2]) - 1 == n-2
    assert rank([all_shifts] + [x ^ pairs[0] for x in pairs[1:n+1]]) - 1 == n
print("PASS 6: double flips and independent offset forms and ratios")

# Section 1.4. Count fixed projective signs for every involution cycle
# type having at least one fixed row. The two parity families have t=1,2.
for n in range(5, 13):
    ones = (1 << n)-1
    d = n-1-int(n % 2 == 0)
    signs = {min(v, v ^ ones) for v in range(1 << n) if v.bit_count() % 2 == 0}
    for k in range((n-1)//2+1):
        t_real = n-2*k
        fixed = 0
        for v in signs:
            conj = v
            for j in range(k):
                conj = act(conj, (2*j, 2*j+1))
            fixed += (conj ^ v) in (0, ones)
        assert fixed == 2**(k+t_real-1-int(n % 2 == 0))
        assert fixed >= 2**(d//2)
        if t_real <= 2:
            assert fixed == 2**(d//2)
    if n % 2 == 0:
        poly = sp.Poly((-1)**(n//2)*T(n, sp.I*x), x)
        assert all(coeff >= 0 for coeff in poly.all_coeffs())
        assert poly.nth(2) > 0
print("PASS 7: fixed signs for real primitive steps and both target signatures")
