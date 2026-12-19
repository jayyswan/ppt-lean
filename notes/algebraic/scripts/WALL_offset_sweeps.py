"""Exact checks of the proofs in notes/algebraic/Wall-Offset-Sweeps.md.

Run with Python 3 and SymPy. These are proof-step checks, not a search for fields.
"""
from itertools import combinations, product
from math import comb, gcd
import sympy as s

x, y, t, a, c, A, Z = s.symbols("x y t a c A Z")
T = s.chebyshevt
Q = s.Rational


def zero(expr):
    assert s.cancel(s.expand(expr)) == 0, expr


# Sections 2-3. On unramified underlying sheets, inertia acts by translations
# in the product of projective sign groups. Test that simultaneous flips at
# other entries never hide a single nontrivial entry.
for size in range(1, 5):
    for signs in product(range(2), repeat=size):
        if any(signs):
            for lifts in product(range(2), repeat=size):
                assert tuple(sgn ^ lift for sgn, lift in zip(signs, lifts)) != lifts

# A real offset cut, expressed in a rational parameter on the unit circle.
# W = (2u,u^2), N = (u,-1)/w, R = W_x + 11 N_x.
u = 2*t/(1-t*t)
w = (1+t*t)/(1-t*t)
zero(w*w-u*u-1)
R = s.cancel(2*u + 11*u/w)
num, den = s.fraction(R)
assert s.gcd(num, den) == 1
levels = set()
for k in range(1, 6):
    point = Q(k, 7)
    level = R.subs(t, point)
    poly = s.Poly(num - level*den, t)
    assert poly.degree() == 4 and poly.is_sqf
    assert s.diff(u, t).subs(t, point) != 0
    levels.add(level)
assert len(levels) == 5
print("PASS: selected sheets and five regular levels of an actual offset cut")

# Section 4. Count cycles on subsets directly, independently of genus bound.
def count_cycles(S, perm):
    unseen = set(S)
    cycles = 0
    while unseen:
        cycles += 1
        v = next(iter(unseen))
        while v in unseen:
            unseen.remove(v)
            v = tuple(sorted(perm[j] for j in v))
    return cycles


for m in range(7, 15):
    for b in range(2, m-1):
        subsets = list(combinations(range(m), b))
        D = len(subsets)
        tau = [1, 0] + list(range(2, m))
        rot = list(range(1, m)) + [0]
        loss = D - count_cycles(subsets, tau)
        cycles = count_cycles(subsets, rot)
        assert loss == comb(m-2, b-1)
        assert m*cycles <= D*gcd(m, b)
        rh = (m-1)*loss-D-cycles
        assert rh % 2 == 0 and rh > 0
        assert m*rh >= D*(b*(m-b)-gcd(m, b)-m)
        assert b*(m-b)-gcd(m, b) >= 2*(m-3)
print("PASS: transposition and infinity cycle counts, genus bounds for 7 <= m <= 14")

# Norm via the full etale algebra, even with split fibres.
r1, r2, r3, i, j = s.symbols("r1 r2 r3 i j")
g = (x-r1)*(x-r2)*(x-r3)
zero(s.resultant(g, (i-x)*(j-x), x) - g.subs(x, i)*g.subs(x, j))
zero(s.cancel(g/(x-r1)) - (x-r2)*(x-r3))
print("PASS: product of pair norms and deletion of one sheet")

# Sections 6-7. Z denotes T_n(iX), A denotes aX or a(1+2X^2).
# g0 = g / 2^(4n-1). Before division the required square has factor 8.
even = T(4, Z) + 8*(1-2*c)*A**2 + 8*c**2-1
odd = T(4, Z) - 8*(1-2*c)*A**2 + 8*c**2-1
zero(even.subs(Z, A) - 8*(A**2-c)**2)
zero(odd.subs(Z, s.I*A) - 8*(A**2+c)**2)
# Check the complete substitutions at small orders, independent of local tests.
for n in (5, 9, 12):
    ax = a*(1+2*x*x) if n % 2 else a*x
    F = s.expand(T(n, s.I*x)/(s.I if n % 2 else 1) - ax)
    G = s.expand((odd if n % 2 else even).subs({Z:T(n, s.I*x), A:ax}))
    assert s.Poly(G, x).LC() == 2**(4*n-1)
    W = Q(1, 2**(2*n-2))*(ax*ax + (c if n % 2 else -c))
    zero(s.rem(G/2**(4*n-1) - W*W, F, x))
    h_arg = T(4 if n % 2 else 2, y)
    H = T(n if n % 2 else 2*n, h_arg) - 4*(1-2*c)*a*a*(h_arg+1)+8*c*c-1
    zero(G.subs(x, s.I*y)-H)
print("PASS: both symbolic forced norms, monic factors and cosine readouts")

# In F_7 compute U_k(x)=T_k(i x)/i^k and its x-derivative by recurrence.
# U_(k+1) = 2x U_k + U_(k-1). Normalization has factor 1 for k = 0 mod 4
# and gives T_k(i x)/i for k = 1 mod 4.
def cheb_mod7(k, z):
    prev, cur, dprev, dcur = 1, z, 0, 1
    for _ in range(k):
        prev, cur, dprev, dcur = cur, (2*z*cur+prev) % 7, dcur, (2*cur+2*z*dcur+dprev) % 7
    return prev % 7, dprev % 7


squares = {r*r % 7 for r in range(7)}
assert squares == {0, 1, 2, 4}
# Repeating a full pair of values and derivatives proves period by recurrence.
for z in (3, 4, 6):
    for k in (0, 1):
        assert cheb_mod7(k+336, z) == cheb_mod7(k, z)
assert cheb_mod7(12, 1)[0] == 1 and cheb_mod7(13, 1)[0] == 1
# A period of 12 for values at 1 suffices; confirm vanishing derivative by
# the recurrence through the full period for derivatives, 12*7.
for k in (0, 1):
    assert cheb_mod7(k+84, 1) == cheb_mod7(k, 1)
for n in range(12, 85, 12):
    z, av, cv = 1, 3, 6
    v, dv = cheb_mod7(4*n, z)
    assert (v+8*(1-2*cv)*av**2*z*z+8*cv**2-1) % 7 == 0
    assert (dv+16*(1-2*cv)*av**2*z) % 7 != 0
    fv = (cheb_mod7(n, z)[0]-av*z)*pow(2, 1-n, 7) % 7
    assert fv not in squares
print("PASS: all n = 0 mod 12, opposite norm is nonsquare at the Hensel root")

n, av, cv = 337, 2, 5
for z, deriv in [(3, 5), (6, 2)]:
    v, dv = cheb_mod7(n, z)
    assert (v-av*(1+2*z*z)) % 7 == 0
    assert (dv-4*av*z) % 7 == deriv
z = 4
v, dv = cheb_mod7(4*n, z)
assert (v-8*(1-2*cv)*av**2*(1+2*z*z)**2+8*cv**2-1) % 7 == 0
assert (dv-64*(1-2*cv)*av**2*z*(1+2*z*z)) % 7 == 4
assert (3-z)*(6-z) % 7 == 5 and 5 not in squares
print("PASS: all n = 1 mod 336, simple roots 3, 6, 4 and pair residue 5 mod 7")

