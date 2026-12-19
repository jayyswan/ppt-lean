"""Exact proof checks for notes/algebraic/Wall-Offset-Ampleness.md.

Run with Python 3 and SymPy. No floating point or field census.
"""
import sympy as sp

t, p, q, a, b, R, w = sp.symbols("t p q a b R w", real=True)
u = sp.Matrix([t, -1])
T = sp.Matrix([1, t])
A = sp.Matrix([[1, 0], [p, q]])
Q = (t - p)**2 + q**2
G = sp.Matrix([2*a*t + sp.Rational(3, 2)*b*t**2, a*t**2+b*t**3])
H = A * A.T * u / sp.sqrt(Q)
N = u / sp.sqrt(1+t*t)


def zero(expr):
    assert sp.simplify(expr) == 0, expr


def zero_vector(v):
    for e in v:
        zero(e)


zero((A.T*u).dot(A.T*u) - Q)
zero((A.T*u).dot(A.inv()*T))
zero_vector(G.diff(t) - (2*a+3*b*t)*T)
zero_vector(H.diff(t) - q**2*T/Q**sp.Rational(3, 2))
zero_vector(N.diff(t) - T/(1+t*t)**sp.Rational(3, 2))
zero(H[1] - (p*t-p*p-q*q)/sp.sqrt(Q))
zero(N.dot(N) - 1)
zero(-N[0]/N[1] - t)
print("PASS: symbolic affine-offset displacement, derivatives and inverse slope")

# Two ellipse terms can cancel the velocity. The final point is already rational.
# Verify finite vanishing orders for both the line and the recovery circle.
Z = H.subs({p: 3, q: 1}) - 2*H.subs({p: 3, q: 2})
D = sp.Matrix([0, 3])
W = Z + 5*N
zero_vector(Z.subs(t, 3) - D)
zero_vector(Z.diff(t).subs(t, 3))
assert W[0].diff(t).subs(t, 3) > 0
delta = W-D
zero((-delta[0]/delta[1]).subs(t, 3) - 3)
for name, expr, order in (("line", Z[1]-3, 3), ("circle", delta.dot(delta)-25, 4)):
    leading = sp.expand(sp.series(expr.subs(t, 3+w), w, 0, order+1).removeO())
    assert leading.coeff(w, order) != 0 and leading == leading.coeff(w, order)*w**order
    print(f"PASS: singular endpoint, {name} leading term {leading}")

# General projective forms include the case of infinity (zero first coefficient).
x, y, r, s, c, d = sp.symbols("x y r s c d")
m = (x*t+y)/(r*t+s)
mz = (x*(-d)+y*c)/(r*(-d)+s*c)  # form c*t+d, point [-d:c]
zero(m - mz - (x*s-y*r)*(c*t+d)/((r*t+s)*(s*c-r*d)))
# Test all cyclic gaps including a gap through infinity, and infinity as an anchor.
for points in ([-7, -4, 0, 2, 5], [-7, -4, 0, 2, 5, sp.oo]):
    def form(z, value):
        if value == sp.oo:
            return sp.Integer(0 if z == sp.oo else 1)
        return sp.Integer(1) if z == sp.oo else value-z

    for i, left in enumerate(points):
        right = points[(i+1) % len(points)]
        others = [z for z in points if z not in (left, right)]
        signs = {sp.sign(form(left, z)*form(right, z)) for z in others}
        assert len(signs) == 1 and 0 not in signs
        sign = -signs.pop()
        negative = {sign*form(left, z)/form(right, z) for z in others}
        assert len(negative) == len(others) and max(negative) < 0
        interior = (right-1 if left == sp.oo else left+1 if right == sp.oo or left > right
                    else sp.Rational(left+right, 2))
        assert sign*form(left, interior)/form(right, interior) > 0
print("PASS: projective ratio identity and cyclic real-parameter cases")

# A split etale algebra. The signs can vary independently between factors.
# Conjugation fixes the formal generator t. Norm descent must work in every factor.
data = [(3, -2), (2, -3), (-6, 1), (-1, 6)]
samples = [(j*j-k*k, j+sp.I*k) for j, k in data]
f = sp.prod(t-root for root, _ in samples).expand()
v = sp.interpolate(samples, t)
fac = 2+sp.I
v *= fac
scale = fac**2
norm = sp.expand(v*sp.conjugate(v)/sp.sqrt(scale*sp.conjugate(scale)).simplify())
zero(sp.rem(sp.expand(v**2-scale*(t-12*sp.I)), f, t))
zero(sp.rem(sp.expand(norm**2-(t*t+144)), f, t))
for root, _ in samples:
    assert norm.subs(t, root) > 0
print("PASS: norm descent after splitting, including nonreal projective rescaling")


# Local sign identities used for all n >= 5. A mixed triple and its 3-cycle
# differ in a pair. A constant triangle sign rules out antisymmetric edges.
from itertools import product

for bits in product((0, 1), repeat=3):
    weight = sum(x != y for x, y in zip(bits, bits[1:] + bits[:1]))
    assert weight == (0 if len(set(bits)) == 1 else 2)
for reverse, triangle in product((-1, 1), repeat=2):
    if reverse**3*triangle == triangle:
        assert reverse == 1
        assert triangle**3*triangle == 1
a1, ai, aj, c1i, c1j, cij = sp.symbols("a1 ai aj c1i c1j cij", nonzero=True)
# With c_1i c_1j c_ij = a_1 a_i a_j, the error vanishes modulo c_ij^2 = a_i a_j.
zero((c1i*c1j/a1 - cij).subs(c1j, a1*ai*aj/(c1i*cij)).subs(ai, cij**2/aj))
# For n=2k+1, Norm(b w^2) * b w^2 has explicit square root b^(k+1) Norm(w) w.
k = sp.symbols("k", integer=True, positive=True)
normw = sp.Symbol("normw")
zero(b**(2*k+1)*normw**2 * b*w**2 - (b**(k+1)*normw*w)**2)
print("PASS: mixed triple, sign consistency, pair reconstruction and odd norm")
