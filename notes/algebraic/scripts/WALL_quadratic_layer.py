"""Checks for notes/algebraic/Wall-Quadratic-Layer.md (Lemma Q1 and Remark Q2).

Lemma Q1: for a rational quadratic rho(x) = x^2 + p x + r, Delta = p^2 - 4r, and s in K,
  Y + x == (w0 + w1 x)^2  (mod rho)   with Y = s^2
iff w1 != 0, w0 = (1 + p w1^2)/(2 w1) and (2 w1 s)^2 = Delta w1^4 + 2 p w1^2 + 1.

Checked symbolically (SymPy), plus a planted exact example in a field of degree 4 and a
split (Delta square) example reproducing two rational shifts.
"""
import sympy as sp

x, s, w, p, r, w0 = sp.symbols('x s w p r w0')
Y = s**2
rho = x**2 + p*x + r
Delta = p**2 - 4*r

# [1] remainder of Y + x - (w0 + w x)^2 modulo rho, coefficientwise
rem = sp.rem(sp.expand(Y + x - (w0 + w*x)**2), rho, x)
c1 = sp.expand(rem.coeff(x, 1))
c0 = sp.expand(rem.coeff(x, 0))
# c1 = 1 - 2 w0 w + p w^2 ; c0 = Y - w0^2 + r w^2
assert sp.simplify(c1 - (1 - 2*w0*w + p*w**2)) == 0
assert sp.simplify(c0 - (Y - w0**2 + r*w**2)) == 0
w0sol = (1 + p*w**2)/(2*w)
c0sub = sp.together(c0.subs(w0, w0sol))
num = sp.expand(sp.numer(c0sub))
target = sp.expand(-((2*w*s)**2 - (Delta*w**4 + 2*p*w**2 + 1)))
assert sp.simplify(num - target) == 0 or sp.simplify(num + target) == 0
print("[1] Lemma Q1 identity: Y+x == (w0+w x)^2 mod rho  <=>  (2ws)^2 = Delta w^4 + 2p w^2 + 1: ok")

# [2] planted example: choose rational p, r with Delta nonsquare, w algebraic, s = sigma/(2w)
#     and verify s^2 + t is a square in Q(s, t) exactly, for both roots t of rho.
pv, rv = sp.Rational(-7), sp.Rational(5)          # rho = x^2 - 7x + 5, roots (7 +- sqrt 29)/2 > 0
Dv = pv**2 - 4*rv                                  # 29, not a square
wv = sp.sqrt(2) + 1                                # w in Q(sqrt 2)
sigma2 = sp.expand(Dv*wv**4 + 2*pv*wv**2 + 1)
sigma = sp.sqrt(sigma2)
sv = sigma/(2*wv)
for t in sp.solve(rho.subs({p: pv, r: rv}), x):
    w0v = (1 + pv*wv**2)/(2*wv)
    lhs = sp.nsimplify(sp.expand(sv**2 + t))
    rhs = sp.expand((w0v + wv*t)**2)
    assert sp.simplify(lhs - rhs) == 0
    assert t.evalf() > 0
print("[2] planted example (p,r)=(-7,5), w=1+sqrt2: s^2+t = (w0+w t)^2 for both conjugate shifts: ok")

# [3] Delta a square: rho splits, two rational shifts honest at once (Elliptic Shifts shape)
pv, rv = sp.Rational(-5), sp.Rational(6)           # rho = (x-2)(x-3)
Dv = pv**2 - 4*rv                                  # 1
wv = sp.Rational(3, 7)
sigma2 = Dv*wv**4 + 2*pv*wv**2 + 1
# planted: Y = sigma2/(4 w^2); check Y + 2, Y + 3 are squares of w0 + 2w, w0 + 3w
Yv = sigma2/(4*wv**2)
w0v = (1 + pv*wv**2)/(2*wv)
for t in (2, 3):
    assert sp.simplify(Yv + t - (w0v + wv*t)**2) == 0
print("[3] split case Delta=1: Y+2 and Y+3 both squares (two rational shifts, ES shape): ok")

# [4] distinct pairs at one s use distinct w: equal w forces w^2 rational
D1, D2, p1, p2 = sp.symbols('D1 D2 p1 p2')
diff = sp.expand((D1*w**4 + 2*p1*w**2 + 1) - (D2*w**4 + 2*p2*w**2 + 1))
assert sp.factor(diff) == sp.factor(w**2*((D1 - D2)*w**2 + 2*(p1 - p2)))
print("[4] same (s,w) for two pairs forces (D1-D2) w^2 = 2(p2-p1), i.e. w^2 rational: ok")
print("All checks passed.")
