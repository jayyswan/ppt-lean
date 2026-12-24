#!/usr/bin/env python3
"""WALL_escape_checks.py -- proof-step checks for notes/algebraic/Wall-Toolkit-Escape.md (2026-12-23).

All checks are exact (sympy).  They check elementary steps quoted in the note:
  (1) arc length of y = c x^3:  s(X) = (X/3) sqrt(1+9c^2X^4) + (2/3) int_0^X dx/sqrt(1+9c^2x^4);
  (2) Hermite criterion for a quartic R (speed^2 of a cubic Bezier):
      sqrt(R) dt = d((t/3+b) sqrt R) + const*dt/sqrt(R)  <=>  R = alpha (t+3b)^4 + beta;
  (3) for a general quartic R the exact part A(t) sqrt(R) of sqrt(R) dt always has A = t/3 + a0,
      so the exact part f = A sqrt(R) is never constant (deg f = 6 on the speed cover);
  (4) offset speed: with the LEFT unit normal n = (-y',x')/|gamma'| and signed curvature kappa = theta'/|gamma'|,
      gamma_d' = (1 - d*kappa) gamma', so |gamma_d'| = |gamma'| - d*theta' (when 1 - d*kappa > 0),
      theta' = (x'y''-y'x'')/(x'^2+y'^2).  Offsetting to the right replaces d by -d.  Hence
      ds_offset = ds -+ d*dtheta: same speed cover, same exact part, plus a log (third-kind) term.
      (A first version of this script used the factor 1 + d*kappa with the left normal; that sign was wrong.)
"""
import sympy as sp

t, X, x, c, b, d = sp.symbols('t X x c b d', real=True)
ok = True

# (1)
s = X/3*sp.sqrt(1+9*c**2*X**4)
lhs = sp.diff(s, X) + sp.Rational(2, 3)/sp.sqrt(1+9*c**2*X**4)
r1 = sp.simplify(lhs - sp.sqrt(1+9*c**2*X**4))
print("(1) y=cx^3 arc-length identity residual:", r1)
ok &= (r1 == 0)

# (2) 4R - (t+3b) R' = const  (equivalent to sqrt R = d/dt((t/3+b)sqrt R) + k/sqrt R)
r = sp.symbols('r0:5')
R = sum(r[i]*t**i for i in range(5))
k = sp.symbols('k')
expr = sp.expand(R - (sp.Rational(1, 3)*R + (t/3+b)*sp.diff(R, t)/2) - k)
sol = sp.solve(sp.Poly(expr, t).all_coeffs(), list(r[:4]) + [k], dict=True)
print("(2) solutions of R - d/dt-part = k:", sol)
Rsol = sp.factor(R.subs(sol[0]))
print("    R =", Rsol)
chk = sp.simplify(sp.expand(R.subs(sol[0]) - (r[4]*(t+3*b)**4 + (R.subs(sol[0]) - r[4]*(t+3*b)**4).subs(t, -3*b))))
print("    R - r4 (t+3b)^4 is constant:", sp.simplify(sp.diff(R.subs(sol[0]) - r[4]*(t+3*b)**4, t)) == 0)
ok &= sp.simplify(sp.diff(R.subs(sol[0]) - r[4]*(t+3*b)**4, t)) == 0

# (3) general quartic: R = A' R + A R'/2 + (c0 + c1 t + c2 t^2), A = a1 t + a0
a0, a1, c0, c1, c2 = sp.symbols('a0 a1 c0 c1 c2')
A = a1*t + a0
eq = sp.expand(R - (sp.diff(A, t)*R + A*sp.diff(R, t)/2) - (c0 + c1*t + c2*t**2))
sol3 = sp.solve(sp.Poly(eq, t).all_coeffs(), [a1, a0, c0, c1, c2], dict=True)
print("(3) exact part A(t) for general quartic R:", {kk: sp.simplify(v) for kk, v in sol3[0].items() if kk in (a1, a0)})
ok &= sp.simplify(sol3[0][a1] - sp.Rational(1, 3)) == 0

# (4) offsets
xf, yf = sp.Function('x')(t), sp.Function('y')(t)
xp, yp = sp.diff(xf, t), sp.diff(yf, t)
sp_ = sp.sqrt(xp**2 + yp**2)
nx, ny = -yp/sp_, xp/sp_
gx, gy = xf + d*nx, yf + d*ny
gxp, gyp = sp.diff(gx, t), sp.diff(gy, t)
theta_p = (xp*sp.diff(yf, t, 2) - yp*sp.diff(xf, t, 2))/(xp**2 + yp**2)
# gamma_d' = (1 - d*kappa) gamma'  with kappa = theta'/|gamma'|  (left normal)
fac = 1 - d*theta_p/sp_
r4x = sp.simplify(gxp - fac*xp)
r4y = sp.simplify(gyp - fac*yp)
print("(4) gamma_d' - (1-d kappa) gamma' =", r4x, r4y)
ok &= (r4x == 0 and r4y == 0)
print("    hence |gamma_d'| = |gamma'| (1 - d kappa) = |gamma'| - d theta'   (1 - d kappa > 0, left offset)")
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
