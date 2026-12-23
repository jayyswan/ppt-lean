"""Exact checks of the algebraic identities used in notes/algebraic/Wall-Fresh-Mechanisms.md.

Each check is a polynomial or rational-function identity, verified with SymPy (simplify to 0).
  (1) Joukowski form of honesty (section 2b): s = p + q(u - 1/u)/2  =>  (s-p)^2 + q^2 = (q(u+1/u)/2)^2.
  (2) Pigeonhole step of Prop. J2 (section 4.3): with t = 1/(s-x1), w = 1/(x-x1),
      (x - s)(x1 - s) = (s - x1)^2 (x - x1) (w - t).
  (3) Moebius step reused from Nearby Poles section 4: for m(X) = c(X-z1)/(X-z2),
      m(s) - m(z) = c (s-z)(z1-z2) / ((s-z2)(z-z2)).
  (4) x - T image of a conjugate pair (Prop. J1): (zeta - T)(conj(zeta) - T) = (T-p)^2 + q^2.
  (5) Moebius transfer of a positive definite form (Prop. C2): for g(X) = (aX+b)/(cX+d),
      (g(s)-P)^2 + Q2 = [ (a s + b - P(c s + d))^2 + Q2 (c s + d)^2 ] / (c s + d)^2,
      and the numerator is again (positive multiple of) a positive definite form in s.
  (6) Odd torsion is 2-divisible (Prop. J3): R = (m+1)R - mR = 2 * ((m+1)/2) R when mR = 0, m odd
      (integer bookkeeping only, checked for m = 1..99).
"""
import sympy as sp

s, p, q, u, x, x1, c, z, z1, z2, T = sp.symbols('s p q u x x1 c z z1 z2 T')
a, b, cc, d, P, Q2 = sp.symbols('a b cc d P Q2')
ok = True

# (1)
s1 = p + q*(u - 1/u)/2
e1 = sp.simplify((s1 - p)**2 + q**2 - (q*(u + 1/u)/2)**2)
print('(1) Joukowski:', e1); ok &= (e1 == 0)

# (2)
t = 1/(s - x1); w = 1/(x - x1)
e2 = sp.simplify((x - s)*(x1 - s) - (s - x1)**2*(x - x1)*(w - t))
print('(2) pigeonhole:', e2); ok &= (e2 == 0)

# (3)
m = lambda X: c*(X - z1)/(X - z2)
e3 = sp.simplify(m(s) - m(z) - c*(s - z)*(z1 - z2)/((s - z2)*(z - z2)))
print('(3) Moebius shift:', e3); ok &= (e3 == 0)

# (4)
zeta = p + sp.I*q
e4 = sp.expand((zeta - T)*(sp.conjugate(zeta) - T) - ((T - p)**2 + q**2))
e4 = sp.simplify(e4.subs({sp.conjugate(p): p, sp.conjugate(q): q}))
print('(4) x-T pair:', e4); ok &= (e4 == 0)

# (5)
g = (a*s + b)/(cc*s + d)
num = (a*s + b - P*(cc*s + d))**2 + Q2*(cc*s + d)**2
e5 = sp.simplify((g - P)**2 + Q2 - num/(cc*s + d)**2)
print('(5) Moebius transfer:', e5); ok &= (e5 == 0)
# numerator as a quadratic in s: leading coefficient (a - P cc)^2 + Q2 cc^2 > 0 and
# discriminant = -4 Q2 (a d - b cc)^2 < 0 when Q2 > 0, ad - bc != 0: positive definite.
A2 = sp.expand(num).coeff(s, 2); A1 = sp.expand(num).coeff(s, 1); A0 = sp.expand(num).coeff(s, 0)
disc = sp.factor(sp.expand(A1**2 - 4*A2*A0))
print('    leading coeff:', sp.factor(A2), ' discriminant:', disc)
ok &= (sp.simplify(disc + 4*Q2*(a*d - b*cc)**2) == 0)

# (6)
ok6 = all(((mm + 1) - mm == 1) and ((mm + 1) % 2 == 0) for mm in range(1, 100, 2))
print('(6) odd torsion bookkeeping m=1..99:', ok6); ok &= ok6

print('ALL CHECKS PASS' if ok else 'SOME CHECK FAILED')
