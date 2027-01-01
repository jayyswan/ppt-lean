"""Check of Arya's degree-4 scalar-multiplier construction (2027-01-01, checked by Claude).

For a primitive element a of a quartic algebra A = Q[a]/f, seek v^2 = lam (1 + u a), v in A.
Normalise v = A + B a + a^2 + r a^3.  Claim: the a^2, a^3 coefficients of v^2 are linear in A,
only one of them is quadratic in B; eliminating A leaves one quadratic in B over Q(r); then
lam, u lie in Q(r)(sqrt(disc)), and small negative r gives real positive u near u = 0.

Part 1 [exact]: structure for a general monic quartic f = a^4 + p3 a^3 + p2 a^2 + p1 a + p0.
Part 2 [exact + numerical]: instance f = a^4 - 4a^2 + a + 1 (totally real, S4?), r = -1/10, -1/50,
  -1/200: disc > 0, both B-roots, u, lam, and the exact identity v^2 = lam(1 + u a) in A.
"""
import sympy as sp

a, A_, B_, r = sp.symbols('a A B r')
p0, p1, p2, p3 = sp.symbols('p0 p1 p2 p3')


def coeffs_mod(expr, f):
    rem = sp.Poly(sp.expand(expr), a).rem(sp.Poly(f, a))
    return [sp.expand(rem.coeff_monomial(a**k)) for k in range(4)]


print("== Part 1: general monic quartic ==")
fg = a**4 + p3 * a**3 + p2 * a**2 + p1 * a + p0
c = coeffs_mod((A_ + B_ * a + a**2 + r * a**3)**2, fg)
for k in (2, 3):
    print(f"c{k}: degree in A = {sp.degree(c[k], A_)}, degree in B = {sp.degree(c[k], B_)}")
Asol = sp.solve(c[3], A_)
print("c3 solved for A (unique, linear):", len(Asol) == 1)
quad = sp.factor(sp.numer(sp.together(c[2].subs(A_, Asol[0]))))
print("after eliminating A, c2 has degree in B:", sp.degree(quad, B_))
print("coefficient of c3 in A:", sp.factor(sp.Poly(c[3], A_).coeff_monomial(A_)))

print("\n== Part 2: f = a^4 - 4a^2 + a + 1 ==")
f = a**4 - 4 * a**2 + a + 1
print("irreducible:", sp.Poly(f, a).is_irreducible, " real roots:",
      [sp.N(x, 5) for x in sp.real_roots(sp.Poly(f, a))],
      " discriminant:", sp.factorint(sp.discriminant(f, a)))
c = coeffs_mod((A_ + B_ * a + a**2 + r * a**3)**2, f)
Aexpr = sp.solve(c[3], A_)[0]
qB = sp.numer(sp.together(c[2].subs(A_, Aexpr)))
disc_r = sp.factor(sp.discriminant(sp.Poly(qB, B_).as_expr(), B_))
print("discriminant in B as a function of r:", disc_r)
for rv in [sp.Rational(-1, 10), sp.Rational(-1, 50), sp.Rational(-1, 200), sp.Rational(1, 10)]:
    q = sp.Poly(qB.subs(r, rv), B_)
    D = sp.discriminant(q.as_expr(), B_)
    roots = sp.solve(q.as_expr(), B_)
    out = []
    for Bv in roots:
        Av = sp.simplify(Aexpr.subs({r: rv, B_: Bv}))
        cc = coeffs_mod((Av + Bv * a + a**2 + rv * a**3)**2, f)
        lam = sp.simplify(cc[0])
        u = sp.simplify(cc[1] / cc[0])
        ok = all(sp.simplify(cc[k]) == 0 for k in (2, 3))
        out.append((sp.N(u, 8), sp.N(lam, 8), ok))
    print(f"r={rv}: disc {sp.N(D, 6)} (squarefree part {sp.factorint(sp.Rational(D).p * sp.Rational(D).q)}),"
          f" (u, lam, c2=c3=0): {out}")

print("\n== Part 3: the quadratic extension is Q(sqrt(f(1/r))) for a general monic quartic ==")
c = coeffs_mod((A_ + B_ * a + a**2 + r * a**3)**2, fg)
Aexpr = sp.solve(c[3], A_)[0]
qB = sp.numer(sp.together(c[2].subs(A_, Aexpr)))
D = sp.factor(sp.discriminant(sp.Poly(qB, B_).as_expr(), B_))
rev = sp.expand(r**4 * fg.subs(a, 1 / r))
print("disc_B =", D)
print("disc_B / (r^4 f(1/r)) =", sp.factor(sp.cancel(D / rev)))
