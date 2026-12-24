#!/usr/bin/env python3
"""Exact identities behind Elliptic Shifts Theorem 1 (audit, 2026-12-23).

Usage:  python3 -I AUDIT_es_algebra.py        (SymPy; a few seconds)

Checks, for notes/algebraic/Audit-Elliptic-Shifts.md §1:
  [A1] formula (4) of Wall-Elliptic-Shifts.md: for y^2=(X-e)(X-e')(X-e''), U=(X,y), y!=0,
       w_e(U)=((X-e)^2-(e-e')(e-e''))/(2y) satisfies w_e(U)^2 = x([2]U) - e  (all three roots, generic e's);
       x([2]U) is computed independently from the chord-tangent law;
  [A2] E_d: y^2=X(X+d)(X+bd) is the quadratic twist of E: y^2=X(X+1)(X+b) by d
       ((X,Y) on d Y^2 = X(X+1)(X+b)  <->  (dX, d^2 Y) on E_d);
  [A3] c4, Delta of E and E_d (Weierstrass invariants from a1..a6, not from the note's formulas);
       reduction of E mod a prime dividing b: node at (0,0) with tangent slopes +-1 (split);
  [A4] with A=d, B=bd: Y=x([2]U)=w_0^2, Y+A=w_{-A}^2, Y+B=w_{-B}^2, the three witnesses in the field of U;
       B/A=b; A,B>0 and A<B when d>0, b>1;
  [A5] on the positive branch X>0,y>0: w_0 -> -inf as X->0+, -> +inf as X->oo, continuous (only s=w_0 is
       prescribed; w_{-A}=(X^2+2AX+AB)/(2y) and w_{-B} are positive there by inspection);
  [A6] link to Wall-Quadratic-Layer Lemma Q1, split case: (w,sigma)=(X/y,(X^2-AB)/((X+A)(X+B))) lies on
       sigma^2=Delta w^4+2 p w^2+1 with p=-(A+B), Delta=(A-B)^2, and sigma/(2w)=w_0(U); the Q1 witness
       w0+w1*t at t=A,B equals w_{-A}, w_{-B};
  [A7] a numeric instance: a rational point (non-integral x, so of infinite order by Nagell-Lutz) on a twist
       gives Y, Y+A, Y+B squares in Q (sanity check of signs; not part of any proof);
  [A8] Theorem 2 interface, spot check of §§3-4 for (n,k) in {(9,5),(10,5),(10,7),(11,6),(12,7),(13,8)} and random
       monic D: deg E <= k-1; G_a = E + a R_* + a^2/4 with leading coefficient a; R_* independent of the
       coefficients of D of degree < n-k; [Z^{k-1}]E has slope -1 in the coefficient of Z^{n-k-1}; first norm
       identity (7) at every root -t of G_a; coefficientwise limit of G_{u^{2k}}(-u^2 T)/u^{4k} is (-1)^k T^k + 1/4.
"""
import sympy as sp

X, y, e1, e2, e3, d, b, A, B = sp.symbols('X y e1 e2 e3 d b A B')


def double_x(f, Xv, yv):
    """x-coordinate of [2](Xv,yv) on y^2=f(X), f monic cubic, by the tangent line."""
    a2 = sp.Poly(f, X).coeff_monomial(X**2)
    lam = sp.diff(f, X).subs(X, Xv) / (2 * yv)
    return sp.simplify(lam**2 - a2 - 2 * Xv)


def reduce_mod_curve(expr, f):
    """Replace y^2 by f(X) in a rational function of X,y (numerator and denominator)."""
    num, den = sp.fraction(sp.together(expr))
    def red(p):
        p = sp.Poly(sp.expand(p), y)
        out = 0
        for (k,), c in p.terms():
            out += c * (f**(k // 2)) * y**(k % 2)
        return sp.expand(out)
    return red(num), red(den)


ok = True
# [A1]
f = (X - e1) * (X - e2) * (X - e3)
x2 = double_x(sp.expand(f), X, y)
for (e, ep, epp) in [(e1, e2, e3), (e2, e1, e3), (e3, e1, e2)]:
    w = ((X - e)**2 - (e - ep) * (e - epp)) / (2 * y)
    n, dn = reduce_mod_curve(w**2 - (x2 - e), sp.expand(f))
    good = sp.simplify(n) == 0
    ok &= good
    print('[A1] w_e^2 = x([2]U) - e for e =', e, ':', good)

# [A2]
E = X * (X + 1) * (X + b)
Ed = X * (X + d) * (X + b * d)
Yv = sp.symbols('Yv')
lhs = (d**2 * Yv)**2 - Ed.subs(X, d * X)          # on E_d at (dX, d^2 Y)
twist = d * Yv**2 - E                              # d Y^2 = E(X)
good = sp.expand(lhs - d**3 * twist) == 0
ok &= good
print('[A2] (X,Y) on dY^2=X(X+1)(X+b)  ->  (dX,d^2Y) on E_d:', good)


# [A3]
def invariants(a1, a2, a3, a4, a6):
    b2 = a1**2 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    D = -b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    return sp.factor(c4), sp.factor(D)


c4E, DE = invariants(0, 1 + b, 0, b, 0)
c4Ed, DEd = invariants(0, d * (1 + b), 0, d**2 * b, 0)
print('[A3] E  : c4 =', c4E, ' Delta =', DE)
print('[A3] E_d: c4 =', c4Ed, ' Delta =', DEd)
good = sp.simplify(c4E - 16 * (1 - b + b**2)) == 0 and sp.simplify(DE - 16 * b**2 * (b - 1)**2) == 0 \
    and sp.simplify(c4Ed - d**2 * c4E) == 0 and sp.simplify(DEd - d**6 * DE) == 0
ok &= good
print('[A3] c4(E)=16(1-b+b^2), Delta(E)=16 b^2 (b-1)^2, c4(E_d)=d^2 c4(E), Delta(E_d)=d^6 Delta(E):', good)
red = sp.expand(E.subs(b, 0))                       # reduction mod a prime dividing b
print('[A3] E mod (prime | b): y^2 =', sp.factor(red), '; singular point (0,0); tangent cone y^2 = X^2 (slopes +-1, split):',
      sp.expand(red).coeff(X, 2) == 1 and sp.expand(red).coeff(X, 1) == 0 and sp.expand(red).coeff(X, 0) == 0)

# [A4]
fd = sp.expand(X * (X + A) * (X + B))
x2d = double_x(fd, X, y)
w0 = (X**2 - (0 + A) * (0 + B)) / (2 * y)                 # e=0, e'=-A, e''=-B
wA = ((X + A)**2 - (-A - 0) * (-A + B)) / (2 * y)         # e=-A, e'=0, e''=-B
wB = ((X + B)**2 - (-B - 0) * (-B + A)) / (2 * y)         # e=-B, e'=0, e''=-A
checks = [reduce_mod_curve(w0**2 - x2d, fd)[0], reduce_mod_curve(wA**2 - (x2d + A), fd)[0],
          reduce_mod_curve(wB**2 - (x2d + B), fd)[0]]
good = all(sp.simplify(c) == 0 for c in checks)
ok &= good
print('[A4] Y=x([2]U)=w_0^2, Y+A=w_{-A}^2, Y+B=w_{-B}^2 on y^2=X(X+A)(X+B):', good)
print('[A4] with A=d, B=bd: B/A =', sp.simplify((b * d) / d), '; A>0, B-A = d(b-1) > 0 for d>0, b>1')

# [A5]
yplus = sp.sqrt(X * (X + A) * (X + B))
w0p = (X**2 - A * B) / (2 * yplus)
pos = {A: 3, B: 7}
l0 = sp.limit(w0p.subs(pos), X, 0, '+')
linf = sp.limit(w0p.subs(pos), X, sp.oo)
good = (l0 == -sp.oo and linf == sp.oo)
ok &= good
print('[A5] positive branch, A=3,B=7: lim_{X->0+} w_0 =', l0, ', lim_{X->oo} w_0 =', linf, ':', good)
# generic sign of the limits: numerator -> -AB<0 while y->0+ ; numerator ~ X^2, y ~ X^{3/2}
print('[A5] generic: w_0 ~ -AB/(2 sqrt(AB X)) at 0+, w_0 ~ sqrt(X)/2 at oo (A,B>0)')

# [A6]
p, Dl = -(A + B), (A - B)**2
wq = X / y
sig = (X**2 - A * B) / ((X + A) * (X + B))
n6, _ = reduce_mod_curve(sig**2 - (Dl * wq**4 + 2 * p * wq**2 + 1), fd)
n6b, _ = reduce_mod_curve(sig / (2 * wq) - w0, fd)
w1 = wq
w0q = (1 + p * w1**2) / (2 * w1)
n6c, _ = reduce_mod_curve((w0q + w1 * A) - wA, fd)
n6d, _ = reduce_mod_curve((w0q + w1 * B) - wB, fd)
good = all(sp.simplify(t) == 0 for t in (n6, n6b, n6c, n6d))
ok &= good
print('[A6] Lemma Q1 split fibre: (X/y,(X^2-AB)/((X+A)(X+B))) on sigma^2=Delta w^4+2pw^2+1, sigma/(2w)=w_0,'
      ' and w0+w1*A=w_{-A}, w0+w1*B=w_{-B}:', good)

# [A7] numeric sanity: E_d over Q with b=2: search small twist d with a rational point
from fractions import Fraction as Fr
found = None
for dd in range(1, 60):
    for Xn in range(1, 400):
        for Xd in (1, 4, 9, 16, 25):
            Xv = Fr(Xn, Xd)
            val = Xv * (Xv + dd) * (Xv + 2 * dd)
            num, den = val.numerator, val.denominator
            rn, rd = sp.integer_nthroot(num, 2), sp.integer_nthroot(den, 2)
            if rn[1] and rd[1] and num != 0:
                found = (dd, Xv, Fr(rn[0], rd[0]))
                break
        if found:
            break
    if found:
        break
dd, Xv, yv = found
Av, Bv = dd, 2 * dd
s = (Xv**2 - Av * Bv) / (2 * yv)
rA = ((Xv + Av)**2 + Av * (Bv - Av)) / (2 * yv)
rB = ((Xv + Bv)**2 + Bv * (Av - Bv)) / (2 * yv)
Yd = s * s
good = (Yd + Av == rA * rA) and (Yd + Bv == rB * rB)
ok &= good
print(f'[A7] d={dd}, U=({Xv},{yv}) on y^2=X(X+{Av})(X+{Bv}): s={s}, Y=s^2={Yd}, Y+A=({rA})^2, Y+B=({rB})^2:', good)

# [A8] Theorem 2 interface (spot check, §§3-4 of the audited note): for random monic D of degree n and k in range (5),
# R_* = polynomial part of sqrt(D H) at infinity, E = R_*^2 - D H has degree <= k-1, G_a = R^2 - D H = E + a R_* + a^2/4
# has leading coefficient a; R_* does not depend on the coefficients of D of degree < n-k; [Z^{k-1}]E moves with slope -1
# in the coefficient of Z^{n-k-1}; the norm identities (7) hold at a root -t of G_a and at Y.
import random
Z, a_, c_ = sp.symbols('Z a c')
random.seed(20261223)
def Rstar_of(DH, k):
    # polynomial part of sqrt(DH) for monic DH of degree 2k: match coefficients from the top
    R = Z**k
    for j in range(k - 1, -1, -1):
        cj = sp.symbols('cj')
        trial = sp.expand((R + cj * Z**j)**2 - DH)
        sol = sp.solve(sp.Poly(trial, Z).coeff_monomial(Z**(k + j)), cj)
        R = R + sol[0] * Z**j
    return sp.expand(R)
for (n, k) in [(9, 5), (10, 5), (10, 7), (11, 6), (12, 7), (13, 8)]:
    p_ = n % 2
    r = k - (n + 1) // 2
    h = sp.prod([Z - j for j in range(1, r + 1)]) if r > 0 else sp.Integer(1)
    H = sp.expand(Z**p_ * h**2)
    D = sp.expand(Z**n + sum(sp.Rational(random.randint(-9, 9), random.randint(1, 4)) * Z**i for i in range(n)))
    Rs = Rstar_of(sp.expand(D * H), k)
    E_ = sp.expand(Rs**2 - D * H)
    G = sp.expand((Rs + a_ / 2)**2 - D * H)
    c1 = sp.degree(E_, Z) <= k - 1
    c2 = sp.expand(G - (E_ + a_ * Rs + a_**2 / 4)) == 0 and sp.Poly(G, Z).LC() == a_
    D2 = sp.expand(D + c_ * Z**(n - k - 1) + 7 * Z**0)            # move two low coefficients
    Rs2 = Rstar_of(sp.expand(D2 * H), k)
    E2 = sp.expand(Rs2**2 - D2 * H)
    c3 = sp.expand(Rs2 - Rs) == 0
    c4 = sp.expand(sp.Poly(E2, Z).coeff_monomial(Z**(k - 1)) - sp.Poly(E_, Z).coeff_monomial(Z**(k - 1)) + c_) == 0
    # norms (7): for a root Z0 = -t of G_a: t^{pn}(-1)^n D(-t) = t^{p(n-1)} (R(-t)/h(-t))^2  <=>  R^2 = D H at Z0
    tt = sp.symbols('tt')
    lhs = tt**(p_ * n) * (-1)**n * D.subs(Z, -tt)
    rhs = tt**(p_ * (n - 1)) * ((Rs + a_ / 2).subs(Z, -tt) / h.subs(Z, -tt))**2
    diff = sp.together(lhs - rhs)
    num = sp.numer(diff)
    c5 = sp.rem(sp.Poly(sp.expand(num), tt), sp.Poly(sp.expand(G.subs(Z, -tt)), tt)).is_zero
    # limit of G_{u^{2k}}(-u^2 T)/u^{4k} as u -> oo is (-1)^k T^k + 1/4
    u, T = sp.symbols('u T', positive=True)
    Gu = sp.expand(G.subs(a_, u**(2 * k)).subs(Z, -u**2 * T) / u**(4 * k))
    lim = sp.expand(sp.limit(Gu, u, sp.oo)) if False else sp.expand(sum(sp.limit(term, u, sp.oo) for term in sp.Add.make_args(Gu)))
    c6 = sp.expand(lim - ((-1)**k * T**k + sp.Rational(1, 4))) == 0
    good = all([c1, c2, c3, c4, c5, c6])
    ok &= good
    print(f'[A8] (n,k)=({n},{k}): deg E<=k-1 {c1}; G_a=E+aR*+a^2/4, LC=a {c2}; R* indep. of low coeffs {c3}; '
          f'slope -1 {c4}; norm (7) at roots {c5}; limit (-1)^k T^k+1/4 {c6}')
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
