#!/usr/bin/env python3
"""
WALL_rankgrowth_checks.py -- step checks for notes/algebraic/Wall-Rank-Growth.md.

Pre-registered scope (AGENTS.md 5.2, proof-step checks only; time box one hour, actual
run time a few seconds).  No census and no search over fields or curves.  Each block
checks one written step of the note and prints PASS/FAIL.

  [1] Sharpness of Theorem RS: the Elliptic Shifts doubling identity
      w_e(U)^2 = x([2]U) - e on y^2 = X(X+1)(X+b), so that s = w_0(U) carries the two
      constant forms X^2+1 and X^2+b with witnesses that are functions on E
      (a witnessed row-separated family with m = 2).
  [2] Genus of Gamma_Q (fixed forms): g = 1 + 2^(m-1)(m-2), by Riemann-Hurwitz.
  [3] Moebius step (Theorem RS(c)): Q'(X) = (cX+d)^2 Q(mu(X)) is a sum of two squares of
      real linear forms with discriminant -4 q^2 (ad-bc)^2, so it stays non-degenerate,
      and the two forms stay coprime.
  [4] Transport inequality (Prop. P): examples attaining the bound
      m' <= 2 + (m-2)/d: creation of one form by a degree-2 map (m=0 -> m'=1) and
      transport of one form by a degree-3 map (m=1 -> m'=1), plus the integer bound.
  [5] Thresholds: Offset Gonality genus bound (1) with b=2 excludes genus <= 1 curves for
      D >= 9 and genus 0 for D >= 8; the gonality bound B(m), m = floor(D/4)-2.
  [6] The threshold of Theorem RS is not vacuous: for n = 4 (slots t_1..t_4 generic,
      parameter space (P^1)^4, which is rationally connected) a NON-constant
      non-degenerate form honest at every slot exists.  Built by one secant line
      through a point of a sign line on the quadric surface S_f (D = 4).
"""
import itertools
import sympy as sp

ok_all = True


def report(name, ok):
    global ok_all
    ok_all = ok_all and bool(ok)
    print(("PASS" if ok else "FAIL") + "  " + name)


# ---------------------------------------------------------------- [1]
X, y, b = sp.symbols('X y b')
cubic = X * (X + 1) * (X + b)
roots = [0, -1, -b]
# doubling on y^2 = cubic (a Weierstrass curve with a2 = 1+b, a4 = b, a6 = 0)
a2, a4 = 1 + b, b
lam = (3 * X**2 + 2 * a2 * X + a4) / (2 * y)
x2 = sp.simplify(lam**2 - a2 - 2 * X)
for idx, e in enumerate(roots):
    ep, epp = [r for j, r in enumerate(roots) if j != idx]
    w = ((X - e)**2 - (e - ep) * (e - epp)) / (2 * y)
    diff = sp.together(w**2 - (x2 - e))
    num = sp.numer(diff)
    num = sp.expand(num.subs(y**2, cubic))
    # reduce remaining powers of y using y^2 = cubic
    num = sp.expand(sp.Poly(num, y).as_expr())
    for _ in range(4):
        num = sp.expand(num.subs(y**2, cubic))
    report(f"[1] w_e^2 = x(2U) - e on y^2=X(X+1)(X+b), e = {e}", sp.simplify(num) == 0)
# hence with s = w_0: s^2 + 1 = w_{-1}^2 and s^2 + b = w_{-b}^2
print("      => s = w_0(U): s^2+1 and s^2+b are squares of functions on E (two constant forms)")

# ---------------------------------------------------------------- [2]
for m in range(1, 8):
    deg = 2**m
    # Riemann-Hurwitz for a (Z/2)^m-cover of P^1 branched at 2m points, index 2 each
    two_g_minus_2 = deg * (-2) + 2 * m * (deg // 2)
    g = sp.Rational(two_g_minus_2 + 2, 2)
    report(f"[2] m={m}: genus of Gamma_Q = {g} = 1 + 2^(m-1)(m-2)",
           g == 1 + sp.Rational(2**(m - 1)) * (m - 2))

# ---------------------------------------------------------------- [3]
a, bb, c, d, p, q, X = sp.symbols('a bb c d p q X')
Q = (X - p)**2 + q**2
mu = (a * X + bb) / (c * X + d)
Qp = sp.expand(sp.simplify((c * X + d)**2 * Q.subs(X, mu)))
sumsq = sp.expand(((a - p * c) * X + (bb - p * d))**2 + q**2 * (c * X + d)**2)
report("[3] (cX+d)^2 Q(mu X) = ((a-pc)X+(b-pd))^2 + q^2 (cX+d)^2", sp.simplify(Qp - sumsq) == 0)
A2, A1, A0 = [Qp.coeff(X, k) for k in (2, 1, 0)]
disc = sp.factor(A1**2 - 4 * A2 * A0)
report("[3] disc(Q') = -4 q^2 (ad - bc)^2", sp.simplify(disc + 4 * q**2 * (a * d - bb * c)**2) == 0)
# coprimality preserved: resultant of transforms = (ad-bc)^4 * Res(Q1,Q2) up to sign
p1, q1, p2, q2 = sp.symbols('p1 q1 p2 q2')
Q1 = (X - p1)**2 + q1**2
Q2 = (X - p2)**2 + q2**2
T1 = sp.expand(sp.simplify((c * X + d)**2 * Q1.subs(X, mu)))
T2 = sp.expand(sp.simplify((c * X + d)**2 * Q2.subs(X, mu)))
r_old = sp.resultant(Q1, Q2, X)
r_new = sp.resultant(T1, T2, X)
report("[3] Res(Q1',Q2') = (ad-bc)^4 Res(Q1,Q2)",
       sp.simplify(r_new - (a * d - bb * c)**4 * r_old) == 0)

# ---------------------------------------------------------------- [4]
x, cc = sp.symbols('x cc')
phi2 = (x**2 - cc) / (2 * x)
report("[4] creation, d=2: phi(x)^2 + c = ((x^2+c)/(2x))^2",
       sp.simplify(phi2**2 + cc - ((x**2 + cc) / (2 * x))**2) == 0)
phi3 = x * (x**2 - 3) / (3 * x**2 - 1)
report("[4] transport, d=3: phi(x)^2 + 1 = (x^2+1)^3/(3x^2-1)^2 = (x^2+1)*square",
       sp.simplify(phi3**2 + 1 - (x**2 + 1)**3 / (3 * x**2 - 1)**2) == 0)
# integer form of the bound: sum_j (d - |S_j|) <= 2d - 2 with disjoint S_j in [m]
okb = True
for dd in range(1, 9):
    for mm in range(0, 12):
        best = 0
        # maximal m' = max number of j with sum (d - s_j) <= 2d-2, sum s_j <= m, 0<=s_j<=d
        for mp in range(0, 30):
            need = mp * dd - min(mm, mp * dd)  # minimal sum (d - s_j) given sum s_j <= m
            if need <= 2 * dd - 2:
                best = mp
        if dd >= 2 and best > max(0, 2 + (mm - 2) // dd if mm >= 2 else (1 if mm <= 1 else 2)):
            okb = False
        if dd >= 2 and mm >= 2 and best > mm:
            okb = False
report("[4] for d>=2 and m>=2 the bound never allows m' > m; for m<=1 it allows m'<=1", okb)

# ---------------------------------------------------------------- [5]
def genus_lower(D, deg):
    # Offset Gonality (1), b = 2, worst case c = 2, h = 0: g - 1 >= (D-8)/4 * d
    return 1 + sp.Rational(D - 8, 4) * deg


rows = []
for D in range(7, 13):
    gmin = sp.ceiling(genus_lower(D, 1))
    rows.append((D, gmin))
report("[5] D=8: every curve meeting U_2 has genus >= 1", sp.ceiling(genus_lower(8, 1)) >= 1)
report("[5] D=9: every curve meeting U_2 has genus >= 2", sp.ceiling(genus_lower(9, 1)) >= 2)
print("      D, lower bound for the genus of a degree-1 curve (worst case):", rows)


def B(m):
    return m * (m + 1) + 2


tab = []
for n in (13, 17, 21, 25, 29, 41, 101):
    D = n - 1
    m = D // 4 - 2
    tab.append((n, m, B(m)))
print("      n, m=floor((n-1)/4)-2, B(m) (parameter curves of gonality < B(m) covered):", tab)
report("[5] n >= 17 covers all parameter curves of gonality <= 4 (B(2) = 8 > 4)", B((17 - 1) // 4 - 2) > 4)

# ---------------------------------------------------------------- [6]
t = sp.symbols('t1:5')
mu_ = []
for i in range(4):
    den = 1
    for l in range(4):
        if l != i:
            den *= (t[i] - t[l])
    mu_.append(1 / den)
# check annihilator property
ann = all(sp.simplify(sum(mu_[i] * t[i]**e for i in range(4))) == 0 for e in range(3))
report("[6] divided-difference weights annihilate 1, t, t^2", ann)
P0 = list(t)  # point of the sign line l_0 (beta = 0): w_i = t_i
found = None
for v in [(1, 1, 0, 0), (1, 2, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, -1, 0, 0), (0, 1, 1, 0)]:
    num = sum(mu_[i] * P0[i] * v[i] for i in range(4))
    den = sum(mu_[i] * v[i]**2 for i in range(4))
    lamv = sp.simplify(-2 * num / den)
    w = [sp.simplify(P0[i] + lamv * v[i]) for i in range(4)]
    # interpolate Q through (t_i, w_i^2), i = 1..3, check the 4th
    Xs = sp.symbols('Xs')
    Qint = sp.interpolate([(t[i], w[i]**2) for i in range(3)], Xs)
    Qint = sp.together(sp.expand(Qint))
    fourth = sp.simplify(Qint.subs(Xs, t[3]) - w[3]**2)
    if fourth != 0:
        continue
    Pq = sp.Poly(sp.numer(sp.together(Qint)), Xs)
    denq = sp.denom(sp.together(Qint))
    A2_, A1_, A0_ = [sp.simplify(Pq.coeff_monomial(Xs**k) / denq) for k in (2, 1, 0)]
    if A2_ == 0:
        continue
    pp = sp.simplify(-A1_ / (2 * A2_))
    qq2 = sp.simplify(A0_ / A2_ - pp**2)
    if qq2 == 0:
        continue
    # sample real point: positive definite and non-constant?
    sample = {t[0]: 0, t[1]: 1, t[2]: 3, t[3]: 7}
    sample2 = {t[0]: 0, t[1]: 2, t[2]: 3, t[3]: 11}
    vals = (qq2.subs(sample), qq2.subs(sample2), pp.subs(sample), pp.subs(sample2))
    found = (v, pp, qq2, vals, A2_.subs(sample))
    break
if found:
    v, pp, qq2, vals, lead = found
    print("      direction v =", v)
    print("      p  =", sp.factor(pp))
    print("      q^2 =", sp.factor(qq2))
    print("      q^2 at two sample points:", vals[0], vals[1], "; p at them:", vals[2], vals[3])
    report("[6] n=4: non-degenerate form, honest at all four generic slots, not constant",
           qq2 != 0 and (vals[0] != vals[1] or vals[2] != vals[3]))
else:
    report("[6] n=4 example found", False)

print()
print("ALL CHECKS PASSED" if ok_all else "SOME CHECK FAILED")
