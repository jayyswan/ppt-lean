"""Exact checks for Wall-Moving-Gonality.md.  Python 3, SymPy (tested 1.14).

[1] Repair of Helper Gonality Thm A: Y_i = e_i^2 + lam/(4 e_i^2), helper t = mu, lam = mu^2.
    Y_i + t is a square in Q(mu) for every i; weight b = 4; k_t = 2; configuration non-isotrivial.
[2] Theorem N2: over Q(mu), slots s_k (k = 1..N) with s^2+1 and s^2+lam both squares, lam nonconstant,
    from multiples of one point on E_a : Y^2 = (X+a)(X-2)(X+2), a = 4 lam - 2.
[3] Theorem N3: over the base Q(lam), slots s_k in Q(lam) with s^2 + a + mu a square in Q(mu), mu^2 = lam,
    from multiples of one point on Y^2 = (X-a)(X^2-4c), c = lam/4.
Infinite order of the generating points is certified separately by WALL_moving_gonality.gp
(specialisation: torsion sections specialise injectively on smooth fibres).
Run: python3 -O is NOT allowed (asserts are the checks).
"""
import itertools
import sympy as sp

mu, lam, X = sp.symbols('mu lam X')
N = 5  # multiples kP, k = 1..N, generated in [2], [3]


def is_square_ratfun(expr, var):
    """True iff expr is a square in Q(var) (expr assumed nonzero)."""
    num, den = sp.fraction(sp.together(sp.cancel(expr)))
    for part in (num * den,):  # num/den square iff num*den square
        c, facs = sp.factor_list(sp.Poly(part, var))
        if any(m % 2 for _, m in facs):
            return False
        r = sp.sqrt(sp.Rational(c))
        if not r.is_rational:
            return False
    return True


def crossratio(a, b, c, d):
    return sp.cancel((a - c) * (b - d) / ((a - d) * (b - c)))


def ell_add(P, Q, a2, a4, a6):
    """Chord-tangent on y^2 = x^3 + a2 x^2 + a4 x + a6 (affine points, no O handling needed here)."""
    (x1, y1), (x2, y2) = P, Q
    if sp.cancel(x1 - x2) == 0:
        assert sp.cancel(y1 - y2) == 0, 'P = -Q not expected'
        m = (3 * x1**2 + 2 * a2 * x1 + a4) / (2 * y1)
    else:
        m = (y2 - y1) / (x2 - x1)
    m = sp.cancel(m)
    x3 = sp.cancel(m**2 - a2 - x1 - x2)
    y3 = sp.cancel(-(y1 + m * (x3 - x1)))
    return (x3, y3)


# ---------------------------------------------------------------- [1]
def check1():
    es = list(range(1, 31))  # n = 30 slots
    Ys = [e**2 + lam / (4 * e**2) for e in es]
    for e, Y in zip(es, Ys):
        lhs = sp.expand(Y.subs(lam, mu**2) + mu)
        assert sp.simplify(lhs - (e + mu / (2 * e))**2) == 0
    assert len(set(Ys)) == len(Ys)
    cr = crossratio(*Ys[:4])
    assert sp.diff(cr, lam) != 0, 'configuration should be non-isotrivial'
    # psi = (X^2 + lam Z^2/4)/(X Z): weight a + deg B_1 = 2 + 2 = 4; A + t B = (X + mu/2)^2 (Z = 1)
    A, B = X**2 + lam / 4, X
    assert sp.expand((A + mu * B).subs(lam, mu**2) - (X + mu / 2)**2) == 0
    for e, Y in zip(es, Ys):
        assert sp.simplify((A / B).subs(X, e**2) - Y) == 0
    # Helper Gonality Thm A threshold at n = 30, b = 4: m = floor(30/8) - 2 = 1, B(1) = 4 > k_t*gamma = 2
    m = 30 // 8 - 2
    assert m == 1 and m * (m + 1) + 2 == 4 > 2 * 1
    print('[1] PASS  Helper Gonality Thm A fails at k_t=2: n=30, b=4, (T1) honest, cross-ratio nonconstant')


# ---------------------------------------------------------------- [2]
def slots_N2():
    u1 = mu
    v1 = mu + 2
    s1 = (u1 - 1 / u1) / 2
    lam_mu = sp.cancel(v1**2 - s1**2)
    a = sp.cancel(4 * lam_mu - 2)
    # quartic y^2 = u^4 + a u^2 + 1, y = 2 u w2 ; Weierstrass: X' = -2(y - u^2), Y' = 2u(2(y-u^2) - a)
    y1 = sp.cancel(2 * u1 * v1)
    T1 = y1 - u1**2
    P = (sp.cancel(-2 * T1), sp.cancel(2 * u1 * (2 * T1 - a)))
    a2, a4, a6 = a, -4, -4 * a
    assert sp.cancel(P[1]**2 - (P[0]**3 + a2 * P[0]**2 + a4 * P[0] + a6)) == 0
    pts = [P]
    for _ in range(N - 1):
        pts.append(ell_add(pts[-1], P, a2, a4, a6))
    slots = []
    for (xx, yy) in pts:
        u = sp.cancel(-yy / (2 * (xx + a)))
        yq = sp.cancel(-xx / 2 + u**2)
        s = sp.cancel((u - 1 / u) / 2)
        w1 = sp.cancel((u + 1 / u) / 2)
        w2 = sp.cancel(yq / (2 * u))
        assert sp.cancel(s**2 + 1 - w1**2) == 0
        assert sp.cancel(s**2 + lam_mu - w2**2) == 0
        slots.append(s)
        slots.append(-s)  # X -> -X preserves both even forms
    return lam_mu, slots, P, a


def check2():
    lam_mu, slots, P, a = slots_N2()
    assert sp.diff(lam_mu, mu) != 0
    assert len(set(slots)) == len(slots)  # includes s and -s; all 2N distinct
    cr = crossratio(*slots[:4])
    assert sp.diff(cr, mu) != 0
    # the moving form X^2 + lam: cross-ratio of roots {i, -i, i sqrt(lam), -i sqrt(lam)} is a nonconstant function of lam
    # (it equals ((1 - sqrt(lam))/(1 + sqrt(lam)))^2 up to the ordering), so the pair of forms is not projectively constant.
    for s in slots[:2]:  # the identities above already exhibit witnesses for all slots
        assert is_square_ratfun(s**2 + 1, mu) and is_square_ratfun(s**2 + lam_mu, mu)
    degs = [sp.degree(sp.fraction(s)[0], mu) for s in slots]
    print('[2] PASS  N2: %d distinct slots over Q(mu), forms X^2+1 and X^2+lam(mu) honest;' % len(slots),
          'lam =', sp.factor(lam_mu), '; numerator degrees', degs)
    print('          specialisation data for gp: a(mu) =', sp.factor(a), '; P =', [sp.factor(c) for c in P])


# ---------------------------------------------------------------- [3]
def slots_N3():
    b = 1
    e1 = sp.Integer(1)
    s1 = lam
    c = lam * b**2 / 4
    a = sp.cancel(e1**2 + c / e1**2 - s1**2)
    # quartic y^2 = e^4 - a e^2 + c, y = s e.  Weierstrass: x = -2(y - e^2), Y = 2e(a - x); curve Y^2=(x-a)(x^2-4c)
    y1 = s1 * e1
    x1 = sp.cancel(-2 * (y1 - e1**2))
    P = (x1, sp.cancel(2 * e1 * (a - x1)))
    a2, a4, a6 = -a, -4 * c, 4 * a * c
    assert sp.cancel(P[1]**2 - (P[0]**3 + a2 * P[0]**2 + a4 * P[0] + a6)) == 0
    pts = [P]
    for _ in range(N - 1):
        pts.append(ell_add(pts[-1], P, a2, a4, a6))
    slots = []
    for (xx, YY) in pts:
        e = sp.cancel(YY / (2 * (a - xx)))
        y = sp.cancel(-xx / 2 + e**2)
        s = sp.cancel(y / e)
        # s^2 + a + mu = (e + b mu/(2e))^2 in Q(mu), lam = mu^2
        lhs = (s**2 + a).subs(lam, mu**2) + mu
        rhs = (e + b * mu / (2 * e)).subs(lam, mu**2)**2
        assert sp.cancel(lhs - rhs) == 0
        slots.append(s)
    return a, slots, P, c


def check3():
    a, slots, P, c = slots_N3()
    assert len(set(slots)) == len(slots)
    Ys = [sp.cancel(s**2) for s in slots]
    assert len(set(Ys)) == len(Ys)
    cr = crossratio(*Ys[:4])
    assert sp.diff(cr, lam) != 0
    # helper t = a + mu has degree 2 over Q(lam); its conjugate a - mu also works (mu -> -mu)
    for s in slots[:2]:  # witnesses for all slots were exhibited in slots_N3
        assert is_square_ratfun((s**2 + a).subs(lam, mu**2) + mu, mu)
        assert is_square_ratfun((s**2 + a).subs(lam, mu**2) - mu, mu)
    print('[3] PASS  N3: %d distinct square slots Y=s^2 in Q(lam), helper t = a + sqrt(lam) of degree 2,' % len(slots),
          '(T1) honest; a =', sp.factor(a))
    print('          specialisation data for gp: c = lam/4, a =', sp.factor(a), '; P =', [sp.factor(x) for x in P])


if __name__ == '__main__':
    import time
    for f in (check1, check2, check3):
        t0 = time.time(); f(); print('          (%.1f s)' % (time.time() - t0))
    print('ALL PASS')
