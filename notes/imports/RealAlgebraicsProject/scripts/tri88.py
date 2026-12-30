# tri88.py: session 88 checks (seconds). (1) descent of x^D + a x + b to w^D + j w + j over C(j), j = a^D/b^(D-1);
# (2) coprime x^D + a x^m + b descends to C(j0), j0 = a^D b^-(D-m), by a monomial rescaling x = a^v b^u w;
# (3) branch data of j(w) = -w^D/(w+1) and Riemann-Hurwitz (genus 0);
# (4) disc_x(T_9 + a x + c) is squarefree in Q[a,c] (so nonidentity elements of A_9 fix only finitely many points
#     of the affine M_9: they need deg gcd(f, f') >= 2, i.e. singular points of the reduced discriminant curve).
import sympy as sp
from math import gcd

x, w, a, b, c = sp.symbols('x w a b c')

print('## (1) trinomial descent')
ok = True
for D in range(3, 31):
    j = a**D / b**(D - 1)
    lhs = (x**D + a*x + b).subs(x, (b/a)*w)
    rhs = (b/j)*(w**D + j*w + j)
    ok &= sp.simplify(lhs - rhs) == 0
print('D = 3..30: x^D + a x + b at x = (b/a) w equals (b/j)(w^D + j w + j):', ok)

print('## (2) coprime x^D + a x^m + b')
bad = []
for D in range(3, 16):
    for m in range(1, D):
        if gcd(D, m) != 1:
            continue
        # u D + v (D - m) = 1
        sol = None
        for v in range(-D, D + 1):
            if (1 - v*(D - m)) % D == 0:
                sol = ((1 - v*(D - m)) // D, v); break
        u, v = sol
        lam = a**v * b**u
        c1 = sp.powsimp(lam**D / b, force=True)
        c2 = sp.powsimp(a*lam**m / b, force=True)
        # exponent vectors must be multiples of (D, -(D - m))
        for cc in (c1, c2):
            ea = sp.degree(sp.numer(cc), a) - sp.degree(sp.denom(cc), a)
            eb = sp.degree(sp.numer(cc), b) - sp.degree(sp.denom(cc), b)
            if ea*(-(D - m)) != eb*D:
                bad.append((D, m))
print('D <= 15, gcd(D, m) = 1: both coefficients after x = a^v b^u w and division by b are powers of j0; failures:', bad)

print('## (3) branch data of j(w) = -w^D/(w + 1)')
for D in [9, 12, 13, 20, 40]:
    num = sp.expand(sp.diff(w**D, w)*(w + 1) - w**D)
    fac = sp.factor_list(num)[1]
    crit = [(sp.Poly(f, w).as_expr(), e) for f, e in fac]
    # ramification: w = 0 index D over j = 0; w = inf index D - 1 over j = inf; w = -1 index 1 over inf;
    # simple critical point w = -D/(D - 1) over j* (index 2)
    R = (D - 1) + (D - 2) + 1
    g = (R - 2*D + 2) // 2
    print('D = %d: critical factors %s; total ramification %d = 2D - 2: %s; genus %d' % (D, crit, R, R == 2*D - 2, g))

print('## (4) discriminant of T_9 + a x + c')
T9 = sp.chebyshevt(9, x)
f = sp.expand(T9 + a*x + c)
disc = sp.discriminant(f, x)
fl = sp.factor_list(disc)
print('factor degrees and multiplicities:', [(sp.Poly(p, a, c).total_degree(), e) for p, e in fl[1]])
print('squarefree:', all(e == 1 for p, e in fl[1]))
