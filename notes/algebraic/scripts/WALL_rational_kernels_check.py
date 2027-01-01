"""Checks for notes/algebraic/Wall-Rational-Kernels-Review.md (2027-01-01, Claude).

Part A  [exact]  identities (1)-(3) of Wall-Rational-Kernels.md, the b_j range,
                 the mixed coefficient of an arbitrary conic, arc-length additivity.
Part B  [exact]  size of the Q-orbit of the crossing point p* = Z(t*) for an n=2
                 instance (minimal polynomial of a primitive coordinate).
Part C  [numerical] heuristic test (AGENTS.md 5.2(a)): does the note's symmetric
                 two-term partner W(s) pass through the orbit of p* over R?
                 Dimension of the solution set (Jacobian rank).

Run: python3 notes/algebraic/scripts/WALL_rational_kernels_check.py
"""
import random
import sympy as sp
import mpmath as mp

t, X, s = sp.symbols('t X s', real=True)
b = sp.symbols('b', positive=True)

print("== Part A: identities ==")
# V_b and its derivative
V = sp.Matrix([t, -b]) / sp.sqrt(t**2 + b)
dV = sp.simplify(V.diff(t) - b * sp.Matrix([1, t]) / (t**2 + b)**sp.Rational(3, 2))
print("V_b' = b(1,t)/(t^2+b)^(3/2):", dV == sp.zeros(2, 1))
# squared length
sq = sp.simplify((V.T * V)[0] - (1 + b * (b - 1) / (t**2 + b)))
print("|V_b|^2 = 1 + b(b-1)/(t^2+b):", sq == 0)

# (1)-(2) for a random cubic and shifts, including a shift in (0,1)
def check_partial_fractions(F, bs):
    n = sp.degree(F, X)
    D = sp.prod([X + bj for bj in bs])
    c = sp.LC(F, X)
    a = [F.subs(X, -bj) / sp.diff(D, X).subs(X, -bj) for bj in bs]
    ok1 = sp.simplify(F / D - c - sum(aj / (X + bj) for aj, bj in zip(a, bs))) == 0
    d = [aj / (bj * (bj - 1)) for aj, bj in zip(a, bs)]
    Vsq = [(t**2 + bj**2) / (t**2 + bj) for bj in bs]
    lhs = c - sum(d) + sum(dj * v for dj, v in zip(d, Vsq))
    ok2 = sp.simplify(lhs - (F / D).subs(X, t**2)) == 0
    return ok1, ok2

F3 = X**3 - 7 * X**2 + 3 * X + 5
print("(1),(2) with b_j=2,3,5:", check_partial_fractions(F3, [2, 3, 5]))
print("(1),(2) with b_j=1/2,3,5 (b<1 allowed):",
      check_partial_fractions(F3, [sp.Rational(1, 2), 3, 5]))
# b=1 is the only excluded positive value: |V_1|^2 == 1 identically
print("b=1 gives constant length:", sp.simplify((V.T * V)[0].subs(b, 1)) == 1)

# (3) and the mixed coefficient of an arbitrary conic, n = 2
h1, h2, b1, b2 = sp.symbols('h1 h2 b1 b2', positive=True)
r1, r2 = sp.symbols('r1 r2')  # r_i = 1/sqrt(t^2+b_i), kept as symbols
Zx = t * (h1 * r1 + h2 * r2)
Zy = -(h1 * b1 * r1 + h2 * b2 * r2)
g = sp.symbols('g20 g11 g02 g10 g01 g00')
G = g[0] * Zx**2 + g[1] * Zx * Zy + g[2] * Zy**2 + g[3] * Zx + g[4] * Zy + g[5]
Gp = sp.Poly(sp.expand(G), r1, r2)
mixed = sp.factor(Gp.coeff_monomial(r1 * r2))
print("conic: coefficient of r1*r2 =", mixed)
# circle centred at origin: g20=g02=1, g11=0 -> 2 h1 h2 (t^2 + b1 b2), as in (3)
print("  centred circle case:", sp.factor(mixed.subs({g[0]: 1, g[1]: 0, g[2]: 1})))
lin1 = sp.factor(Gp.coeff_monomial(r1))
lin2 = sp.factor(Gp.coeff_monomial(r2))
print("conic: coefficients of r1, r2 =", lin1, "|", lin2)

# arc length additivity: Z' = (1,t) * sum h_i b_i r_i^3
R1 = 1 / sp.sqrt(t**2 + b1)
R2 = 1 / sp.sqrt(t**2 + b2)
Zfull = sp.Matrix([t * (h1 * R1 + h2 * R2), -(h1 * b1 * R1 + h2 * b2 * R2)])
dZ = sp.simplify(Zfull.diff(t) - sp.Matrix([1, t]) * (h1 * b1 * R1**3 + h2 * b2 * R2**3))
print("Z' = (1,t) sum h_i b_i (t^2+b_i)^(-3/2):", dZ == sp.zeros(2, 1))

print("\n== Part B: orbit of p* for n=2 ==")
# F(X) = X^2 - 6X + 7, roots 3 +- sqrt(2) > 0; shifts b=2,3; weights h=1,2
Xs = 3 + sp.sqrt(2)
ts = sp.sqrt(Xs)
pr1 = 1 / sp.sqrt(Xs + 2)
pr2 = 1 / sp.sqrt(Xs + 3)
px = ts * (pr1 + 2 * pr2)
py = -(2 * pr1 + 6 * pr2)
xi = sp.Symbol('xi')
mpx = sp.minimal_polynomial(px, xi)
mpy = sp.minimal_polynomial(py, xi)
mprim = sp.minimal_polynomial(px + 3 * py, xi)
print("deg minpoly x(p*) =", sp.degree(mpx, xi), " y(p*) =", sp.degree(mpy, xi),
      " x+3y =", sp.degree(mprim, xi))
print("  (16 = 2 roots x 2 signs of t x 4 signs of (r1,r2): full orbit)")

print("\n== Part C: symmetric two-term partner through the orbit (numerical) ==")
mp.mp.dps = 30
Xr = [3 + mp.sqrt(2), 3 - mp.sqrt(2)]
B1, B2 = 2, 3


def orbit_points(h2v):
    pts = []
    for Xv in Xr:
        tv = mp.sqrt(Xv)
        q1, q2 = 1 / mp.sqrt(Xv + B1), 1 / mp.sqrt(Xv + B2)
        for eps in (1, -1):  # representatives mod the Klein group
            pts.append((tv * (q1 + h2v * eps * q2), -(B1 * q1 + h2v * B2 * eps * q2)))
    return pts


def residual(v, signs):
    h2v, a, e, k2, be1, be2 = v[:6]
    ss = v[6:]
    out = []
    for (pxv, pyv), sv, sg in zip(orbit_points(h2v), ss, signs):
        w1 = 1 / mp.sqrt(sv**2 + be1**2)   # beta_j = be_j^2 > 0
        w2 = 1 / mp.sqrt(sv**2 + be2**2)
        out.append(a * sv * (w1 + k2 * sg * w2) - pxv)
        out.append(-e * (be1**2 * w1 + k2 * sg * be2**2 * w2) - pyv)
    return out


random.seed(1)
found = []
for trial in range(400):
    signs = [random.choice((1, -1)) for _ in range(4)]
    v0 = [random.uniform(-3, 3) for _ in range(6)] + [random.uniform(-3, 3) for _ in range(4)]
    # 8 equations, 10 unknowns: freeze be1, be2 at the random start (fibre of dim 0)
    be1, be2 = v0[4], v0[5]
    if abs(be1) < 0.2 or abs(be2) < 0.2 or abs(abs(be1) - abs(be2)) < 0.1:
        continue

    def f8(*w):
        vv = list(w[:4]) + [be1, be2] + list(w[4:])
        return residual(vv, signs)
    try:
        sol = mp.findroot(f8, v0[:4] + v0[6:], tol=1e-20, maxsteps=60)
    except Exception:  # singular Jacobian or no convergence from this start
        continue
    sol = [sol[i] for i in range(8)]
    res = max(abs(r) for r in f8(*sol))
    if res < 1e-15 and min(abs(sol[0]), abs(sol[1]), abs(sol[2]), abs(sol[3])) > 1e-3:
        # h2 != 0 (two active terms in Z), a, e, k2 != 0 (W nondegenerate, two terms)
        found.append((signs, [float(be1), float(be2)], [float(x) for x in sol]))
print("nondegenerate real solutions found (fixed beta, random signs):", len(found))
for fsol in found[:3]:
    print("  signs", fsol[0], "beta_sqrt", [round(x, 4) for x in fsol[1]],
          "h2,a,e,k2 =", [round(x, 6) for x in fsol[2][:4]])
# Jacobian rank of the full 8x10 system at the first solution
if found:
    signs, (be1, be2), sol = found[0]
    v = [mp.mpf(x) for x in sol[:4]] + [mp.mpf(be1), mp.mpf(be2)] + [mp.mpf(x) for x in sol[4:]]
    J = mp.matrix(8, 10)
    hstep = mp.mpf('1e-12')
    base = residual(v, signs)
    for j in range(10):
        vj = list(v)
        vj[j] += hstep
        rj = residual(vj, signs)
        for i in range(8):
            J[i, j] = (rj[i] - base[i]) / hstep
    sv = mp.svd_r(J, compute_uv=False)
    print("singular values of the 8x10 Jacobian:", [mp.nstr(x, 3) for x in sv])
