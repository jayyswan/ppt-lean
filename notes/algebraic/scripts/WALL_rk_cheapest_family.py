"""Cheapest partner family (Wall-Rational-Kernels-Partners.md §7), 2027-01-01, Claude.

Family: partner slope s = c t with c in K (same slope up to a constant), terms in the classes
rho_i, gamma_j = g_j rho_i with g_j in A = K[X]/F and
        g_j^2 = (X + b_i)(c^2 X + beta_j)        (shift curve C_i, genus 1+(n-3)2^(n-2)).
Crossing conditions (per class i, in A):
        sum_{j in J_i} K_j c (X+b_i)/g_j = h_i,      lam * sum_{j in J_i} K_j beta_j (X+b_i)/g_j = h_i b_i,
partner W(s) = diag(1, lam) sum_j K_j V_{beta_j}(s)  (signs of g_j at the chosen root absorbed in K_j).

Part 1 [exact + numerical check]: n = 2, F = X^2 - 6X + 7, b = (2,3), c = 1, K = Q.
  Parametrise the conics C_i through the trivial point beta = b_i, pick 5 shifts per class,
  solve the linear system over Q for K_j, h_2 with lam = 2, then check W(t*) = Z(t*) numerically
  at the real root X* = 3 + sqrt 2 and transversality.
Part 2 [exact]: n = 3, F = X^3 - 6X^2 + 9X - 1, b_1 = 2: search small rational beta with
  (X+2)(X+beta) a square in the cubic field A (points of the genus-1 curve C_1 besides beta=2).
"""
import itertools
import sympy as sp
import mpmath as mp

X, u = sp.symbols('X u')


def alg(Fp):
    Fp = sp.Poly(Fp, X)

    def red(e):
        return sp.Poly(sp.expand(e), X).rem(Fp)

    return Fp, red


print("== Part 1: n = 2 ==")
F2, red2 = alg(X**2 - 6 * X + 7)
bs = [2, 3]
c = sp.Integer(1)
lam = sp.Integer(2)


def conic_points(b, count):
    """points (beta, g) with g^2 = (X+b)(c^2 X + beta) in A, g = g0 + g1 X, via lines
    through the trivial point g = c(X+b), beta = c^2 b."""
    g0, g1, be = sp.symbols('g0 g1 be')
    lhs = red2((g0 + g1 * X)**2 - (X + b) * (c**2 * X + be))
    e0 = lhs.coeff_monomial(1)
    e1 = lhs.coeff_monomial(X)
    besol = sp.solve(e1, be)[0]
    con = sp.expand(e0.subs(be, besol))           # conic in g0, g1
    P0 = (c * b, c)                                # trivial point
    pts = []
    for m in [sp.Rational(p, q) for q in range(1, 6) for p in range(-9, 10)]:
        sol = sp.solve(con.subs({g0: P0[0] + u, g1: P0[1] + m * u}), u)
        for uu in sol:
            if uu == 0:
                continue
            G0, G1 = P0[0] + uu, P0[1] + m * uu
            B = sp.simplify(besol.subs({g0: G0, g1: G1}))
            if B > 0 and B != c**2 * b and all(B != q[0] for q in pts):
                pts.append((B, G0 + G1 * X))
        if len(pts) >= count:
            break
    return pts


terms = []   # (class i, beta, g)
for i, b in enumerate(bs):
    pts = [(c**2 * b, c * (X + b))] + conic_points(b, 4)
    for B, g in pts:
        assert red2(g**2 - (X + b) * (c**2 * X + B)).is_zero, (b, B, g, red2(g**2 - (X + b) * (c**2 * X + B)))
        terms.append((i, B, g))
print("shifts per class:", [[str(t[1]) for t in terms if t[0] == i] for i in range(2)])

# inverses in A
def inv2(e):
    e = red2(e).as_expr()
    # solve (e)(p0 + p1 X) = 1 mod F
    p0, p1 = sp.symbols('p0 p1')
    r = red2(e * (p0 + p1 * X) - 1)
    s = sp.solve([r.coeff_monomial(1), r.coeff_monomial(X)], [p0, p1])
    return s[p0] + s[p1] * X

Ks = sp.symbols('K0:%d' % len(terms))
h2 = sp.Symbol('h2')
hh = [sp.Integer(1), h2]
eqs = []
for i, b in enumerate(bs):
    sx = sum(Ks[j] * c * (X + b) * inv2(g) for j, (ii, B, g) in enumerate(terms) if ii == i) - hh[i]
    sy = lam * sum(Ks[j] * B * (X + b) * inv2(g) for j, (ii, B, g) in enumerate(terms) if ii == i) - hh[i] * b
    for e in (sx, sy):
        r = red2(e)
        eqs += [r.coeff_monomial(1), r.coeff_monomial(X)]
sol = sp.linsolve(eqs, list(Ks) + [h2])
sol = list(sol)[0]
free = sorted(set().union(*[sp.sympify(v).free_symbols for v in sol]), key=str)
print("solution space: free parameters", free)
subs = {f: sp.Integer(1) for f in free}
vals = [sp.simplify(sp.sympify(v).subs(subs)) for v in sol]
Kv, h2v = vals[:-1], vals[-1]
print("h2 =", h2v, " K =", Kv)

# numerical check at the real root X* = 3 + sqrt2, t* = sqrt X*
mp.mp.dps = 40
Xs = 3 + mp.sqrt(2)
ts = mp.sqrt(Xs)
rho = [1 / mp.sqrt(Xs + b) for b in bs]
Zx = ts * (rho[0] + mp.mpf(sp.N(h2v, 50)) * rho[1])
Zy = -(bs[0] * rho[0] + bs[1] * mp.mpf(sp.N(h2v, 50)) * rho[1])
s_star = mp.mpf(sp.N(c, 50)) * ts
Wx = Wy = mp.mpf(0)
drawn = []
for (i, B, g), K in zip(terms, Kv):
    gval = mp.mpf(sp.N(g.subs(X, 3 + sp.sqrt(2)), 50))
    gam_alg = gval * rho[i]                 # the element gamma_j at the crossing
    gam_pos = mp.sqrt(s_star**2 + mp.mpf(sp.N(B, 50)))
    assert abs(abs(gam_alg) - gam_pos) < mp.mpf(10)**-30
    Kd = mp.mpf(sp.N(K, 50)) * mp.sign(gam_alg)   # drawn weight (positive square root)
    drawn.append(Kd)
    Wx += Kd * s_star / gam_pos
    Wy += -lam * Kd * mp.mpf(sp.N(B, 50)) / gam_pos
print("|W(s*) - Z(t*)| =", mp.nstr(mp.sqrt((Wx - Zx)**2 + (Wy - Zy)**2), 5))
print("slopes at the crossing: Z", mp.nstr(ts, 8), " W", mp.nstr(lam * s_star, 8), "(transversal if different)")
# isolation: Jacobian of (s,t) -> W(s) - Z(t) at the crossing
def Wfun(sv):
    x = sum(Kd * sv / mp.sqrt(sv**2 + mp.mpf(sp.N(B, 50))) for (i, B, g), Kd in zip(terms, drawn))
    y = sum(-lam * Kd * mp.mpf(sp.N(B, 50)) / mp.sqrt(sv**2 + mp.mpf(sp.N(B, 50))) for (i, B, g), Kd in zip(terms, drawn))
    return mp.matrix([x, y])
def Zfun(tv):
    r = [1 / mp.sqrt(tv**2 + b) for b in bs]
    hv = mp.mpf(sp.N(h2v, 50))
    return mp.matrix([tv * (r[0] + hv * r[1]), -(bs[0] * r[0] + bs[1] * hv * r[1])])
dW = mp.diff(lambda v: Wfun(v)[0], s_star), mp.diff(lambda v: Wfun(v)[1], s_star)
dZ = mp.diff(lambda v: Zfun(v)[0], ts), mp.diff(lambda v: Zfun(v)[1], ts)
print("det[W'(s*), -Z'(t*)] =", mp.nstr(dW[0] * (-dZ[1]) - dW[1] * (-dZ[0]), 6))

print("\n== Part 2: n = 3, shift curve C_1 = {beta: (X+2)(X+beta) square in A} ==")
F3, red3 = alg(X**3 - 6 * X**2 + 9 * X - 1)
print("F irreducible over Q:", sp.Poly(X**3 - 6 * X**2 + 9 * X - 1, X).is_irreducible,
      " real roots:", [sp.N(r, 6) for r in sp.real_roots(sp.Poly(X**3 - 6 * X**2 + 9 * X - 1))])
y = sp.Symbol('y')


def is_square_in_A3(e):
    """e in Q[X]/F3: square iff y^2 - e has a root in A, i.e. the minimal polynomial of e
    (degree 3 here) composed with y^2 factors with a cubic factor."""
    e = red3(e).as_expr()
    # characteristic polynomial of multiplication by e
    M = sp.zeros(3, 3)
    for k in range(3):
        col = red3(e * X**k)
        for r in range(3):
            M[r, k] = col.coeff_monomial(X**r)
    ch = sp.Poly(M.charpoly(y).as_expr().subs(y, y**2), y)
    return any(sp.degree(f, y) == 3 for f, _ in sp.factor_list(ch.as_expr())[1])


found = []
cands = sorted({sp.Rational(p, q) for q in range(1, 13) for p in range(1, 121)}, key=lambda r: (r.q, r.p))
for B in cands:
    if B == 2:
        continue
    if is_square_in_A3((X + 2) * (X + B)):
        found.append(B)
print("beta != 2 with (X+2)(X+beta) in A^2, height <= 120/12:", found)
