"""D9 over P, session 2: the Bezier x Bezier engine Z_K in node form.
(notes/beyond-octics/D9-session-2.md)

Normalise the first Bezier to the nodal cubic N: (x, y) = (W^2, W^3 - W), node at W = +-1,
implicit equation F1 = y^2 - x (x-1)^2.  A monic nonic g(s) = s^9 + g8 s^8 + ... + g0 is the
parameter polynomial of N against a second cubic curve C2 iff
  (1) g(1) = g(-1)                       [9 points on N sum to 0 in the group of N]
and C2 = F + lam*F1 where F(s^2, s^3 - s) = g(s).  C2 is a cubic Bezier (polynomial
parametrisation) iff
  (2) its cubic part is a perfect cube:   g7 = g8^2/3 - 3
  (3) it is singular, at a point q = (qx, qy):  C2(q) = dC2/dx(q) = dC2/dy(q) = 0.
For fixed q, (1)-(3) are affine-linear in g0..g7 (given g8), so the engine family is the image
of a polynomial map A^6 -> A^9, (g8, g6, g5, g4, qx, qy) |-> g.

(A) [exact]  derive the map with sympy and print it.
(B) [exact + numerical]  for random parameters, build g, check that the 9 roots s_i give points
    (s_i^2, s_i^3 - s_i) on C2, that C2 is singular at q, that its cubic part is a cube,
    and that C2 has a cubic polynomial parametrisation through those points (an honest
    Bezier), by reparametrising C2 from its node.
(C) [numerical]  real reach in the node chart: random parameters, count real roots of g.
(D) [numerical]  real reach with the second Bezier as (U(t), V(t)): 9 real crossings occur;
    the node-form conditions (1), (2) hold for W = y/(x-1) at the crossings.
(E) [numerical]  relaxed route (drop (3)): on lines in the quadric 3p2 - p1^2 = 18 the octic
    (1) has a real root at a separable point, in every signature.
Run: python3 -I notes/beyond-octics/scripts/d9_zk_node.py
"""
import random
import numpy as np
import sympy as sp

s, x, y, qx, qy, u = sp.symbols('s x y qx qy u')
g = list(sp.symbols('g0:9'))

# ---------------- (A) ----------------
cons = {g[1]: -1 - g[3] - g[5] - g[7]}                     # condition (1)
gt = (s**9 + sum(g[k] * s**k for k in range(9))).subs(cons)
f = sp.symbols('f0:10')
mons = [x**a * y**b for a in range(4) for b in range(4) if a + b <= 3]
F = sum(fi * m for fi, m in zip(f, mons))
eqs = sp.Poly(sp.expand(F.subs({x: s**2, y: s**3 - s}) - gt), s).all_coeffs()
iy2 = mons.index(y**2)
unk = [fi for i, fi in enumerate(f) if i != iy2]
sol = sp.solve([e.subs(f[iy2], 0) for e in eqs], unk, dict=True)[0]
F = sp.expand(F.subs(f[iy2], 0).subs(sol))
F1 = y**2 - x * (x - 1)**2
lam = sp.Symbol('lam')
G = sp.expand(F + lam * F1)
alpha = g[8] / 3
lamv = sp.solve(sp.Eq(sp.Poly(G, x, y).coeff_monomial(x**3), alpha**3), lam)[0]
G = sp.expand(G.subs(lam, lamv).subs(g[7], g[8]**2 / 3 - 3))   # condition (2)
conds = [sp.expand(G.subs({x: qx, y: qy})),
         sp.expand(sp.diff(G, x).subs({x: qx, y: qy})),
         sp.expand(sp.diff(G, y).subs({x: qx, y: qy}))]
# solve (3) for g0, g2, g3 (each appears with coefficient 1)
s3 = sp.solve(conds, [g[0], g[2], g[3]], dict=True)[0]
gmap = {k: None for k in range(9)}
gmap[8] = g[8]; gmap[7] = g[8]**2 / 3 - 3; gmap[6] = g[6]; gmap[5] = g[5]; gmap[4] = g[4]
gmap[3] = sp.expand(s3[g[3]]); gmap[2] = sp.expand(s3[g[2]]); gmap[0] = sp.expand(s3[g[0]])
gmap[1] = sp.expand((-1 - g[3] - g[5] - g[7]).subs({g[3]: gmap[3], g[7]: gmap[7]}))
print("(A) [exact] engine map (g8,g6,g5,g4,qx,qy) -> (g0..g8):")
for k in range(8, -1, -1):
    print("  g%d =" % k, gmap[k])
print("  cubic part of C2 is (y + g8 x/3)^3; C2 =", sp.collect(G, [x, y]))

# ---------------- (B) ----------------
gnum = [sp.lambdify((g[8], g[6], g[5], g[4], qx, qy), gmap[k]) for k in range(9)]
GS = sp.expand(G.subs({g[0]: gmap[0], g[2]: gmap[2], g[3]: gmap[3]}))
Gnum = sp.lambdify((x, y, g[8], g[6], g[5], g[4], qx, qy), GS)
dGx = sp.lambdify((x, y, g[8], g[6], g[5], g[4], qx, qy), sp.diff(GS, x))
dGy = sp.lambdify((x, y, g[8], g[6], g[5], g[4], qx, qy), sp.diff(GS, y))

def bezier_param(prm):
    """Polynomial parametrisation of C2 from its node q: in coordinates
    u = y + a x (a = g8/3), X = x - qx, U = u - u0, the curve is U^3 + (quadratic form in X, U)
    = 0 (no constant or linear part, since q is singular).  The line X = m U meets it again at
    U = -c2(m), with c2 the quadratic form at (m, 1): so m -> (x, y) is a pair of polynomials
    of degree <= 3, an honest Bezier.  Returns m -> (x, y) and the degrees."""
    g8, g6, g5, g4, QX, QY = prm
    a = sp.Rational(g8) / 3
    Gs = GS.subs({g[8]: g8, g[6]: g6, g[5]: g5, g[4]: g4, qx: QX, qy: QY})
    X, U, m = sp.symbols('X U m')
    u0 = QY + a * QX
    expr = sp.expand(Gs.subs({x: X + QX, y: (U + u0) - a * (X + QX)}))
    # substitute X = m U, divide by U^2: c3(m) U + c2(m) = 0
    e2 = sp.expand(expr.subs(X, m * U))
    P = sp.Poly(e2, U)
    c = {d: P.coeff_monomial(U**d) for d in range(4)}
    assert abs(complex(sp.N(c[0]))) < 1e-8 and all(abs(complex(sp.N(cc))) < 1e-6
                                                    for cc in sp.Poly(c[1], m).all_coeffs())
    assert abs(complex(sp.N(c[3])) - 1) < 1e-9   # cubic part of C2 is U^3
    Uf = sp.expand(-c[2])
    xf = sp.expand(m * Uf + QX)
    yf = sp.expand((Uf + u0) - a * xf)
    return (sp.lambdify(m, xf), sp.lambdify(m, yf),
            (sp.Poly(xf, m).degree(), sp.Poly(yf, m).degree()), a, u0)

random.seed(7)
print("\n(B) [numerical] checks for random parameters")
for trial in range(3):
    prm = [sp.Rational(random.randint(-20, 20), 10) for _ in range(6)]   # exact data
    coeffs = [float(gnum[k](*prm)) for k in range(9)] + [1.0]
    roots = np.roots(coeffs[::-1])
    pf = [float(v) for v in prm]
    res = max(abs(Gnum(r**2, r**3 - r, *pf)) for r in roots)
    sing = max(abs(Gnum(pf[4], pf[5], *pf)), abs(dGx(pf[4], pf[5], *pf)),
               abs(dGy(pf[4], pf[5], *pf)))
    xf, yf, degs, a, u0 = bezier_param(prm)
    a, u0 = float(a), float(u0)
    # each root point (x_i, y_i) is B2(m_i) with m_i = (x_i - qx)/(u_i - u0), u = y + a x
    err = 0.0
    for r in roots:
        xi, yi = r**2, r**3 - r
        mi = (xi - pf[4]) / ((yi + a * xi) - u0)
        err = max(err, abs(xf(mi) - xi), abs(yf(mi) - yi))
    print("  trial %d: max |C2(root pts)| = %.1e, |C2, grad C2 at q| = %.1e, "
          "B2 degrees %s, max |B2(m_i) - root pt| = %.1e" % (trial, res, sing, degs, err))

# ---------------- (C) ----------------
print("\n(C) [numerical] real reach of the engine family (random parameters)")
rng = np.random.default_rng(3)
cnt = {}
best = {}
for trial in range(60000):
    prm = list(rng.normal(size=6) * rng.choice([0.5, 1, 2, 4]))
    coeffs = [gnum[k](*prm) for k in range(9)] + [1.0]
    r = np.roots(coeffs[::-1])
    re = np.sort(r[np.abs(r.imag) < 1e-9].real)
    if len(re) > 1 and np.min(np.diff(re)) < 1e-6:
        continue
    k = len(re)
    cnt[k] = cnt.get(k, 0) + 1
    gap = np.min(np.diff(re)) if k > 1 else 1.0
    if k not in best or gap > best[k][0]:
        best[k] = (gap, [round(v, 4) for v in prm])
print("  counts by number of real roots:", dict(sorted(cnt.items())))
for k in sorted(best):
    print("  r = %d: best min root gap %.3f at (g8,g6,g5,g4,qx,qy) = %s" % (k, best[k][0], best[k][1]))

# ---------------- (D) ----------------
print("\n(D) [numerical] r = 9 via the other parametrisation: second Bezier (U(t), V(t)) against N,")
print("    parameter polynomial V^2 - U (U-1)^2 in t; then the node-form checks (1), (2) on W = y/(x-1)")
PP = np.polynomial.polynomial
rng = np.random.default_rng(1)
found = 0
cnt = {}
for trial in range(200000):
    U = rng.normal(size=4) * rng.choice([0.3, 1, 3]); V = rng.normal(size=4) * rng.choice([0.3, 1, 3])
    U[0] += rng.normal()
    gt_ = PP.polysub(PP.polymul(V, V), PP.polymul(U, PP.polymul(PP.polysub(U, [1]), PP.polysub(U, [1]))))
    r = np.roots(gt_[::-1])
    re = np.sort(r[np.abs(r.imag) < 1e-9].real)
    if len(re) > 1 and np.min(np.diff(re)) < 1e-6:
        continue
    cnt[len(re)] = cnt.get(len(re), 0) + 1
    if len(re) == 9 and found < 3:
        found += 1
        xs = PP.polyval(r, U); ys = PP.polyval(r, V)
        W = ys / (xs - 1)
        gW = np.real(np.poly(W))          # monic, highest first: [1, g8, g7, ..., g0]
        g8_, g7_ = gW[1], gW[2]
        val1 = np.polyval(gW, 1.0) - np.polyval(gW, -1.0)
        print("  example %d: min t-gap %.3f, W real: %s, |g(1)-g(-1)| = %.1e, |g7 - g8^2/3 + 3| = %.1e"
              % (found, np.min(np.diff(re)), bool(np.all(np.abs(W.imag) < 1e-8)), abs(val1),
                 abs(g7_ - g8_**2 / 3 + 3)))
print("  counts by number of real crossings (200000 random Bezier pairs):", dict(sorted(cnt.items())))

# ---------------- (E) ----------------
print("\n(E) [numerical] relaxed route (drop the node condition (3)): lines in the quadric")
print("    3 p2 - p1^2 = 18, octic (1) = 1 + e2 + e4 + e6 + e8 restricted; real sign change?")
def esym(v):
    c = np.poly(v)                         # [1, -e1, e2, -e3, ...]
    return [((-1)**k) * c[k] for k in range(10)]
def to_vec(re_part, cx):                    # element of K (x) R = R^r x C^s as 9 complex numbers
    return np.concatenate([re_part, cx, np.conj(cx)])
def Qf(a, b):                               # polarisation of 3 p2 - p1^2 on K (x) R (real bilinear)
    return np.real(3 * np.sum(a * b) - np.sum(a) * np.sum(b))
rng = np.random.default_rng(11)
for r in [1, 3, 5, 7, 9]:
    s_ = (9 - r) // 2
    tried = ok = 0
    while tried < 400:
        rnd = lambda: to_vec(rng.normal(size=r), rng.normal(size=s_) + 1j * rng.normal(size=s_))
        W0 = rnd()
        q0 = Qf(W0, W0)
        if q0 <= 0:
            continue
        W0 = W0 * np.sqrt(18 / q0)          # on the quadric
        # null direction v orthogonal to W0: v = a + t b with a, b in W0-perp, Q(a)>0>Q(b)
        def perp(z):
            return z - Qf(z, W0) / Qf(W0, W0) * W0
        a, b = perp(rnd()), perp(rnd())
        if not (Qf(a, a) > 0 > Qf(b, b)):
            a, b = (a, b) if Qf(a, a) > 0 else (b, a)
            if not (Qf(a, a) > 0 > Qf(b, b)):
                continue
        # solve Q(a + t b) = 0
        A2, A1, A0 = Qf(b, b), 2 * Qf(a, b), Qf(a, a)
        t = (-A1 + np.sqrt(A1**2 - 4 * A2 * A0)) / (2 * A2)
        v = a + t * b
        tried += 1
        # octic along W0 + kappa v: sample and fit
        ks = np.linspace(-3, 3, 13)
        vals = []
        for k in ks:
            e = esym(W0 + k * v)
            vals.append(np.real(1 + e[2] + e[4] + e[6] + e[8]))
        coef = np.polyfit(ks, vals, 8)
        roots = np.roots(coef)
        good = False
        for kr in roots:
            if abs(kr.imag) < 1e-9:
                Wk = W0 + kr.real * v
                d = np.abs(Wk[:, None] - Wk[None, :]) + np.eye(9) * 1e9
                if d.min() > 1e-4 and np.all(np.abs(Wk**2 - 1) > 1e-6):
                    good = True
        ok += good
    print("  r = %d: lines with a real root of the octic at a separable point: %d / %d" % (r, ok, tried))
