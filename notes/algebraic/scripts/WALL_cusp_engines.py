"""Checks for notes/algebraic/Wall-Cusp-Engines.md.

(1) [exact]  Derivative identities for offset sums Z = -sum lam_i/q_i^2 H_{q_i}:
             Z' = (1,t) G,  G = -sum lam_i (t^2+q_i^2)^(-3/2),  F' = t G with F = Z_y.
(2) [exact]  Slope parametrisations of the base curves of Codex idea 2:
             gamma'(t) = (1,t) phi(t) with phi = 1/t (exp), -1/sqrt(1-t^2) (sine),
             c t^r (power curve), const (parabola).
(3) [exact]  Square-class splitting on a control: t* = sqrt(2) (degree 2 over Q),
             radicands t^2+q^2 chosen so that two values share a class; the class sums
             vanish separately, the total does not force anything new.
(4) [numerical] P_4 common-kernel lemma: two 6x6 quadrics with a common kernel vector,
             the binary quintic det on the quotient, a real root giving a rank-4
             (2,2) member, and a fibre of the ruling meeting the curve in 8 points.
"""
import sympy as sp
import numpy as np
import itertools

t = sp.symbols('t', real=True)

# (1)
lam = sp.symbols('l1:4', real=True); q = sp.symbols('q1:4', positive=True)
H = lambda qq: sp.Matrix([t, -qq**2]) / sp.sqrt(t**2 + qq**2)
Z = sum((-lam[i] / q[i]**2 * H(q[i]) for i in range(3)), sp.zeros(2, 1))
G = -sum(lam[i] * (t**2 + q[i]**2)**sp.Rational(-3, 2) for i in range(3))
F = sum(lam[i] / sp.sqrt(t**2 + q[i]**2) for i in range(3))
dZ = Z.diff(t)
assert sp.simplify(dZ[0] - G) == 0 and sp.simplify(dZ[1] - t * G) == 0
assert sp.simplify(Z[1] - F) == 0 and sp.simplify(F.diff(t) - t * G) == 0
print("(1) Z' = (1,t)G and F' = tG: ok")

# (2) base curves parametrised by slope t
c, r = sp.symbols('c r', positive=True)
bases = {
    'exp  y=e^x':     (sp.log(t), t),                      # slope e^x = t
    'sine y=sin x':   (sp.acos(t), sp.sqrt(1 - t**2)),      # slope cos x = t
    'power y=x^a':    (t**r, None),                         # handled below
    'parabola y=x^2/2': (t, t**2 / 2),
}
for name, (x, y) in bases.items():
    if y is None:
        a = sp.Rational(7, 3)   # sample rational exponent; t > 0 branch
        # y = x^a, slope a x^(a-1) = t  ->  x = (t/a)^(1/(a-1))
        x = (t / a)**(1 / (a - 1)); y = x**a
    phi = sp.simplify(sp.diff(x, t))
    tp = sp.symbols('tp', positive=True)
    assert sp.simplify((sp.diff(y, t) - t * phi).subs(t, tp)) == 0, name
    print("(2)", name, " phi =", phi)

# (3) square-class splitting control over K = Q(sqrt2), t* = sqrt2
ts = sp.sqrt(2)
# t*^2 + q^2 = 2 + q^2 ; q^2 = 7 -> 9 (square class 1); q^2 = 2 -> 4 (class 1);
# q^2 = 1 -> 3 (class 3).  u = (t^2+q^2)^(-1/2), cube terms u^3.
u = [1 / sp.sqrt(ts**2 + qq) for qq in (7, 2, 1)]
# A relation with Q-coefficients sum lam_i u_i^3 = 0 must split by class:
# u1^3 = 1/27, u2^3 = 1/8 (class 1), u3^3 = 3^(-3/2) (class 3).
l = sp.symbols('m1:4')
expr = sp.nsimplify(sum(l[i] * u[i]**3 for i in range(3)))
sol = sp.solve([sp.expand(expr).coeff(sp.sqrt(3), 0), sp.expand(expr).coeff(sp.sqrt(3), 1)], l, dict=True)
print("(3) class sums: relation forces", sol, "(class-3 weight must vanish)")
assert sol and sol[0][l[2]] == 0

# (4) P_4 common-kernel lemma, numerical
rng = np.random.default_rng(7)
def sym(n):
    A = rng.normal(size=(n, n)); return A + A.T
B = rng.normal(size=(6, 6)); B, _ = np.linalg.qr(B)   # basis with v = B[:,0] as kernel
def with_kernel():
    S = np.zeros((6, 6)); S[1:, 1:] = sym(5); return B @ S @ B.T
Q1, Q2 = with_kernel(), with_kernel()
W = B[:, 1:]
A1, A2 = W.T @ Q1 @ W, W.T @ Q2 @ W
# det(A1 + s A2) is a quintic in s
ss = np.linspace(-3, 3, 13)
coef = np.polyfit(ss, [np.linalg.det(A1 + s * A2) for s in ss], 5)
roots = [z.real for z in np.roots(coef) if abs(z.imag) < 1e-9]
found = None
for s in roots:
    ev = np.linalg.eigvalsh(A1 + s * A2)
    pos, neg = (ev > 1e-8).sum(), (ev < -1e-8).sum()
    if (pos, neg) == (2, 2):
        found = s; break
# signature walk guarantees a (2,2) crossing: j -> 5-j along the half circle
print("(4) real quintic roots:", np.round(roots, 4), " (2,2) member at s =", found)
assert found is not None
Qs = Q1 + found * Q2
ev, V = np.linalg.eigh(Qs)
order = np.argsort(ev)
kerv = V[:, np.abs(ev) < 1e-8]                        # 2-dim vertex
P = V[:, ev > 1e-8]; N = V[:, ev < -1e-8]
a, b = np.sqrt(ev[ev > 1e-8]), np.sqrt(-ev[ev < -1e-8])
# a 3-space in the ruling: vertex + {a1 x1 = b1 y1 cos th ..} ; take plane P1 n1 + P2 n2 isotropic
th = 0.37
l1 = P[:, 0] / a[0] + (np.cos(th) * N[:, 0] / b[0] + np.sin(th) * N[:, 1] / b[1])
l2 = P[:, 1] / a[1] + (-np.sin(th) * N[:, 0] / b[0] + np.cos(th) * N[:, 1] / b[1])
Lam = np.column_stack([kerv, l1, l2])                 # 6x4, isotropic for Qs
assert np.allclose(Lam.T @ Qs @ Lam, 0, atol=1e-8)
# Restriction Sym^2(R^6)* -> Sym^2(Lam)* is surjective, so the three other quadrics restrict
# to arbitrary quadrics on Lam = P^3.  Count C \cap Lam by a lex Groebner basis over Q for
# integer restrictions (degree of the zero-dimensional ideal in the affine chart x0 = 1).
x = sp.symbols('x0:4')
Rint = [rng.integers(-5, 6, size=(4, 4)) for _ in range(3)]
polys = [sp.expand(sum(int(Rk[i, j] + Rk[j, i]) * x[i] * x[j] for i in range(4) for j in range(4)) / 2)
         for Rk in Rint]
aff = [p.subs(x[0], 1) for p in polys]
Gb = sp.groebner(aff, *x[1:], order='grevlex')
lead = [sp.Poly(g, *x[1:]).monoms(order='grevlex')[0] for g in Gb.exprs]
std = [m for m in itertools.product(range(9), repeat=3)
       if not any(all(m[k] >= L[k] for k in range(3)) for L in lead)]
print("(4) length of C on one ruling 3-space (affine chart):", len(std))
assert len(std) == 8
print("all checks passed")
