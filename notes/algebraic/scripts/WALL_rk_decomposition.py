"""Checks for Wall-Rational-Kernels-Partners.md §9 (2027-01-01, Claude).

Part 1 [exact]  Arya's counterexample to the field equality of Proposition 3 (§8.2):
                y = x^4 offset by distance 1 at x = 2^(1/3).
Part 2 [exact + numerical]  Arya's decomposition on the n=2, 10-term partner of §7.2: each class group
                W_i = diag(1,lam) sum_{j in J_i} K_j V_{beta_j}(s) satisfies W_i(s*) = h_i V_{b_i}(t*), i.e. it
                meets the ellipse x^2 + y^2/b_i = h_i^2 at the root's point; transversality there;
                for constant c also the reciprocal-sum (Reciprocal Sections) form
                sum_j K_j (1 - lam beta_j/(c b_i)) / sqrt(s^2 + beta_j) = 0 at s*.
"""
import runpy, io, contextlib
import sympy as sp
import mpmath as mp

print("== Part 1: Arya's counterexample ==")
x = sp.Symbol('x')
x0 = sp.cbrt(2)
slope = sp.diff(x**4, x).subs(x, x0)
nrm = sp.sqrt(1 + slope**2)
px = sp.simplify(x0 - slope / nrm)
py = sp.simplify(x0**4 + 1 / nrm)
print("slope =", sp.simplify(slope), " radical =", sp.simplify(nrm))
print("offset point =", (px, py))
print("y - 2x =", sp.radsimp(sp.simplify(py - 2 * px)), "  (= 17/sqrt65:", sp.simplify(py - 2 * px - 17 / sp.sqrt(65)) == 0, ")")
print("degree of x-coordinate over Q:", sp.degree(sp.minimal_polynomial(px, x), x),
      "(not a power of 2 => not in the ruler-and-compass field)")

print("\n== Part 2: decomposition on the n=2 10-term partner ==")
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    g = runpy.run_path('notes/algebraic/scripts/WALL_rk_cheapest_family.py')
terms, drawn, bs, lam, c, h2v = g['terms'], g['drawn'], g['bs'], g['lam'], g['c'], g['h2v']
mp.mp.dps = 40
Xs = 3 + mp.sqrt(2)
ts = mp.sqrt(Xs)
ss = mp.mpf(sp.N(c, 50)) * ts
hv = [mp.mpf(1), mp.mpf(sp.N(h2v, 50))]
lamv = mp.mpf(sp.N(lam, 50))
cv = mp.mpf(sp.N(c, 50))
for i, b in enumerate(bs):
    grp = [(mp.mpf(sp.N(B, 50)), Kd) for (ii, B, gg), Kd in zip(terms, drawn) if ii == i]
    def Wi(sv):
        return (sum(K * sv / mp.sqrt(sv**2 + B) for B, K in grp),
                -lamv * sum(K * B / mp.sqrt(sv**2 + B) for B, K in grp))
    q = (hv[i] * ts / mp.sqrt(Xs + b), -hv[i] * b / mp.sqrt(Xs + b))
    w = Wi(ss)
    err = mp.sqrt((w[0] - q[0])**2 + (w[1] - q[1])**2)
    # on the ellipse x^2 + y^2/b = h^2 ?
    ell = w[0]**2 + w[1]**2 / b - hv[i]**2
    # transversality: tangent of W_i at s* versus ellipse tangent at q (gradient (2x, 2y/b))
    dW = (mp.diff(lambda v: Wi(v)[0], ss), mp.diff(lambda v: Wi(v)[1], ss))
    grad = (2 * q[0], 2 * q[1] / b)
    tr = dW[0] * grad[0] + dW[1] * grad[1]
    rs = sum(K * (1 - lamv * B / (cv * b)) / mp.sqrt(ss**2 + B) for B, K in grp)
    rs_scale = sum(abs(K) / mp.sqrt(ss**2 + B) for B, K in grp)
    print(f"class {i+1} (b={b}, {len(grp)} terms): |W_i(s*) - h_i V_b(t*)| = {mp.nstr(err, 3)},"
          f" ellipse residual {mp.nstr(ell, 3)}, grad.W' = {mp.nstr(tr, 6)} (nonzero => transversal),"
          f" reciprocal-sum form {mp.nstr(rs, 3)} (scale {mp.nstr(rs_scale, 3)})")
