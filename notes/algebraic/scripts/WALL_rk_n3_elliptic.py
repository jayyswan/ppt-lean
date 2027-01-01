"""n = 3 cheapest (same-slope) partner family: shift curves as elliptic curves (Partners §7).

F = X^3 - 6X^2 + 9X - 1.  The shift curve C_i = {beta in Q : (X+b_i)(X+beta) in A^2} has the
point beta = b_i and is the quadratic twist E_i : m_i y^2 = x^3 + 6x^2 + 9x + 1 = -F(-x),
m_i = -F(-b_i), with beta = x (points in the 2-descent coset of (b_i, 1)).  [exact, PARI]
We compute ranks (ellrank), the order of (b_i,1), and new shifts from odd multiples.
"""
import cypari2
import sympy as sp
pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
X = sp.Symbol('X')
F = X**3 - 6 * X**2 + 9 * X - 1
for b in [2, 3, 5]:
    m = -F.subs(X, -b)
    # m y^2 = x^3 + 6x^2 + 9x + 1  ->  Y^2 = U^3 + 6m U^2 + 9m^2 U + m^3, U = m x, Y = m^2 y
    E = pari.ellinit([0, 6 * m, 0, 9 * m**2, m**3])
    P = [m * b, m**2]
    assert pari.ellisoncurve(E, P)
    rk = pari.ellrank(E)
    order = pari.ellorder(E, P)
    print(f"b={b}: m={m} (squarefree part {sp.factorint(m)}), ellrank -> {rk[0]},{rk[1]}; order of (b,1): {order}")
    new = []
    for k in [3, 5]:
        Q = pari.ellmul(E, P, k)
        if len(Q) == 2:
            beta = sp.Rational(str(Q[0])) / m
            new.append(beta)
    print("   beta from 3P, 5P:", [str(x) for x in new])
    # exact check: (X+b)(X+beta) square in A
    Fp = sp.Poly(F, X)
    y = sp.Symbol('y')
    for beta in new:
        e = sp.Poly(sp.expand((X + b) * (X + beta)), X).rem(Fp).as_expr()
        M = sp.zeros(3, 3)
        for kk in range(3):
            col = sp.Poly(sp.expand(e * X**kk), X).rem(Fp)
            for r in range(3):
                M[r, kk] = col.coeff_monomial(X**r)
        ch = sp.Poly(M.charpoly(y).as_expr().subs(y, y**2), y)
        sq = any(sp.degree(f, y) == 3 for f, _ in sp.factor_list(ch.as_expr())[1])
        print(f"   beta height {len(str(beta))} chars: (X+{b})(X+beta) square in A: {sq}, beta>0: {beta > 0}")

# ---- end-to-end check (AGENTS 5.2(b)): Reciprocal Sections form at the root, class b = 2 ----
# sqrt(X+beta_j) = u_j sqrt(X+2) with u_j in A; choose w with sum_j w_j / u_j = 0 in A, then
# sum_j w_j sign(u_j(X*)) / sqrt(X*+beta_j) = 0 at every real root X*  (RS Thm 1 draws it).
import mpmath as mp
mp.mp.dps = 60
b = 2
m = -F.subs(X, -b)
E = pari.ellinit([0, 6 * m, 0, 9 * m**2, m**3])
P = [m * b, m**2]
betas = [sp.Integer(b)] + [sp.Rational(str(pari.ellmul(E, P, k)[0])) / m for k in (3, 5, 7)]
Fp = sp.Poly(F, X)
c0, c1, c2 = sp.symbols('c0 c1 c2')
us = []
for beta in betas:
    # u^2 (X+2) = X + beta in A, solve for u = c0 + c1 X + c2 X^2
    r = sp.Poly(sp.expand((c0 + c1 * X + c2 * X**2)**2 * (X + b) - (X + beta)), X).rem(Fp)
    sols = sp.solve([r.coeff_monomial(1), r.coeff_monomial(X), r.coeff_monomial(X**2)], [c0, c1, c2], dict=True)
    sols = [s_ for s_ in sols if all(v.is_rational for v in s_.values())]
    us.append(sols[0][c0] + sols[0][c1] * X + sols[0][c2] * X**2)
# inverses 1/u_j in A and a linear dependence over Q among 4 elements of the 3-dim space A
def inv3(e):
    d0, d1, d2 = sp.symbols('d0 d1 d2')
    r = sp.Poly(sp.expand(e * (d0 + d1 * X + d2 * X**2) - 1), X).rem(Fp)
    s_ = sp.solve([r.coeff_monomial(1), r.coeff_monomial(X), r.coeff_monomial(X**2)], [d0, d1, d2])
    return s_[d0] + s_[d1] * X + s_[d2] * X**2
vecs = [sp.Poly(inv3(u_), X) for u_ in us]
Mx = sp.Matrix([[v.coeff_monomial(X**r) for v in vecs] for r in range(3)])
w = Mx.nullspace()[0]
print("\nRS check, shifts:", [str(x)[:20] for x in betas])
for root in sp.real_roots(Fp):
    Xs = mp.mpf(sp.N(root, 70))
    tot = mp.mpf(0)
    for wj, u_, beta in zip(w, us, betas):
        uv = mp.mpf(sp.N(u_.subs(X, root), 70))
        tot += mp.mpf(sp.N(wj, 70)) * mp.sign(uv) / mp.sqrt(Xs + mp.mpf(sp.N(beta, 70)))
    print("  root", mp.nstr(Xs, 8), ": signed reciprocal sum =", mp.nstr(tot, 5))
