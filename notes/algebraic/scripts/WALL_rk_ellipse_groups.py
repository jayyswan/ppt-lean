"""Arya's ellipse decomposition (Wall-Rational-Kernels-Partners.md §9), 2027-01-01, Claude.

A single class group W_i(s) = diag(1,lam) sum_j K_j V_{beta_j}(s), s = c t, built by solving (7) for ONE
class only, is crossed with the single ellipse E_i = {h V_b(t)} : x^2 + y^2/b = h^2.  We check
[exact settings, numerical check at 50 digits] that the crossing is at h V_b(t*) at the real roots,
that it is transversal, and (constant c) the Reciprocal Sections form.  Cases:
  (1) n = 3, F = X^3-6X^2+9X-1, b = 2, c = 1, lam = 2: shifts from the coset (b,1)+2E(Q) (PARI).
  (2) n = 2, F = X^2-6X+7, b = 3, c = X-2 (NON-CONSTANT), lam = 2: shifts on the twisted curve
      {beta : (c^2 X + beta)(X + 3) in A^2}, found by search: 73/25, 97/9, 481/25, 41.
"""
import sympy as sp
import mpmath as mp
import cypari2
mp.mp.dps = 50
X = sp.Symbol('X')


def reduce(e, Fp):
    return sp.Poly(sp.expand(e), X).rem(Fp).as_expr()


def coeffs(e, Fp, n):
    p = sp.Poly(reduce(e, Fp), X)
    return [p.coeff_monomial(X**r) for r in range(n)]


def sqrtA(e, Fp, n):
    cs = sp.symbols(f'w0:{n}')
    w = sum(cs[r] * X**r for r in range(n))
    eqs = coeffs(w**2 - e, Fp, n)
    for s_ in sp.solve(eqs, cs, dict=True):
        if all(v.is_rational for v in s_.values()):
            return sp.expand(w.subs(s_))
    return None


def inverse(e, Fp, n):
    ds = sp.symbols(f'd0:{n}')
    w = sum(ds[r] * X**r for r in range(n))
    s_ = sp.solve(coeffs(w * e - 1, Fp, n), ds, dict=True)[0]
    return sp.expand(w.subs(s_))


def group(F, b, c, lam, betas, label):
    n = sp.degree(F, X)
    Fp = sp.Poly(F, X)
    gs = []
    for beta in betas:
        g = sqrtA((X + b) * (c**2 * X + beta), Fp, n)
        assert g is not None, beta
        gs.append(g)
    # unknowns K_1..K_m, h :  sum K_j c(X+b)/g_j - h = 0,  lam sum K_j beta_j (X+b)/g_j - h b = 0  in A
    cols1 = [coeffs(c * (X + b) * inverse(g, Fp, n), Fp, n) for g in gs]
    cols2 = [coeffs(lam * beta * (X + b) * inverse(g, Fp, n), Fp, n) for g, beta in zip(gs, betas)]
    M = sp.Matrix([[cols1[j][r] for j in range(len(betas))] + [-1 if r == 0 else 0] for r in range(n)] +
                  [[cols2[j][r] for j in range(len(betas))] + [-b if r == 0 else 0] for r in range(n)])
    ns = M.nullspace()
    print(f"\n== {label}: n={n}, b={b}, c={c}, lam={lam}, {len(betas)} shifts; nullity {len(ns)}")
    v = ns[0] / ns[0][-1]          # normalise h = 1
    K, h = list(v[:-1]), v[-1]
    print("   weights K (exact, Q):", [str(k)[:28] for k in K], " h =", h)
    for root in sp.real_roots(Fp):
        Xs = mp.mpf(sp.N(root, 60))
        if Xs <= 0:
            continue
        ts = mp.sqrt(Xs)
        cv = mp.mpf(sp.N(c.subs(X, root) if hasattr(c, 'subs') else c, 60))
        ss = cv * ts
        drawn = [mp.mpf(sp.N(k, 60)) * mp.sign(mp.mpf(sp.N(g.subs(X, root), 60))) for k, g in zip(K, gs)]
        Bs = [mp.mpf(sp.N(B, 60)) for B in betas]
        lv = mp.mpf(lam)

        def W(sv):
            return (sum(k * sv / mp.sqrt(sv**2 + B) for k, B in zip(drawn, Bs)),
                    -lv * sum(k * B / mp.sqrt(sv**2 + B) for k, B in zip(drawn, Bs)))
        hv = mp.mpf(sp.N(h, 60))
        q = (hv * ts / mp.sqrt(Xs + b), -hv * b / mp.sqrt(Xs + b))
        w = W(ss)
        err = mp.sqrt((w[0] - q[0])**2 + (w[1] - q[1])**2)
        dW = (mp.diff(lambda u: W(u)[0], ss), mp.diff(lambda u: W(u)[1], ss))
        tr = dW[0] * 2 * q[0] + dW[1] * 2 * q[1] / b
        tread = -b * w[0] / w[1]
        line = f"   root X*={mp.nstr(Xs, 10)}: |W_i(s*) - h V_b(t*)| = {mp.nstr(err, 3)}; grad(E).W'(s*) = {mp.nstr(tr, 6)};" \
               f" t read from the point = {mp.nstr(tread, 12)} (t* = {mp.nstr(ts, 12)})"
        if not hasattr(c, 'free_symbols') or not c.free_symbols:
            rs = sum(k * (cv * b - lv * B) / mp.sqrt(ss**2 + B) for k, B in zip(drawn, Bs))
            line += f"; RS form {mp.nstr(rs, 3)}"
        print(line)


# (1) n = 3, constant c
pari = cypari2.Pari()
pari.allocatemem(10**9)
F3 = X**3 - 6 * X**2 + 9 * X - 1
b = 2
m = -F3.subs(X, -b)
E = pari.ellinit([0, 6 * m, 0, 9 * m**2, m**3])
P = [m * b, m**2]
gens = pari.ellrank(E)[3]
cands = []
for a1 in range(-2, 3):
    for a2 in range(-2, 3):
        T = pari.elladd(E, P, pari.ellmul(E, pari.elladd(E, pari.ellmul(E, gens[0], a1), pari.ellmul(E, gens[1], a2)), 2))
        if len(T) == 2:
            beta = sp.Rational(str(T[0])) / m
            if beta > 0 and beta not in cands:
                cands.append(beta)
cands.sort(key=lambda r: len(str(r)))
betas3 = cands[:6]
print("n=3 shifts (coset (2,1)+2E(Q), smallest heights):", [str(x) for x in betas3])
group(F3, b, sp.Integer(1), 2, betas3, "n=3, constant c")

# (2) n = 2, non-constant c
F2 = X**2 - 6 * X + 7
group(F2, 3, X - 2, 2, [sp.Rational(73, 25), sp.Rational(97, 9), sp.Rational(481, 25), sp.Integer(41)],
      "n=2, non-constant c = X - 2")
# (2') is the non-constant case a Reciprocal Sections readout with K-weights in one generator? The
# h-eliminated identity is sum_j K_j (c(X*) b - lam beta_j)/sqrt(theta*+beta_j) = 0 with theta = c^2 X:
# its weights involve c(X*) = 1+sqrt2, not in K = Q.  Printed for the record.
