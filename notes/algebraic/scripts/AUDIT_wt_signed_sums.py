#!/usr/bin/env python3
"""AUDIT_wt_signed_sums.py  (Audit-Witness-Traces.md, audit of Wall-Witness-Traces.md)

Checks of proof steps, not a search: for a few fixed x in K = Q(s) we compute the integer polynomial
    Phi_x(X) = prod_{eps in {+-1}^n} (X - sum_i eps_i sqrt(x_i))
with certified ball arithmetic (python-flint / Arb, 2000 bits) and factor it over Z.
Phi_x has integer coefficients a priori (f monic integral, x in Z[s]; Phi_x is invariant under the
Galois group of Q(s_i, sqrt(x_i))), and acb_poly.unique_fmpz_poly() returns it only if every
coefficient ball contains exactly one integer, so the integer polynomial is certified [interval].
The factorization over Z is then [exact].

What each case tests (n = 5):
  Prop. 4.1 (=>): projective x (x = c z^2, c in {2, d}) must give a factor of degree <= 2, namely
                  X^2 - c Tr(z)^2, and no linear factor.
  Prop. 4.1 (<=), Cor. T3(b): non-projective x must give only factors of degree >= 2^(n-1) = 16.
  Audit sharpening of T3(b) (audit note, Section 3.3): in case (b) the trace field is B(tau_0) and
      [B(tau_0):B] = 2^n          if dim W_x = n,
                   = 2^(n-1)      if dim W_x = n-1 and N(x) is a square in B,
                   = 2^n          if dim W_x = n-1 and N(x) is in d B^2 but not in B^2.
      So Phi_x factors as [32], [16,16], [32] respectively (the last case is x = f'(s), N(x) = disc f).
  Remark 4.1: an honest form gives the orbit pattern [1,1,5,5,10,10] of the sign vectors of z.
Also: Lemma V of the audit (any signs, not only coherent ones, give y_1 in B(tau_k)(s)), numerically.
"""
from flint import fmpz_poly, acb, arb, acb_poly, ctx

ctx.prec = 2000
X = fmpz_poly([0, 1])


def ev(g, a):
    """Evaluate the integer polynomial g at the ball a (Horner)."""
    res = acb(0)
    for c in reversed(g.coeffs()):
        res = res * a + acb(int(c))
    return res


def roots(f):
    return [r for r, m in f.complex_roots()]


def phi(f, xpoly):
    rts = roots(f)
    ys = [ev(xpoly, r).sqrt() for r in rts]
    n = len(ys)
    vals = []
    for mask in range(2 ** n):
        v = acb(0)
        for i in range(n):
            v = v - ys[i] if (mask >> i) & 1 else v + ys[i]
        vals.append(v)
    Z = acb_poly.from_roots(vals).unique_fmpz_poly()
    assert Z is not None, "rounding not certified"
    return Z


def pattern(Z):
    c, fac = Z.factor()
    return sorted(g.degree() for g, e in fac for _ in range(e)), fac


f = X**5 - 5*X**3 + 4*X - 1          # S5, totally real (Entry-Steps Ex. 2.3, Witness Traces (C)-(E))
g = X**5 + 20*X + 16                  # A5 (one real root; the checks are algebraic)
df = f.discriminant()
dg = g.discriminant()
print("f = x^5-5x^3+4x-1: disc =", df, "; g = x^5+20x+16: disc =", dg, "=", "square" if dg.is_square() else "nonsquare")

z = X**2 + X + 1                      # Tr_{K/Q}(z) = p2 + p1 + 5 = 10 + 0 + 5 = 15 for f
cases = [
    ("f", f, X**2 + 1,               "x = s^2+1 (J_1 of Ex. 2.3), generic",            "[32]"),
    ("f", f, (X + 1)**2 + 6,         "x = (s+1)^2+6, N(x) square (sum-zero)",            "[16,16]"),
    ("f", f, (X - 1)**2 + 6,         "x = (s-1)^2+6, N(x) square (sum-zero)",            "[16,16]"),
    ("f", f, (X - 1)**2 + 4,         "x = (s-1)^2+4, honest (Remark 4.1)",               "[1,1,5,5,10,10]"),
    ("f", f, f.derivative(),         "x = f'(s), N(x) = disc f nonsquare (sum-zero)",    "[32] (audit sharpening)"),
    ("f", f, 2 * z**2,               "x = 2 z^2, z = s^2+s+1 (projective, c = 2)",       "factor X^2-450, no linear"),
    ("f", f, int(df) * z**2,         "x = d z^2 (projective, c = d, Lambda class)",      "factor X^2-225d, no linear"),
    ("g", g, X**2 + 1,               "A5: x = s^2+1, generic",                          "[32]"),
    ("g", g, (X + 3)**2 + 5,         "A5: x = (s+3)^2+5, N(x) square (sum-zero)",        "[16,16]"),
    ("g", g, g.derivative(),         "A5: x = g'(s), N(x) = disc g square (sum-zero)",   "[16,16] (audit sharpening)"),
]
for name, F, xp, label, expect in cases:
    Nx = F.resultant(xp)                     # = N_{K/Q}(x) since F is monic
    Z = phi(F, xp)
    pat, fac = pattern(Z)
    low = [str(h) for h, e in fac if h.degree() <= 2]
    print(f"{label}:  N(x) = {Nx}{' (square)' if Nx.is_square() else ''};"
          f" Phi factor degrees {pat}; factors of degree <= 2: {low if low else 'none'};  expected {expect}")

# Lemma V (audit): arbitrary signs. y_1 = sum_k tau_k e_k(s_1)/f'(s_1) holds for ANY sign vector,
# because it is the inverse Vandermonde identity; so every form is honest over B(tau_k)(s).
rts = roots(f)
xp = (X + 1)**2 + 6
for signs in [(1, 1, 1, 1, 1), (1, -1, 1, 1, -1), (-1, -1, 1, -1, 1)]:
    ys = [sg * ev(xp, r).sqrt() for sg, r in zip(signs, rts)]
    tau = [sum((rts[i] ** k) * ys[i] for i in range(5)) for k in range(5)]
    # e_k(T): coefficients of (f(X)-f(T))/(X-T) in X; compute e_k(s_1) numerically by synthetic division
    a = [acb(int(c)) for c in f.coeffs()]          # a[0..5]
    s1 = rts[0]
    e = [acb(0)] * 5
    e[4] = a[5]
    for k in range(4, 0, -1):
        e[k - 1] = e[k] * s1 + a[k]
    fp = ev(f.derivative(), s1)
    rec = sum(tau[k] * e[k] for k in range(5)) / fp
    eps = arb(10) ** (-500)   # (a Python float 1e-500 would underflow to 0.0)
    print(f"Lemma V, signs {signs}: |sum_k tau_k e_k(s_1)/f'(s_1) - y_1| < 1e-500: {bool(abs(rec - ys[0]) < eps)}")
# Witness Traces script (B), recomputed with certified rounding: the 40 values +-y_i +-y_j (i<j), y_i = sqrt(s_i^2+1),
# form a Galois-stable set of algebraic integers; the note claims an irreducible polynomial of degree 40.
ys = [ev(X**2 + 1, r).sqrt() for r in rts]
vals = [e1 * ys[i] + e2 * ys[j] for i in range(5) for j in range(i + 1, 5) for e1 in (1, -1) for e2 in (1, -1)]
Z = acb_poly.from_roots(vals).unique_fmpz_poly()
assert Z is not None
print("(B) recomputed: degree", Z.degree(), "; factor degrees", pattern(Z)[0])
print("done")
