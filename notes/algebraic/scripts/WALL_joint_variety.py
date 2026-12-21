#!/usr/bin/env python3
"""Exact checks for notes/algebraic/Wall-Joint-Variety.md.

Bi-square variety X_{n,m}: w_ij^2 = Y_i + z_j (1<=i<=n, 1<=j<=m), the Kummer
cover of the graphic arrangement of K_{n,m} in P(V), V = (Q^n + Q^m)/<(1,-1)>.

Units are w-degrees (a w-hyperplane has degree 1, a base hyperplane degree 2).

  d       = (n-2)(m-2) - 2      degree of K_X (complete intersection of
                                (n-1)(m-1) quadrics in P^{nm-1})
  e(a,b)  = (a-2)(b-2) - 1      order a pluricanonical form must have along the
                                exceptional divisor over the irreducible flat
                                L_{A,B} (|A|=a rows, |B|=b columns), Note §2.

A test divisor D == d*h_w, built from div(w_ij), differences Y_i - Y_i' and
z_j - z_l, and one-row Vandermonde factors, certifies bigness (Note Lemma 2.3) if
its multiplicity exceeds e at every flat with e > 0 and, for a quotient by S_k on
the helper columns, its order along every ramification divisor exceeds 1.  The
best such D is found by a linear program (scipy, HiGHS) and then re-checked in
exact rational arithmetic; only the exact check is used for any claim.
Projective variant (proj=True): helper columns up to scalar, i.e. X / N_h.

Needs scipy.  Run: python3 WALL_joint_variety.py   (about 15 s)
"""
from fractions import Fraction as Fr
from math import comb
import itertools, sys


def flats(n, r0, k):
    """Irreducible proper flats L_{A,B}: (a, br, bh) with a>=1, b=br+bh>=1,
    (a,b) != (1,1), not the whole configuration."""
    for a in range(1, n + 1):
        for br in range(0, r0 + 1):
            for bh in range(0, k + 1):
                b = br + bh
                if b == 0 or (a, b) == (1, 1):
                    continue
                if (a, br, bh) == (n, r0, k):
                    continue
                yield a, br, bh


def required(n, r0, k, a, br, bh, proj):
    b = br + bh
    if proj and a == n and br == 0:
        # helper columns taken up to column scalars: 1_{A x B} is a sum of
        # helper columns, so the cover is NOT branched along E_F (Note §3.3)
        return (a - 2) * (b - 2)
    return (a - 2) * (b - 2) - 1


def certify(n, r0, k, beta_r, beta_h, v, proj):
    """Return (ok, s) where s = max ratio required/multiplicity (and 1/order on
    the ramification divisors); ok iff s < 1 and all costs consistent."""
    m = r0 + k
    d = (n - 2) * (m - 2) - 2
    if proj:
        cost = n * (r0 * beta_r + k * beta_h) + v * 2 * comb(k, 2)
    else:
        cost = n * (r0 * beta_r + k * beta_h) + v * comb(k, 2)
    if cost != d or beta_r < 0 or beta_h < 0 or v < 0:
        return False, None
    s = Fr(0)
    for a, br, bh in flats(n, r0, k):
        e = required(n, r0, k, a, br, bh, proj)
        if e <= 0:
            continue
        mult = a * (br * beta_r + bh * beta_h)
        if proj:
            mult += v * 2 * comb(bh, 2)          # z_j - z_l, j,l in B
        else:
            mult += v * comb(bh, 2) * Fr(a, n)  # average one-row Vandermonde
        if mult <= 0:
            return False, None
        s = max(s, Fr(e) / mult)
    if k >= 2:
        if v <= 0:
            return False, None
        s = max(s, 1 / Fr(v))   # order along R^+ (and R^- in proj case) is v
    return s < 1, s


def theorem_B(n, m):
    """Uniform weights on X_{n,m} (no quotient)."""
    d = (n - 2) * (m - 2) - 2
    if d <= 0:
        return False, None
    beta = Fr(d, n * m)
    return certify(n, m, 0, beta, Fr(0), Fr(0), False)


def theorem_B_criterion(n, m):
    return (n - 2) * (m - 2) > 2 and (m - 2) < 2 * (n - 2) and (n - 2) < 2 * (m - 2)


def families(n, r0, k, rowq, helq):
    """Divisor families, each symmetrised over S_n x S_r0 x S_k (WLOG: flat types
    and costs are invariant, the problem is convex).  Entry:
      name -> (cost, mult(a,br,bh), order on one R_hel^+_{jl}, order on one R_row^+_{ii'})
    cost in w-degrees; multiplicities along L_{A,B} (Note §2.3 / §3.2)."""
    F = {}
    if r0 >= 1:
        F['w_rat'] = (n * r0, lambda a, br, bh: a * br, 0, 0)
    if k >= 1:
        F['w_hel'] = (n * k, lambda a, br, bh: a * bh, 0, 0)
    P = comb(n, 2)
    # sum over all pairs i<i' of (Y_i - Y_i'): mult 2 per pair inside A
    F['Ydiff'] = (2 * P, lambda a, br, bh: 2 * comb(a, 2), 0, 1)
    if r0 >= 2:
        F['z_rr'] = (2 * comb(r0, 2), lambda a, br, bh: 2 * comb(br, 2), 0, 0)
    if r0 >= 1 and k >= 1:
        F['z_rh'] = (2 * r0 * k, lambda a, br, bh: 2 * br * bh, 0, 0)
    if k >= 2:
        # Delta_h = prod_{j<l helper}(z_j - z_l): order 1 on R^+_{jl} (and R^-)
        F['z_hh'] = (2 * comb(k, 2), lambda a, br, bh: 2 * comb(bh, 2), 1, 0)
        # one-row Vandermonde prod_{j<l}(w_ij - w_il), averaged over the n rows
        F['vand_row'] = (comb(k, 2), lambda a, br, bh: Fr(a, n) * comb(bh, 2), 1, 0)
    if rowq and r0 >= 1:
        # one-column Vandermonde prod_{i<i'}(w_ij - w_i'j), averaged over rational cols
        F['vand_col_r'] = (P, lambda a, br, bh: Fr(br, r0) * comb(a, 2), 0, 1)
    if rowq and k >= 1:
        F['vand_col_h'] = (P, lambda a, br, bh: Fr(bh, k) * comb(a, 2), 0, 1)
    if not helq:
        for key in list(F):
            c, mu, oh, orw = F[key]
            F[key] = (c, mu, 0, orw)
    if not rowq:
        for key in list(F):
            c, mu, oh, orw = F[key]
            F[key] = (c, mu, oh, 0)
    return F


def unbranched(n, r0, k, a, br, bh):
    """On X/N_h (helper columns up to sign), E_F is unbranched iff the monodromy
    1_{AxB} lies in <1, helper column vectors>: A = all rows and B inside the
    helper columns, or B containing every rational column."""
    return a == n and (br == 0 or br == r0)


def lp_certificate(n, r0, k, rowq=False, helq=True, proj=False):
    """Maximise t s.t. a test divisor D of degree d has mult >= t*e on every flat
    and order >= t on every ramification divisor.  t > 1 certifies (Lemma 2.4).
    Returns (t_float, exact_t, coeffs) with exact_t recomputed from a rational
    rounding of the LP solution (scaled so the degree is exactly d)."""
    import numpy as np
    from scipy.optimize import linprog
    m = r0 + k
    d = (n - 2) * (m - 2) - 2
    F = families(n, r0, k, rowq, helq)
    if proj and 'vand_row' in F:
        # averaged over helper signs: order 1/2 on each of R^+ and R^- (Note §4)
        c, mu, oh, orw = F['vand_row']
        F['vand_row'] = (c, mu, Fr(oh, 2), orw)
    names = list(F)
    N = len(names)
    A_ub, b_ub = [], []
    def req(a, br, bh):
        if proj and unbranched(n, r0, k, a, br, bh):
            return (a - 2) * (br + bh - 2)
        return (a - 2) * (br + bh - 2) - 1
    fl = [(a, br, bh, req(a, br, bh)) for a, br, bh in flats(n, r0, k)]
    fl = [f for f in fl if f[3] > 0]
    for a, br, bh, e in fl:
        A_ub.append([-float(F[x][1](a, br, bh)) for x in names] + [e])
        b_ub.append(0)
    need_h = helq and k >= 2
    need_r = rowq
    if need_h:
        A_ub.append([-float(F[x][2]) for x in names] + [1]); b_ub.append(0)
    if need_r:
        A_ub.append([-float(F[x][3]) for x in names] + [1]); b_ub.append(0)
    A_eq = [[float(F[x][0]) for x in names] + [0]]
    res = linprog(c=[0] * N + [-1], A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[d],
                  bounds=[(0, None)] * (N + 1), method='highs')
    assert res.status == 0
    # exact re-check from a rational rounding
    x = [Fr(max(v, 0.0)).limit_denominator(10 ** 6) for v in res.x[:N]]
    cost = sum(F[nm][0] * xi for nm, xi in zip(names, x))
    x = [xi * d / cost for xi in x]
    t = None
    for a, br, bh, e in fl:
        mu = sum(F[nm][1](a, br, bh) * xi for nm, xi in zip(names, x))
        t = mu / e if t is None else min(t, mu / e)
    if need_h:
        t = min(t, sum(F[nm][2] * xi for nm, xi in zip(names, x)))
    if need_r:
        t = min(t, sum(F[nm][3] * xi for nm, xi in zip(names, x)))
    return res.x[-1], t, dict(zip(names, x))


def genus_CY(n):
    """Genus of C_Y: w_i^2 = Y_i + z (i<=n), smooth c.i. of n-1 quadrics in P^n."""
    return 1 + (n - 3) * 2 ** (n - 2)


def x44_certificate():
    """Hand certificate for X_{4,4} (Note §2.4): D = (1/12) sum_{i<i'} (Y_i-Y_i')
    + (1/12) sum_{j<l} (z_j-z_l).  Degree 2 = d.  Returns min mult/e."""
    n = m = 4
    d = (n - 2) * (m - 2) - 2
    beta = Fr(1, 12)
    cost = beta * 2 * comb(n, 2) + beta * 2 * comb(m, 2)
    assert cost == d
    t = None
    for a in range(1, n + 1):
        for b in range(1, m + 1):
            if (a, b) in [(1, 1), (n, m)]:
                continue
            e = (a - 2) * (b - 2) - 1
            if e <= 0:
                continue
            mu = beta * a * (a - 1) + beta * b * (b - 1)
            t = mu / e if t is None else min(t, mu / e)
    return t


def main():
    out = []
    # --- Theorem B -------------------------------------------------------
    t44 = x44_certificate()
    assert t44 == Fr(3, 2)
    out.append(f"X_(4,4): hand certificate (Y- and z-differences), min mult/e = {t44} > 1 [exact]")
    # older uniform-weight criterion (Note §2.5, kept as an independent check)
    for n in range(3, 31):
        for m in range(3, 31):
            ok, _ = theorem_B(n, m)
            assert ok == theorem_B_criterion(n, m), (n, m)
    out.append("uniform w-weights pass iff (n-2)(m-2)>2, |n-m| small (criterion) for 3<=n,m<=30 [exact]")
    # consistency of the induction conclusion: direct LP certificates, 4<=n,m<=16
    bad = []
    for n in range(4, 17):
        for m in range(4, 17):
            _, t, _ = lp_certificate(n, m, 0, helq=False)
            if not t > 1:
                bad.append((n, m))
    assert not bad, bad
    out.append("direct LP certificates exist for every X_(n,m), 4<=n,m<=16 (consistency) [exact]")
    # control: m = 3 cannot be certified (LP optimum is exactly 1)
    for n in range(5, 17):   # n = 4: no flat with e > 0 besides the vertex
        tf, _, _ = lp_certificate(n, 3, 0, helq=False)
        assert tf <= 1 + 1e-9
    out.append("control: X_(n,3), 5<=n<=16: LP optimum <= 1 (abelian fibration) [numerical LP]")

    # --- Theorem C: X_{n, r0+k} / S_k ------------------------------------
    out.append("Theorem C base cases n0(r0,k) = least n with an exact certificate:")
    n0 = {}
    for r0 in (0, 1, 3):
        row = []
        for k in range(2, 13):
            if r0 + k < 4:
                continue
            n = 4
            while n <= 40:
                _, t, _ = lp_certificate(n, r0, k)
                if t > 1:
                    break
                n += 1
            n0[(r0, k)] = n
            row.append(f"k={k}:{n}")
        out.append(f"  r0={r0}: " + " ".join(row))
    for r0 in (0, 1, 3):
        assert n0[(r0, 8)] <= 13 and all(n0[(r0, k)] <= 13 for k in range(2, 9) if (r0, k) in n0)
    out.append("  => for n >= 13, every k <= 8 and r0 in {0,1,3} (r0+k>=4): certified (with induction) [exact]")
    # the Elliptic Shifts value k = n-5, r0 = 3
    shifts = []
    for n in range(9, 21):
        tf, t, _ = lp_certificate(n, 3, n - 5)
        shifts.append(f"n={n}:{'OK' if t > 1 else 'no'}({float(tf):.4f})")
    out.append("Elliptic Shifts value (r0,k)=(3,n-5): " + " ".join(shifts))
    _, t, _ = lp_certificate(9, 1, 5)
    assert t > 1
    out.append("  n=9 variant (r0,k)=(1,5): certified [exact]")
    # --- projective witnesses: helper columns up to scalar (X / N_h) -------
    for (r0, k) in [(0, 4), (1, 3), (2, 2), (3, 1)]:
        _, t, _ = lp_certificate(5, r0, k, helq=False, proj=True)
        assert t > 1, (r0, k)
        tf, _, _ = lp_certificate(4, r0, k, helq=False, proj=True)
        assert tf <= 1 + 1e-9
    out.append("projective, fixed helper field: base cases n=5, r0+k=4 all certified; "
               "n=4 not (elliptic D_Y) [exact / numerical LP]")
    rowsP = []
    for r0 in (0, 1, 3):
        row = []
        for k in range(2, 13):
            if r0 + k < 4:
                continue
            n = 5
            while n <= 45:
                _, t, _ = lp_certificate(n, r0, k, proj=True)
                if t > 1:
                    break
                n += 1
            assert n == 2 * k + 3, (r0, k, n)
            row.append(f"k={k}:{n}")
        rowsP.append(f"  r0={r0}: " + " ".join(row))
    out.append("projective + S_k: least certified n0 = 2k+3 for every listed (r0,k) [exact]:")
    out += rowsP
    out.append("  projective Elliptic Shifts value (3,n-5), LP optimum: " +
               " ".join(f"n={n}:{lp_certificate(n, 3, n - 5, proj=True)[0]:.4f}"
                        for n in range(9, 21)))
    # uniruled side: k >= g(C_Y)+1
    out.append("ordinary X/S_k uniruled for k >= g(C_Y)+1: " +
               " ".join(f"n={n}:{genus_CY(n)+1}" for n in range(4, 15)))
    out.append("projective X/(N_h S_k) uniruled for k >= g(D_Y)+1, g(D_Y)=1+(n-4)2^(n-3): " +
               " ".join(f"n={n}:{2 + (n - 4) * 2 ** (n - 3)}" for n in range(5, 15)))
    print("\n".join(out))


if __name__ == "__main__":
    main()
