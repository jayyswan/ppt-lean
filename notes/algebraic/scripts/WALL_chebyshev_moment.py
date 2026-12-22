"""WALL_chebyshev_moment.py -- checks for notes/algebraic/Wall-Chebyshev-Moment.md  [exact]

f_{a,c}(x) = T_n(x) + a x + c  (Chebyshev trinomial), M_n = labelled root vectors (Chebyshev moment surface).

Part 1. Identity n^2(1-T_n^2) = (1-x^2) T_n'^2 and the derived membership
        q(x) := n^2(1-(ax+c)^2) - a^2(1-x^2) = n^2(f^2-2fL) + (1-x^2)(f'^2-2af'),  L = ax+c,
        as polynomials in Q[a,c,x], for n <= 30.  (Lemma Q: gcd(f,f') | q.)
Part 2. Independent check of Lemma Q: the locus {deg gcd(f,f') >= 3} in the (a,c)-plane, computed by
        Groebner bases of the principal subresultant coefficients psc_0, psc_1, psc_2, equals
        {(0,1),(0,-1)} (minus those where the deficiency is < 3), for 5 <= n <= NMAX.
        Also prints the deficiency r_+-, = deg gcd at (0,+-1), against floor(n/2), ceil(n/2)-1.
Part 3. Local structure at (0,+-1): the lowest homogeneous part of disc_x(f_{a, c0+c'}) in (a,c')
        has degree r and splits into r pairwise independent linear forms  (xi_i a + c'),
        xi_i the double roots of T_n + c0  (Prop. S local model z_i^2 = l_i).
Part 4. Numbers: m_n = (n-2)(n-1)/2 - n - 1 (K of the closure), r_n = floor(n/2),
        k_n = max(0, ceil((r_n-3)/2)), gamma_n = m_n - (n-1)k_n + 2 (Theorem K), Humbert genus
        g_r = 1 + 2^(r-3)(r-4), discrepancy 3 - r; gamma_n > n and gamma_n - 1 < 1 + sqrt(n!/168).
        TS amendment: c_m + 1 < 1 + sqrt(D!/168) for m = 2 (D >= 8), m = 3 (D >= 10), and all m <= 8 at their thresholds.
Part 5. Totally real points: for |a|+|c| < 1, f_{a,c} has n real roots in (-1,1) (Sturm count, samples).
Part 6. Engine S (p,1), z-model W = {e_k(z)=0, k in [1,2p-1] minus {p-1,p,p+1}} in P^{2p-1} (Prop. N):
        Jacobian rank at a point with p-1 zero coordinates is p-1 < 2p-4 for p >= 4 (W singular along the
        divisor Sigma_0), full rank 2p-4 at a generic point.  [numerical] (mpmath SVD, 50 digits); the
        exact statement is the dimension count of Prop. N.
Run: python3 WALL_chebyshev_moment.py [NMAX]      (default NMAX = 12; sympy; about a minute)
"""
import sys
from math import factorial, isqrt, ceil
import sympy as sp

x, a, c, cp = sp.symbols('x a c cp')


def T(n):
    return sp.chebyshevt(n, x)


def part1():
    print("Part 1: Chebyshev identity and q in (f, f')")
    ok = True
    for n in range(2, 31):
        t = sp.expand(T(n))
        dt = sp.diff(t, x)
        ok &= sp.expand(n**2 * (1 - t**2) - (1 - x**2) * dt**2) == 0
        L = a * x + c
        f = t + L
        df = sp.diff(f, x)
        q = n**2 * (1 - L**2) - a**2 * (1 - x**2)
        ok &= sp.expand(q - (n**2 * (f**2 - 2 * f * L) + (1 - x**2) * (df**2 - 2 * a * df))) == 0
    # q == 0 identically iff a = 0 and c^2 = 1
    q = sp.Poly(n**2 * (1 - (a * x + c)**2) - a**2 * (1 - x**2), x)
    print("  identities hold for n <= 30:", ok)
    print("  coefficients of q in x (n symbolic-free check at n=30):", [sp.factor(co) for co in q.all_coeffs()])
    return ok


def psc_list(f, g, kmax):
    """principal subresultant coefficients psc_0..psc_kmax of f, g in x (coefficients in Q[a,c]).
    Uses the subresultant PRS (Collins); over Q(a,c) the PRS of f, f' is normal (all degrees occur),
    and psc_k is the leading coefficient of the degree-k subresultant."""
    S = sp.subresultants(sp.Poly(f, x), sp.Poly(g, x))
    bydeg = {s.degree(): s for s in S[2:]}
    assert all(k in bydeg for k in range(kmax + 1)), "PRS not normal"
    return [sp.expand(bydeg[k].LC()) for k in range(kmax + 1)]


def deficiency(fx):
    fx = sp.Poly(fx, x)
    return sp.gcd(fx, fx.diff(x)).degree()


def part2(nmax):
    print("Part 2: locus deg gcd(f,f') >= 3 via Groebner of psc_0, psc_1, psc_2")
    ok = True
    for n in range(5, nmax + 1):
        f = sp.expand(T(n) + a * x + c)
        df = sp.diff(f, x)
        P = psc_list(f, df, 2)
        G = sp.groebner(P, a, c, order='lex')
        sols = sp.solve(list(G), [a, c], dict=True)
        sols = sorted([(s[a], s[c]) for s in sols], key=str)
        rp = deficiency(T(n) + 1)
        rm = deficiency(T(n) - 1)
        expect = sorted([(0, cc) for cc, r in ((1, rp), (-1, rm)) if r >= 3], key=str)
        good = (sols == expect) and rp == n // 2 and rm == (n + 1) // 2 - 1 if n % 2 == 0 else (sols == expect)
        if n % 2 == 1:
            good = good and rp == rm == (n - 1) // 2
        ok &= good
        print(f"  n={n}: solutions {sols}; deficiency at c=+1: {rp}, at c=-1: {rm}; ok={good}")
    return ok


def part3(nmax):
    print("Part 3: tangent cone of the discriminant curve at (0, c0)")
    ok = True
    for n in range(7, nmax + 1):
        for c0 in (1, -1):
            g = sp.Poly(T(n) + c0, x)
            r = sp.gcd(g, g.diff(x)).degree()
            if r < 3:
                continue
            f = sp.expand(T(n) + a * x + c0 + cp)
            disc = sp.Poly(sp.discriminant(f, x), a, cp)
            low = min(sum(mon) for mon in disc.monoms())
            lowpart = sum(co * a**i * cp**j for (i, j), co in disc.terms() if i + j == low)
            fac = sp.factor_list(sp.Poly(lowpart.subs(a, 1), cp))  # dehomogenise a = 1
            lin = [fa for fa, e in fac[1]]
            degs = [fa.degree() for fa in lin]
            exps = [e for fa, e in fac[1]]
            # double roots of T_n + c0
            dr = sp.Poly(sp.gcd(g, g.diff(x)), x)
            # expected: product over double roots xi of (xi*a + cp), i.e. at a=1 the poly prod(cp + xi)
            expected = sp.Poly(sp.resultant(dr.as_expr(), cp + x, x), cp)
            same = sp.simplify(sp.Poly(lowpart.subs(a, 1), cp).monic().as_expr() - expected.monic().as_expr()) == 0
            sqf = all(e == 1 for e in exps)
            good = (low == r) and same and sqf and dr.degree() == r
            ok &= good
            print(f"  n={n}, c0={c0:+d}: r={r}, lowest degree of disc = {low}, "
                  f"= prod(xi a + c') over double roots: {same}, squarefree: {sqf}")
    return ok


def isqrt_ceil_check(gm1, n):
    # gm1 < 1 + sqrt(n!/168)  <=>  (gm1-1)^2 < n!/168  (when gm1 >= 1)
    return 168 * (gm1 - 1)**2 < factorial(n)


def part4():
    print("Part 4: numbers for Theorem K, Theorem Ch, amendment to TS")
    ok = True
    print("  n  m_n  r_n  g(H_r)  disc  k_n  gamma_n  gamma_n>n  1+sqrt(n!/168)~")
    for n in range(9, 61):
        m = (n - 2) * (n - 1) // 2 - n - 1
        r = n // 2
        k = max(0, -(-(r - 3) // 2))
        gam = m - (n - 1) * k + 2
        gr = 1 + 2**(r - 3) * (r - 4) if r >= 3 else None
        ok &= gam > n
        ok &= isqrt_ceil_check(gam - 1, n)
        if n <= 20 or n % 10 == 0:
            print(f"  {n:2d} {m:4d} {r:3d} {gr:7d} {3 - r:4d} {k:3d} {gam:6d} {str(gam > n):>8s}"
                  f"  {1 + isqrt(factorial(n) // 168)}")
    # asymptotic: gamma_n <= n^2/2 and 168*(n^2/2)^2 < n! for n >= 9, ratio increasing
    for n in range(9, 400):
        ok &= 168 * (n * n // 2)**2 < factorial(n)
    print("  gamma_n > n and gamma_n - 1 < 1+sqrt(n!/168) for 9 <= n <= 60; 168 (n^2/2)^2 < n! for 9<=n<400:", ok)
    print("  (for n >= 400: n!/(168 (n^2/2)^2) is increasing since (n+1)^4/n^4 < n+1.)")
    # Humbert curve: smooth c.i. of r-2 quadrics in P^{r-1}: deg 2^{r-2}, K = O(r-4)
    okh = all(1 + 2**(r - 2) * (r - 4) // 2 == 1 + 2**(r - 3) * (r - 4) for r in range(4, 30))
    print("  Humbert genus 1+deg*(r-4)/2 = 1+2^(r-3)(r-4):", okh)
    ok &= okh
    print("  TS amendment: c_m+1 < 1+sqrt(D!/168)")
    thr = {2: 8, 3: 10, 4: 11, 5: 13, 6: 14, 7: 15, 8: 17}
    for mm, D0 in thr.items():
        good = True
        for D in range(D0, 400):
            km = D - mm - 1
            cm = km * (km + 1) // 2 - D
            good &= isqrt_ceil_check(cm + 1, D)
        ok &= good
        D = D0
        km = D - mm - 1
        print(f"    m={mm}: from D={D0} (c_m+1={km*(km+1)//2 - D + 1}, 1+sqrt(D!/168)~{1 + isqrt(factorial(D)//168)}): {good}")
    return ok


def part5():
    print("Part 5: totally real points (|a|+|c|<1 gives n real roots in (-1,1))")
    ok = True
    samples = [(sp.Rational(1, 3), sp.Rational(-1, 2)), (sp.Rational(-9, 10), sp.Rational(1, 20)), (0, sp.Rational(99, 100))]
    for n in range(9, 16):
        for (aa, cc) in samples:
            f = sp.Poly(T(n) + aa * x + cc, x)
            cnt = f.count_roots(-1, 1)
            ok &= cnt == n
    print("  Sturm counts all equal n for 9 <= n <= 15 at 3 samples:", ok)
    return ok


def part6():
    import mpmath as mp
    import random
    mp.mp.dps = 50
    print("Part 6: Engine S (p,1) z-model, Jacobian rank on Sigma_0 vs generic  [numerical]")

    def esym(vals, k):
        e = [mp.mpc(1)] + [mp.mpc(0)] * len(vals)
        for v in vals:
            for j in range(len(vals), 0, -1):
                e[j] += e[j - 1] * v
        return e[k] if 0 <= k <= len(vals) else mp.mpc(0)

    def rank(y, S):
        M = mp.matrix(len(S), len(y))
        for r_, k in enumerate(S):
            for i in range(len(y)):
                M[r_, i] = esym(y[:i] + y[i + 1:], k - 1)
        sv = mp.svd_c(M, compute_uv=False)
        return sum(1 for s in sv if abs(s) > mp.mpf(10)**(-30))

    random.seed(1)
    ok = True
    for p in (4, 5, 6, 7):
        S = [k for k in range(1, 2 * p) if k not in (p - 1, p, p + 1)]
        b = [mp.mpf(random.randint(1, 9)) / 7 for _ in range(3)]
        w = mp.polyroots([1] + [0] * (p - 2) + b, maxsteps=200, extraprec=200)   # z^{p+1}+b1 z^2+b2 z+b3
        r0 = rank([mp.mpc(0)] * (p - 1) + list(w), S)
        pent = [1] + [0] * (p - 2) + [b[0], mp.mpf(1) / 3, b[1]] + [0] * (p - 2) + [b[2]]
        rg = rank(list(mp.polyroots(pent, maxsteps=200, extraprec=200)), S)
        good = (r0 == p - 1) and (rg == 2 * p - 4)
        ok &= good
        print(f"  p={p}: equations {len(S)}, rank on Sigma_0 = {r0} (p-1), generic rank = {rg} (2p-4): {good}")
    return ok


if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    res = [part1(), part2(nmax), part3(nmax), part4(), part5(), part6()]
    print("ALL OK:", all(res))
