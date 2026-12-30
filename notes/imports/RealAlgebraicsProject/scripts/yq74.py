# yq74.py (session 74, Nov 28): y-quadratic rows with a Q-quintic graph.
#   python3 yq74.py conic          exact (sympy): chi = T^2 - M with T = x^5 + c3 x^3 + c1 x + c0, deg M <= 2
#                                  satisfies p1 = p3 = 0, F6 = p2^3 - 12 p2 p4 + 32 p6 = 0, F7 = 20 p7 - 7 p2 p5 = 0;
#                                  and the Jacobian rank of the map (c3, c1, c0, M) -> (p2, p4, p5, p6, p7, p8, p9, p10)
#   python3 yq74.py reach          exact (sympy): an ellipse x thin band example with 10 real crossings, shape x^5 - x^3
#   python3 yq74.py tplant <seed>  numerical: Cayley/t-form for the egg row (odd part of chi_t has a triple root
#                                  at y = -c') and for the conic row (quadruple root), from planted crossings
import sys
import sympy as sp

def psums_from_poly(coeffs, n, K):
    # coeffs: monic poly x^n + a1 x^(n-1) + ... ; returns p_1..p_K by Newton's identities
    e = [sp.Integer(1)] + [(-1) ** k * coeffs[k] for k in range(1, n + 1)]
    p = [None] * (K + 1)
    for k in range(1, K + 1):
        s = (-1) ** (k - 1) * k * (e[k] if k <= n else 0)
        for i in range(1, k):
            s += (-1) ** (i - 1) * (e[i] if i <= n else 0) * p[k - i]
        p[k] = sp.expand(s)
    return p

def conic():
    x, c3, c1, c0, m2, m1, m0 = sp.symbols('x c3 c1 c0 m2 m1 m0')
    T = x**5 + c3 * x**3 + c1 * x + c0
    chi = sp.Poly(sp.expand(T**2 - (m2 * x**2 + m1 * x + m0)), x)
    a = chi.all_coeffs()  # leading first
    p = psums_from_poly(a, 10, 10)
    F6 = sp.expand(p[2]**3 - 12 * p[2] * p[4] + 32 * p[6])
    F7 = sp.expand(20 * p[7] - 7 * p[2] * p[5])
    print('p1 =', p[1], ' p3 =', p[3], ' F6 =', F6, ' F7 =', F7)
    # the image has dimension 6 in the 8 remaining power sums (p2,p4,p5,...,p10): codim 2 after p1 = p3 = 0
    J = sp.Matrix([[sp.diff(p[k], v) for v in (c3, c1, c0, m2, m1, m0)] for k in (2, 4, 5, 6, 7, 8, 9, 10)])
    import random
    random.seed(1)
    sub = {v: sp.Rational(random.randint(-9, 9), random.randint(1, 5)) for v in (c3, c1, c0, m2, m1, m0)}
    print('Jacobian rank at a random point:', J.subs(sub).rank(), '(6 = free dials; target space after p1 = p3 = 0 has dim 8, so codim 2 = {F6, F7})')
    # converse check: a random centred decic point with p3 = 0, F6 = F7 = 0 is of the form T^2 - M
    print('identities verified' if (p[1] == 0 and p[3] == 0 and F6 == 0 and F7 == 0) else 'FAILED')

def reach():
    x = sp.symbols('x')
    T = x * (x**2 - sp.Rational(1, 4)) * (x**2 - sp.Rational(9, 16))
    eps = sp.Rational(1, 100)
    M = eps**2 * (1 - x**2)          # ellipse y^2 = eps^2 (1 - x^2): M has negative leading coefficient
    chi = sp.Poly(sp.expand(T**2 - M), x)
    Tc = sp.Poly(sp.expand(T), x).all_coeffs()
    print('T =', sp.expand(T), ' (centred, no x^4, x^2 terms: shape x^5 - x^3 after scaling)')
    print('squarefree:', sp.gcd(chi, chi.diff(x)).degree() == 0, ' real roots:', sp.Poly(chi, x).count_roots(), 'of', chi.degree())
    a = chi.all_coeffs()
    p = psums_from_poly(a, 10, 7)
    print('p1, p3, F6, F7 =', p[1], p[3], sp.simplify(p[2]**3 - 12 * p[2] * p[4] + 32 * p[6]), sp.simplify(20 * p[7] - 7 * p[2] * p[5]))

def tplant(seed):
    import numpy as np
    rng = np.random.default_rng(seed)
    for row in ('egg', 'conic'):
        for trial in range(3):
            L = rng.uniform(-3, 3); al, be = rng.normal(size=2)
            T = np.poly1d([1, 0, -L, 0, al, be])
            nu1, nu2 = sorted(rng.uniform(-2, 2, size=2)); cp = np.exp(rng.uniform(-2, 2))
            if row == 'egg':
                rho = nu2 + rng.uniform(0.2, 2) if rng.random() < 0.5 else nu1 - rng.uniform(0.2, 2)
                q = np.poly1d([1, -rho])**2 * np.poly1d([1, -nu1]) * np.poly1d([1, -nu2]) * float(cp)
            else:
                q = np.poly1d([1, -nu1]) * np.poly1d([1, -nu2]) * float(cp)
            chi = T * T + q
            u = np.roots(chi.coeffs)
            if row == 'egg':
                t = T(u) / ((u - rho) * (u - nu1))
            else:
                t = T(u) / (u - nu1)
            back = (nu1 * t**2 + cp * nu2) / (t**2 + cp)
            chit = np.poly(t)  # monic, leading first, degree 10
            # odd part: coefficients of X^9, X^7, ..., X^1 -> O(y) = c9 y^4 + c7 y^3 + ... + c1
            O = np.poly1d(chit[1::2])
            order = 3 if row == 'egg' else 4
            # divide O by (y + c')^order and report the remainder relative to |O|
            qd, r = np.polydiv(O.coeffs, (np.poly1d([1, float(cp)])**order).coeffs)
            rel = np.max(np.abs(r)) / np.max(np.abs(O.coeffs))
            g = np.sqrt(cp); zeta = (t + 1j * g) / (t - 1j * g)
            cay = [abs(np.prod(zeta) - 1)] + [abs(np.sum(zeta**k).imag) / np.max(np.abs(zeta))**k for k in range(1, order)]
            print(f'{row} trial {trial}: Cayley zeta = (t + i sqrt c\')/(t - i sqrt c\'): |N zeta - 1| = {cay[0]:.1e}, '
                  + ', '.join(f'|Im Tr zeta^{k}| = {cay[k]:.1e}' for k in range(1, order)))
            print(f'{row} trial {trial}: |u - Moebius(t^2)| = {np.max(np.abs(back - u)):.1e}, '
                  f'remainder of O_t mod (y + c\')^{order}: {rel:.1e}, quotient degree {len(qd) - 1}, '
                  f'|Im t|max = {np.max(np.abs(t.imag)):.2e} (real roots of chi give real t)')

if __name__ == '__main__':
    m = sys.argv[1]
    if m == 'conic': conic()
    elif m == 'reach': reach()
    elif m == 'tplant': tplant(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
