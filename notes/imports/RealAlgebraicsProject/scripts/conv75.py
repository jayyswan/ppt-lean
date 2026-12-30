# conv75.py -- session 75 (S75.1, converse direction).
# Solve the torus conditions of the decic egg x (x^5 - L x^3) row for s in R^r x C^((10-r)/2)
# (conjugate coordinates of K (x) R):
#     Im N(s + i) = 0  [N zeta = 1],   Tr sigma = 0,   Tr sigma c = 0,   C3(c) = 0,
# with c = (s^2 - 1)/(s^2 + 1), sigma = 2s/(s^2 + 1), by damped minimum-norm Gauss-Newton (mpmath).
# Then rebuild the crossing from u = c alone: T = top square root of chi_u (degree 5), q4 = chi_u - T^2,
# and check that q4 has a double root rho, positive leading coefficient, and rho outside [nu1, nu2]
# (a genuine egg), and that T is x^5 - L x^3 + linear after centring (c2 = 0).
# Usage: python3 conv75.py <r> <ntries> <seed>
import sys, random
import mpmath as mp
mp.mp.dps = 50

def conds(s):
    c = [(w * w - 1) / (w * w + 1) for w in s]
    sg = [2 * w / (w * w + 1) for w in s]
    n = len(s)
    N = mp.fprod([w + 1j for w in s])
    m = mp.fsum(c) / n
    C3 = mp.fsum([(w - m)**3 for w in c])
    F = [mp.im(N) / mp.fprod([abs(w + 1j) for w in s]), mp.fsum(sg), mp.fsum([a * b for a, b in zip(sg, c)]), C3]
    return [mp.re(x) if isinstance(x, mp.mpc) else x for x in F]

def realvec(s, r):
    # s: r real coordinates followed by (10-r)/2 complex coordinates (each with its conjugate)
    return s

def expand(x, r, n):
    # x: real parameter vector of length n; first r real, then pairs (re, im)
    s = [mp.mpf(v) for v in x[:r]]
    for k in range((n - r) // 2):
        a, b = x[r + 2 * k], x[r + 2 * k + 1]
        s += [mp.mpc(a, b), mp.mpc(a, -b)]
    return s

def F_of(x, r, n):
    s = expand(x, r, n)
    v = conds(s)
    return [mp.re(w) for w in v]

def solve(r, n, rng):
    x = [mp.mpf(rng.uniform(-2, 2)) for _ in range(n)]
    for it in range(200):
        f = F_of(x, r, n)
        nf = mp.sqrt(mp.fsum([w * w for w in f]))
        if nf < mp.mpf(10)**(-45):
            return x
        h = mp.mpf(10)**(-25)
        J = mp.matrix(len(f), n)
        for j in range(n):
            xp = list(x); xp[j] += h
            fp = F_of(xp, r, n)
            for i in range(len(f)):
                J[i, j] = (fp[i] - f[i]) / h
        # minimum-norm step
        JJt = J * J.T
        lam = mp.mpf(10)**(-30)
        for i in range(len(f)):
            JJt[i, i] += lam
        y = mp.lu_solve(JJt, mp.matrix(f))
        dx = J.T * y
        step = 1
        while step > 1e-6:
            xn = [x[j] - step * dx[j] for j in range(n)]
            fn = F_of(xn, r, n)
            if mp.sqrt(mp.fsum([w * w for w in fn])) < nf:
                x = xn; break
            step /= 2
        else:
            return None
    return None

def charpoly(u):
    E = [mp.mpc(1)]
    for w in u:
        E = [(E[i] if i < len(E) else 0) - (w * E[i - 1] if i >= 1 else 0) for i in range(len(E) + 1)]
    return E

def top_sqrt(chi, d):
    # chi monic degree 2d (descending); T monic degree d with chi - T^2 of degree < d
    T = [mp.mpc(1)] + [mp.mpc(0)] * d
    for k in range(1, d + 1):
        # coefficient of x^(2d-k) in T^2 must match chi
        acc = mp.fsum([T[i] * T[k - i] for i in range(1, k)])
        T[k] = (chi[k] - acc) / 2
    return T

def main():
    r = int(sys.argv[1]); ntries = int(sys.argv[2]); seed = int(sys.argv[3])
    n = 10; rng = random.Random(seed)
    ok = 0
    for tr in range(ntries):
        x = solve(r, n, rng)
        if x is None:
            print(f'try {tr}: no convergence'); continue
        s = expand(x, r, n)
        c = [(w * w - 1) / (w * w + 1) for w in s]
        # generator check: distinct c
        sep = min(abs(c[i] - c[j]) for i in range(n) for j in range(i))
        chi = charpoly(c)
        T = top_sqrt(chi, 5)
        T2 = [mp.mpc(0)] * 11
        for i in range(6):
            for j in range(6):
                T2[i + j] += T[i] * T[j]
        q = [chi[k] - T2[k] for k in range(11)]
        q4 = q[6:]  # x^4 .. x^0
        top_resid = max(abs(w) for w in q[:6])
        roots = mp.polyroots([mp.re(w) for w in q4], maxsteps=300, extraprec=300)
        # double root: closest pair
        best = None
        for i in range(4):
            for j in range(i):
                dd = abs(roots[i] - roots[j])
                if best is None or dd < best[0]:
                    best = (dd, i, j)
        dd, i, j = best
        rho = (roots[i] + roots[j]) / 2
        others = [roots[k] for k in range(4) if k not in (i, j)]
        lead = mp.re(q4[0])
        imax = max(abs(mp.im(w)) for w in q4)
        # centred T: shape c2 (coefficient of y^2 after translation killing y^4)
        sh = -T[1] / 5
        # Taylor coefficients of T at sh
        poly = [mp.re(w) for w in T]; coeffs = []
        for k in range(6):
            val = 0
            for co in poly: val = val * sh + co
            coeffs.append(val / mp.factorial(k))
            deg = len(poly) - 1; poly = [poly[a] * (deg - a) for a in range(deg)]
        c2 = coeffs[2]; c3 = coeffs[3]
        nus = sorted([mp.re(w) for w in others]) if max(abs(mp.im(w)) for w in others) < 1e-20 else None
        genuine = nus is not None and lead > 0 and (mp.re(rho) < nus[0] or mp.re(rho) > nus[1])
        realc = sum(1 for w in c if abs(mp.im(w)) < 1e-30)
        print(f'try {tr}: |F| = {mp.nstr(mp.sqrt(mp.fsum([w*w for w in F_of(x, r, n)])), 3)}, real c: {realc}, min sep c = {mp.nstr(sep, 3)}, '
              f'deg(chi - T^2) <= 4 resid {mp.nstr(top_resid, 3)}, double-root gap {mp.nstr(dd, 3)}, |Im rho| {mp.nstr(abs(mp.im(rho)), 3)}, '
              f'lead q4 = {mp.nstr(lead, 4)}, rho = {mp.nstr(mp.re(rho), 5)}, nu = {[mp.nstr(v, 5) for v in nus] if nus else None}, '
              f'c2/c3^(2/3) = {mp.nstr(c2 / abs(c3)**(mp.mpf(2)/3), 3)}, genuine egg: {genuine}')
        ok += genuine
    print(f'genuine eggs: {ok} of {ntries}')

if __name__ == '__main__':
    main()
