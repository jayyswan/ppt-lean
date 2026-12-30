# Session 73: row Q10 = power law x^10 x P-affine image of a Q-quintic graph.
# Modes:
#   sym            : invariant J of the quintic part, in e_k and in power sums on V_4 (sympy)
#   plant <seed>   : planted crossing (a x + e)^10 = c x + d S0(x) + f, check e1..e4 = 0 and J = sigma3^3/sigma2^2
#   real <r> <N> <seed> : N real points of V_4 (degree 10) in R^r x C^s by Newton, range and sign of J
import sys, numpy as np

def sym():
    import sympy as sp
    X, Y = sp.symbols('X Y')
    q5, q4, q3, q2 = sp.symbols('q5 q4 q3 q2')
    Q = q5*X**5 + q4*X**4 + q3*X**3 + q2*X**2
    h = -q4/(5*q5)
    Qs = sp.expand(Q.subs(X, Y + h))
    c3 = sp.simplify(Qs.coeff(Y, 3)); c2 = sp.simplify(Qs.coeff(Y, 2))
    print('c3 =', sp.factor(c3)); print('c2 =', sp.factor(c2))
    J = sp.factor(c3**3/(q5*c2**2))
    print('J = c3^3/(q5 c2^2) =', J)
    # invariance check: Q -> lam*Q(a X + b) mod linear
    lam, a, b = sp.symbols('lam a b')
    Q2 = sp.expand(lam*Q.subs(X, a*X + b))
    nq = [Q2.coeff(X, k) for k in (5, 4, 3, 2)]
    J2 = J.subs({q5: nq[0], q4: nq[1], q3: nq[2], q2: nq[3]}, simultaneous=True)
    print('invariance (should be 0):', sp.simplify(J2 - J))
    # on V_4: e1..e4 = 0, so q5 = -e5, q4 = e6, q3 = -e7, q2 = e8 ; Newton: e5 = p5/5, e6 = -p6/6, e7 = p7/7, e8 = -p8/8 + p4... (p4 = 0) ; check
    p = sp.symbols('p1:11'); e = [sp.Integer(1)] + list(sp.symbols('e1:11'))
    # Newton identities k e_k = sum_{i=1}^k (-1)^(i-1) e_{k-i} p_i
    sol = {}
    for k in range(1, 9):
        expr = sum((-1)**(i-1)*e[k-i]*p[i-1] for i in range(1, k+1))/k
        expr = expr.subs(sol)
        sol[e[k]] = sp.expand(expr.subs({p[0]: 0, p[1]: 0, p[2]: 0, p[3]: 0}))
    print('on V_4: e5..e8 =', [sol[e[k]] for k in (5, 6, 7, 8)])
    Jp = sp.factor(J.subs({q5: -sol[e[5]], q4: sol[e[6]], q3: -sol[e[7]], q2: sol[e[8]]}))
    print('J in power sums on V_4 =', Jp)
    num, den = sp.fraction(Jp)
    print('numerator factors:', sp.factor_list(num)); print('denominator factors:', sp.factor_list(den))

def esym(roots):
    return np.poly(roots)  # coefficients of prod (x - r): [1, -e1, e2, -e3, ...]

def Jnum(roots):
    c = np.real_if_close(esym(roots), tol=1e6)
    # chi = X^10 + c[1] X^9 + ... ; quintic part coefficients q5..q2 = c[5], c[6], c[7], c[8]
    q5, q4, q3, q2 = c[5], c[6], c[7], c[8]
    h = -q4/(5*q5)
    c3 = 10*q5*h**2 + 4*q4*h + q3
    c2 = 10*q5*h**3 + 6*q4*h**2 + 3*q3*h + q2
    return c, c3**3/(q5*c2**2)

def plant(seed):
    rng = np.random.default_rng(seed)
    s3, s2 = rng.integers(-5, 6, 2); s2 = s2 if s2 != 0 else 1
    a, e, d, c, f = rng.normal(size=5)
    S0 = np.array([1, 0, s3, s2, 0, 0], float)
    # (a x + e)^10 - c x - d S0(x) - f
    P = np.poly1d([a, e])**10 - np.poly1d([c, 0]) - d*np.poly1d(S0) - np.poly1d([f])
    xr = P.r
    Xr = a*xr + e
    co, J = Jnum(Xr)
    print('seed', seed, 'S0 = x^5 + %d x^3 + %d x^2' % (s3, s2))
    print('  |e1..e4| =', np.abs(co[1:5]).max(), ' J =', np.real(J), ' sigma3^3/sigma2^2 =', s3**3/s2**2)
    print('  real crossings:', int(np.sum(np.abs(xr.imag) < 1e-9)))

def realify(z, r):
    s = (len(z) - r)//2
    return np.concatenate([z[:r], z[r:r+s] + 1j*z[r+s:], z[r:r+s] - 1j*z[r+s:]])

def F(z, r, n=10):
    w = realify(z, r)
    out = [np.real(np.sum(w**k)) for k in range(1, 5)]
    return np.array(out)

def real(r, N, seed):
    rng = np.random.default_rng(seed)
    n = 10; Js = []; tries = 0
    while len(Js) < N and tries < 50*N:
        tries += 1
        z = rng.normal(size=n)
        for it in range(80):
            Fz = F(z, r)
            if np.linalg.norm(Fz) < 1e-13: break
            Jm = np.zeros((4, n)); hh = 1e-7
            for j in range(n):
                dz = np.zeros(n); dz[j] = hh
                Jm[:, j] = (F(z + dz, r) - Fz)/hh
            z = z - np.linalg.pinv(Jm) @ Fz
            if not np.all(np.isfinite(z)): break
        if not np.all(np.isfinite(z)) or np.linalg.norm(F(z, r)) > 1e-10: continue
        w = realify(z, r)
        sep = min(abs(w[i]-w[j]) for i in range(n) for j in range(i+1, n))
        if sep < 1e-6: continue
        co, J = Jnum(w)
        if abs(co[5]) < 1e-8: continue
        Js.append(float(np.real(J)))
    Js = np.array(Js)
    print('r =', r, 'points', len(Js), 'tries', tries)
    if len(Js):
        print('  J range [%.4g, %.4g]; #J<0: %d, #J>0: %d' % (Js.min(), Js.max(), (Js < 0).sum(), (Js > 0).sum()))
        print('  quantiles', np.quantile(Js, [0, .1, .25, .5, .75, .9, 1]).round(4))

if __name__ == '__main__':
    m = sys.argv[1]
    if m == 'sym': sym()
    elif m == 'plant':
        for s in range(int(sys.argv[2]), int(sys.argv[2]) + 4): plant(s)
    elif m == 'real': real(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
