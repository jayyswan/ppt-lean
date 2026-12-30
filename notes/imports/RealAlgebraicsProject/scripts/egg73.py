# Session 73: row EQ = Arya's egg x P-affine image of a Q-quintic graph (T5), and its sub-row
# egg x (P-affine image of y = x^5).
# Egg (repo eggCurve): a^2 (D(X) - 2Y)^2 = D(X)^2 X (2a - X), D = d0 + d1 X, genuine iff D != 0 on [0, 2a].
# Modes:
#   plant <seed> : build an egg and the image of y = S(x) with X = al x + be, Y = ga x + de S(x) + ep;
#                  check that the crossing polynomial is (T)^2 + c'(x - rho)^2 (x - nu1)(x - nu2) with c' > 0
#   reach <shape> <restarts> <steps> <seed> : hill-climb the number of real crossings,
#                  shape = x5 (T = x^5 + l1 x + l0) or gen (T = x^5 + c3 x^3 + c2 x^2 + l1 x + l0),
#                  genuine eggs only (rho outside [nu1, nu2]), c' > 0
import sys, numpy as np

def crosspoly(T, cp, rho, n1, n2):
    q = np.poly1d([float(cp)])*np.poly1d([1, -rho])*np.poly1d([1, -rho])*np.poly1d([1, -n1])*np.poly1d([1, -n2])
    return T*T + q

def nreal(P):
    r = P.r
    return int(np.sum(np.abs(r.imag) < 1e-7*(1 + np.abs(r.real))))

def nreal_robust(T, cp, rho, n1, n2, M=4000):
    # all real roots lie in [n1, n2] (outside, T^2 >= 0 and q4 > 0); count sign changes of T^2 + q4 there,
    # on a grid refined at the real parts of the numerical roots
    q = np.poly1d([float(cp)])*np.poly1d([1, -rho])*np.poly1d([1, -rho])*np.poly1d([1, -n1])*np.poly1d([1, -n2])
    P = T*T + q
    cand = [z.real for z in P.r if n1 < z.real < n2]
    xs = np.sort(np.concatenate([np.linspace(n1, n2, M), np.array(cand) + 1e-9, np.array(cand) - 1e-9]))
    g = T(xs)**2 + q(xs)
    sg = np.sign(g); sg = sg[sg != 0]
    return int(np.sum(sg[1:] != sg[:-1]))

def plant(seed):
    rng = np.random.default_rng(seed)
    a = 1 + rng.random(); d0 = 1 + rng.random(); d1 = rng.normal()
    al, be, ga, de, ep = rng.normal(size=5)
    S = np.poly1d([1, 0, rng.integers(-3, 4), rng.integers(-3, 4), 0, 0])
    X = np.poly1d([al, be]); Y = np.poly1d([ga, ep]) + de*S
    D = d0 + d1*X
    P = a**2*(D - 2*Y)**2 - D**2*X*(2*a - X)
    P = np.poly1d(P.coeffs/P.coeffs[0])
    # predicted: T = S + linear, rho = root of D(X(x)), nu = roots of X(2a - X)
    rho = (-d0/d1 - be)/al; n1, n2 = sorted([-be/al, (2*a - be)/al])
    cp = d1**2*al**4/(4*a**2*de**2)
    # T: polynomial square root of P to degree 5
    c = P.coeffs
    # D - 2Y = -2 de (S - ((d1 al - 2 ga) x + d0 + d1 be - 2 ep)/(2 de)) = -2 de T
    T = S - np.poly1d([(d1*al - 2*ga)/(2*de), (d0 + d1*be - 2*ep)/(2*de)])
    Q = crosspoly(T, cp, rho, n1, n2)
    print('seed', seed, ' max coefficient error', np.abs((P - Q).coeffs).max(), ' rho', round(rho, 4), ' [nu1,nu2]', round(n1, 4), round(n2, 4), ' genuine', not (n1 <= rho <= n2), ' real crossings', nreal(P))

def reach(shape, restarts, steps, seed):
    rng = np.random.default_rng(seed)
    best_all = []
    for R in range(restarts):
        def make(v):
            if shape == 'x5':
                l1, l0, lc, rho, n1, w = v; c3 = c2 = 0.0
            elif shape == 'c3only':
                l1, l0, lc, rho, n1, w, c3 = v; c2 = 0.0
            elif shape == 'c2only':
                l1, l0, lc, rho, n1, w, c2 = v; c3 = 0.0
            else:
                l1, l0, lc, rho, n1, w, c3, c2 = v
            n2 = n1 + abs(w) + 1e-3
            if n1 <= rho <= n2 or abs(lc) > 8: return None
            T = np.poly1d([1, 0, c3, c2, l1, l0])
            return (T, np.exp(lc), rho, n1, n2)
        dim = {'x5': 6, 'c3only': 7, 'c2only': 7}.get(shape, 8)
        v = rng.normal(size=dim)*2
        while make(v) is None: v = rng.normal(size=dim)*2
        cur = nreal_robust(*make(v)); sc = 1.0
        for it in range(steps):
            w = v + sc*rng.normal(size=dim)
            P = make(w)
            if P is None: continue
            k = nreal_robust(*P)
            if k >= cur:
                v, cur = w, k
            if it % 300 == 299: sc = max(sc*0.7, 0.05)
        best_all.append(cur)
        if cur >= 8 and not hasattr(reach, 'saved%d' % cur):
            setattr(reach, 'saved%d' % cur, True); np.save('egg%d_%s.npy' % (cur, shape), v)
    vals, cnt = np.unique(best_all, return_counts=True)
    print('shape', shape, 'best per restart:', dict(zip(vals.tolist(), cnt.tolist())))

if __name__ == '__main__':
    m = sys.argv[1]
    if m == 'plant':
        for s in range(int(sys.argv[2]), int(sys.argv[2]) + 4): plant(s)
    else:
        reach(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
