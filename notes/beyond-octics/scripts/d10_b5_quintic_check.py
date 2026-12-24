"""
Numerical end-to-end check of the friend's route (row B5 with a P-coefficient quintic graph)
for nonics and decics over P, any signature, including totally real.

Mechanism (written proof: notes/beyond-octics/D9-D10-quintic-graphs.md; this checks each step on concrete inputs):
  1. u in V(p1,p3): a P-point (rational start + rational direction + real root of a cubic),
     chosen with balanced signs of its real embeddings.
  2. S = {v : T(v)=0, T(u^2 v)=0}; Q_u(v) = T(u v^2) on S has u in its radical.  Need a totally
     isotropic 2-plane W of Q_u on S, not containing u (Witt index >= 2 on S/<u>).
  3. Binary cubic T(v^3) on W -> real root -> v.  Then the line <u,v> lies in V(p1,p3).
  4. Binary quintic T(w^5) on <u,v> -> real root -> w in V(p1,p3,p5).
  5. char poly of w has sigma_1 = sigma_3 = sigma_5 = 0, so
        decic : chi(t)   = E(t^2) - (s7 t^3 + s9 t),  E(x) = x^5 + s2 x^4 + s4 x^3 + s6 x^2 + s8 x + s10
        nonic : t chi(t) = E(t^2) - (s7 t^3 + s9 t),  E(x) = x^5 + s2 x^4 + s4 x^3 + s6 x^2 + s8 x
     i.e. crossing the P-quintic graph y=E(x) with the cubic Bezier (t^2, s7 t^3 + s9 t).
  6. alpha = Psi(w) by linear algebra; each real root t of chi gives a real root of f.

Only steps 1-4 use anything beyond field operations: square roots of positive numbers
(normalising the isotropic plane) and real roots of polynomials of degree 3 and 5.
Here everything is done in floating point (mpmath, 60 digits): this checks the algebra
and the signature claims, not membership in P.
"""
import random
import mpmath as mp
import sympy as sp

mp.mp.dps = 60
X = sp.symbols('x')


def make_poly(n, r, seed):
    """Irreducible integer polynomial of degree n with exactly r real roots."""
    rng = random.Random(seed)
    while True:
        reals = rng.sample(range(-25, 26), r)
        f = sp.Integer(1)
        for a in reals:
            f *= (X - a)
        for _ in range((n - r) // 2):
            p = rng.randint(-6, 6)
            q = rng.randint(1, 30)
            f *= (X**2 + p * X + p * p + q)   # discriminant -3p^2-4q < 0
        f = sp.expand(f + sum(rng.randint(-3, 3) * X**k for k in range(0, n - 2)))
        P = sp.Poly(f, X)
        if len(sp.real_roots(P)) != r:
            continue
        if len(sp.factor_list(f)[1]) == 1 and sp.factor_list(f)[1][0][1] == 1:
            return P


def roots_of(P):
    coeffs = [int(c) for c in P.all_coeffs()]
    rts = mp.polyroots(coeffs, maxsteps=400, extraprec=400)
    rts = [mp.mpf(z.real) if abs(z.imag) < mp.mpf(10)**-40 else z for z in rts]
    return rts


class Alg:
    """Etale algebra Q[x]/f represented by embeddings sigma_j(x)."""

    def __init__(self, P):
        self.n = P.degree()
        self.al = roots_of(P)
        self.V = mp.matrix([[a**k for k in range(self.n)] for a in self.al])

    def emb(self, c):  # coefficient vector -> embedding vector
        return [sum(self.V[j, k] * c[k] for k in range(self.n)) for j in range(self.n)]

    def T(self, e):    # trace of an element given by its embeddings
        return mp.re(sum(e))


def mul(*es):
    out = [mp.mpf(1)] * len(es[0])
    for e in es:
        out = [a * b for a, b in zip(out, e)]
    return out


def lin(a, e1, b, e2):
    return [a * x + b * y for x, y in zip(e1, e2)]


def real_roots_poly(cs):
    """Real roots of sum cs[i] x^(deg-i) (highest first)."""
    while abs(cs[0]) < mp.mpf(10)**-45:
        cs = cs[1:]
    rts = mp.polyroots(cs, maxsteps=400, extraprec=400)
    return [mp.re(z) for z in rts if abs(mp.im(z)) < mp.mpf(10)**-25]


def run(P, label, kpos, seed=None):
    """seed = (reals, cplx): an exact smooth point s0 of {T = T3 = 0} (d10_b5_sign_points.py),
    used as the starting point of step 1 instead of a random target."""
    A = Alg(P)
    n = A.n
    al = A.al
    real_idx = [j for j in range(n) if not isinstance(al[j], mp.mpc)]
    r = len(real_idx)
    print(f"\n=== {label}: degree {n}, real roots {r}, f = {P.as_expr()}")

    # ---- step 1: P-point u on V(p1,p3) with kpos positive real embeddings
    rng = random.Random(1)
    # target embedding vector: kpos positive, r-kpos negative real coords; complex coords conj pairs
    tgt = [None] * n
    reals_sorted = real_idx[:]
    for i, j in enumerate(reals_sorted):
        tgt[j] = mp.mpf(rng.uniform(1, 2)) * (1 if i < kpos else -1)
    done = set(real_idx)
    for j in range(n):
        if j in done:
            continue
        # partner = conjugate root
        jj = min((k for k in range(n) if k not in done and k != j),
                 key=lambda k: abs(al[k] - mp.conj(al[j])))
        z = mp.mpc(rng.uniform(-1, 1), rng.uniform(-1, 1))
        tgt[j], tgt[jj] = z, mp.conj(z)
        done |= {j, jj}

    if seed is not None:
        sreals, scplx = seed
        done = set(real_idx)
        for i, j in enumerate(reals_sorted):
            tgt[j] = mp.mpf(sp.N(sreals[i], 70))
        ci = 0
        for j in range(n):
            if j in done:
                continue
            jj = min((k for k in range(n) if k not in done and k != j),
                     key=lambda k: abs(al[k] - mp.conj(al[j])))
            z = mp.mpc(sp.N(sp.re(scplx[ci]), 70), sp.N(sp.im(scplx[ci]), 70))
            tgt[j], tgt[jj] = z, mp.conj(z)
            done |= {j, jj}
            ci += 1

    # adjust shift and scale of the negative real block so that sum = 0 and sum of cubes = 0
    neg = [j for i, j in enumerate(reals_sorted) if i >= kpos]

    def adjusted(g, b):
        e = tgt[:]
        for j in neg:
            e[j] = e[j] * b
        return [x + g for x in e]

    def F(g, b):
        e = adjusted(g, b)
        return [mp.re(sum(e)), mp.re(sum(x**3 for x in e))]
    if seed is None:
        g0, b0 = mp.findroot(F, (mp.mpf(0), mp.mpf(1)))
        s0 = adjusted(g0, b0)
    else:
        s0 = tgt[:]          # already on {T = T3 = 0}, smooth, with the wanted sign pattern
    # rationalise the coefficient vector (a P-point start), then force T=0 exactly
    c0 = mp.lu_solve(A.V, mp.matrix(s0))
    c0 = [mp.mpf(sp.Rational(str(mp.nstr(mp.re(c0[k]), 12)))) for k in range(n)]
    one = [mp.mpf(1)] + [mp.mpf(0)] * (n - 1)
    e0 = A.emb(c0)
    c0 = [c0[k] - (A.T(e0) / n) * one[k] for k in range(n)]
    e0 = A.emb(c0)
    # rational direction d with T(d)=0 approximating the p3-gradient
    gr = [3 * x**2 for x in e0]
    gr = [x - sum(gr) / n for x in gr]
    d = mp.lu_solve(A.V, mp.matrix(gr))
    d = [mp.mpf(sp.Rational(str(mp.nstr(mp.re(d[k]), 12)))) for k in range(n)]
    ed = A.emb(d)
    ed = [x - A.T(ed) / n for x in ed]
    cub = [A.T(mul(ed, ed, ed)), 3 * A.T(mul(e0, ed, ed)), 3 * A.T(mul(e0, e0, ed)), A.T(mul(e0, e0, e0))]
    lam = min(real_roots_poly(cub), key=abs)
    eu = lin(1, e0, lam, ed)
    signs = [int(mp.sign(eu[j])) for j in real_idx]
    print(f"step 1: u in V(p1,p3): T(u)={mp.nstr(A.T(eu),3)}, T(u^3)={mp.nstr(A.T(mul(eu,eu,eu)),3)}, "
          f"lambda={mp.nstr(lam,5)}, real signs +{signs.count(1)}/-{signs.count(-1)}")

    # ---- step 2: S, Gram matrix of Q_u, totally isotropic plane avoiding u
    l1 = [mp.re(sum(al[j]**k for j in range(n))) for k in range(n)]
    l2 = [mp.re(sum(eu[j]**2 * al[j]**k for j in range(n))) for k in range(n)]
    B = mp.matrix([l1, l2])
    U, Sv, Vt = mp.svd_r(B, full_matrices=True)
    N = mp.matrix(n, n - 2)
    for i in range(n - 2):
        for k in range(n):
            N[k, i] = Vt[2 + i, k]
    G = mp.matrix(n, n)
    for k in range(n):
        for l in range(n):
            G[k, l] = mp.re(sum(eu[j] * al[j]**(k + l) for j in range(n)))
    GS = N.T * G * N
    E, Q = mp.eigsy(GS)
    ev = [E[i] for i in range(n - 2)]
    tol = mp.mpf(10)**-30
    pos = [i for i in range(n - 2) if ev[i] > tol]
    negs = [i for i in range(n - 2) if ev[i] < -tol]
    zer = [i for i in range(n - 2) if abs(ev[i]) <= tol]
    print(f"step 2: Q_u on S (dim {n-2}): signature ({len(pos)},{len(negs)}), radical dim {len(zer)} "
          f"(contains u); Witt index on S/<u> = {min(len(pos), len(negs))}")
    if min(len(pos), len(negs)) < 2:
        print("   FAIL: no isotropic plane")
        return

    def col(i):
        return [Q[k, i] for k in range(n - 2)]

    def iso(ip, ineg):
        a = [x / mp.sqrt(ev[ip]) for x in col(ip)]
        b = [x / mp.sqrt(-ev[ineg]) for x in col(ineg)]
        y = [x + z for x, z in zip(a, b)]
        return [sum(N[k, i] * y[i] for i in range(n - 2)) for k in range(n)]
    w1 = A.emb(iso(pos[0], negs[0]))
    w2 = A.emb(iso(pos[1], negs[1]))
    chk = [A.T(mul(eu, w1, w1)), A.T(mul(eu, w2, w2)), A.T(mul(eu, w1, w2)),
           A.T(w1), A.T(w2), A.T(mul(eu, eu, w1)), A.T(mul(eu, eu, w2))]
    print(f"        isotropy / membership residuals: max {mp.nstr(max(abs(x) for x in chk),3)}")

    # ---- step 3: binary cubic on W
    cc = [A.T(mul(w1, w1, w1)), 3 * A.T(mul(w1, w1, w2)), 3 * A.T(mul(w1, w2, w2)), A.T(mul(w2, w2, w2))]
    x3 = real_roots_poly(cc)[0]
    ev_ = lin(x3, w1, 1, w2)
    res = []
    for (a, b) in [(1, 0), (0, 1), (1, 1), (mp.mpf('0.37'), mp.mpf('-1.9'))]:
        z = lin(a, eu, b, ev_)
        res += [A.T(z), A.T(mul(z, z, z))]
    print(f"step 3: line <u,v> in V(p1,p3): max |T|,|T(.^3)| on 4 points = {mp.nstr(max(abs(x) for x in res),3)}")

    # ---- step 4: binary quintic on the line
    from math import comb
    qc = []
    for i in range(6):  # coefficient of x^(5-i): T(u^(5-i) v^i)
        qc.append(comb(5, i) * A.T(mul(*([eu] * (5 - i) + [ev_] * i))))
    x5 = real_roots_poly(qc)[0]
    ew = lin(x5, eu, 1, ev_)
    ps = [A.T(mul(*([ew] * k))) for k in range(1, n + 1)]
    print(f"step 4: w in V(p1,p3,p5): p1,p3,p5 = {mp.nstr(ps[0],3)}, {mp.nstr(ps[2],3)}, {mp.nstr(ps[4],3)};"
          f"  p2 = {mp.nstr(ps[1],6)}")
    mind = min(abs(ew[i] - ew[j]) for i in range(n) for j in range(i + 1, n))
    print(f"        min distance between conjugates of w = {mp.nstr(mind,5)} (primitive iff > 0)")

    # ---- step 5: char poly, quintic graph E, Bezier (t^2, s7 t^3 + s9 t)
    # chi(t) = prod (t - w_j);  coefficients via polynomial multiplication
    poly = [mp.mpc(1)]
    for z in ew:
        poly = [a - z * b for a, b in zip(poly + [0], [0] + poly)]
    poly = [mp.re(c) for c in poly]          # poly[i] = coeff of t^(n-i)
    sig = [(-1)**i * poly[i] for i in range(n + 1)]  # elementary symmetric functions
    print(f"step 5: sigma_1, sigma_3, sigma_5 = {mp.nstr(sig[1],3)}, {mp.nstr(sig[3],3)}, {mp.nstr(sig[5],3)}")
    if n == 10:
        Ecoef = [1, sig[2], sig[4], sig[6], sig[8], sig[10]]
    else:
        Ecoef = [1, sig[2], sig[4], sig[6], sig[8], 0]
    s7, s9 = sig[7], sig[9]

    def E_(x):
        return sum(Ecoef[i] * x**(5 - i) for i in range(6))
    realw = [ew[j] for j in real_idx]
    crossing_res = max(abs(E_(t**2) - (s7 * t**3 + s9 * t)) for t in realw)
    print(f"        crossing y=E(x) with (t^2, s7 t^3 + s9 t): max residual at the {len(realw)} real t = "
          f"{mp.nstr(crossing_res,3)}")

    # ---- step 6: recover alpha = Psi(w)
    W = mp.matrix([[z**k for k in range(n)] for z in ew])
    psi = mp.lu_solve(W, mp.matrix(al))
    impsi = max(abs(mp.im(psi[k])) for k in range(n))
    psi = [mp.re(psi[k]) for k in range(n)]
    rec = max(abs(sum(psi[k] * ew[j]**k for k in range(n)) - al[j]) for j in real_idx)
    print(f"step 6: Psi has real coefficients (max imag {mp.nstr(impsi,3)}); "
          f"max |Psi(t) - alpha| over real roots = {mp.nstr(rec,3)}")


if __name__ == "__main__":
    cases = [
        (9, 9, 4, 11, "totally real nonic"),
        (9, 9, 5, 12, "totally real nonic (5 positive)"),
        (10, 10, 5, 13, "totally real decic"),
        (9, 7, 3, 14, "nonic r=7"),
        (9, 5, 2, 15, "nonic r=5"),
        (10, 8, 4, 16, "decic r=8 (s=1)"),
        (10, 2, 1, 17, "decic r=2"),
    ]
    print("##### Part A: random starting points (real block adjusted, complex coordinates generic)")
    for n, r, kpos, seed, label in cases:
        P = make_poly(n, r, seed)
        run(P, label, kpos)
    # Part B: every signature with r >= 1, starting from the exact points of d10_b5_sign_points.py
    from d10_b5_sign_points import SPECIAL, real_block, allowed
    print()
    print("##### Part B: all signatures with a real root, exact smooth starting points")
    for n in (9, 10):
        for s in range(0, n // 2 + 1):
            r = n - 2 * s
            if r < 1:
                continue
            if (r, s) in SPECIAL:
                k, reals, cplx = SPECIAL[(r, s)]
            else:
                k = next(kk for kk in allowed(r, s) if (kk, r - kk) == (1, 1) or (kk >= 2 and r - kk >= 2))
                reals, cplx = real_block(k, r - k), [sp.I] * s
            P = make_poly(n, r, 100 + 10 * n + r)
            run(P, f"n={n} (r,s)=({r},{s}), k={k}", k, seed=(reals, cplx))
