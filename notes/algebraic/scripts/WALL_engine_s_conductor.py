"""
WALL_engine_s_conductor.py  --  checks for notes/algebraic/Wall-Engine-S-Conductor.md

Engine S (p,1), z-model  W_p = { e_k(y) = 0 : k in [1,2p-1] minus {p-1,p,p+1} } in P^{2p-1},
labelled roots y of the pentanomial F = z^{2p} + b1 z^{p+1} + b2 z^p + b3 z^{p-1} + b4.

Part 1 [exact]  Lemma D identities, p = 4..24:
        E := 2pF - zF' = z^{p-1} q + 2p b4,   q = (p-1)b1 z^2 + p b2 z + (p+1) b3,
        z^{2p-3} R = z^{p-2} r E - 2p b4 F',  r = (p+1)b1 z^2 + p b2 z + (p-1) b3,  R = r q - 4p^2 b4 z^2,
        and R == 0 identically iff b1 = b3 = 0, b2^2 = 4 b4 (the mu_p point F = (z^p + b2/2)^2).
Part 2 [exact mod l]  Lemma C (conductor along Sigma_0): Gamma_p = {e_1 = ... = e_{p-2} = 0} in P^{p-2} is the set of
        (p-2)! rotation classes of (zeta^{s(1)},...,zeta^{s(p-1)}), and its Hilbert function equals that of the complete
        intersection of degrees 1..p-2; the regularity index is c_p = (p-2)(p-3)/2 and delta = (p-2)! c_p / 2.
        (Ranks of evaluation matrices over F_l, l = 1 mod (p-1); rank mod l <= rank in char 0 <= CI value.)  p = 4..7.
Part 3 [numerical]  Theorem 1 (singular locus) spot checks: Jacobian rank of the 2p-4 equations at points of each stratum
        (mpmath SVD, 50 digits).  Smooth <=> rank 2p-4.
Part 4 [exact eliminant, numerical roots]  deficiency-4 points off Sigma_0 and mu_p for p = 4..6: multiplicity patterns,
        the identity q(xi) xi^{p-1} = -2p b4 at the multiple roots, and that the residue relation omega is proportional to q
        (Prop. O: these points are ordinary double points).
Part 5 [exact]  the section budget of Theorem K_S and the bound q_p + 2 against n = 2p, p = 4..30.

Run: python3 WALL_engine_s_conductor.py      (sympy + mpmath; about one minute)
"""
import itertools, math, random
import sympy as sp
import mpmath as mp

z, b1, b2, b3, b4, u = sp.symbols('z b1 b2 b3 b4 u')


def pent(p):
    return z**(2 * p) + b1 * z**(p + 1) + b2 * z**p + b3 * z**(p - 1) + b4


def part1():
    print("Part 1: Lemma D identities  [exact]")
    ok = True
    for p in range(4, 25):
        F = pent(p); dF = sp.diff(F, z)
        q = (p - 1) * b1 * z**2 + p * b2 * z + (p + 1) * b3
        r = (p + 1) * b1 * z**2 + p * b2 * z + (p - 1) * b3
        E = sp.expand(2 * p * F - z * dF)
        R = sp.expand(r * q - 4 * p**2 * b4 * z**2)
        ok &= sp.expand(E - (z**(p - 1) * q + 2 * p * b4)) == 0
        ok &= sp.expand(z**(2 * p - 3) * R - (z**(p - 2) * r * E - 2 * p * b4 * dF)) == 0
        sol = sp.solve(sp.Poly(R, z).all_coeffs(), [b1, b2, b3, b4], dict=True)
        ok &= all(s.get(b1, 0) == 0 and s.get(b3, 0) == 0 and sp.simplify(s.get(b4, b4) - s.get(b2, b2)**2 / 4) == 0
                  for s in sol)
    print("  identities and R==0 <=> mu_p, p=4..24:", ok)
    return ok


def ci_hilbert(degs, nvars, kmax):
    # Hilbert function of a complete intersection of the given degrees in nvars variables
    num = sp.expand(sp.prod([(1 - sp.Symbol('t')**d) for d in degs]))
    t = sp.Symbol('t')
    ser = sp.series(num / (1 - t)**nvars, t, 0, kmax + 1).removeO()
    return [int(ser.coeff(t, k)) for k in range(kmax + 1)]


def rank_mod(rows, l):
    M = [list(rw) for rw in rows]
    rk = 0; ncol = len(M[0]) if M else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % l), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], l - 2, l)
        M[rk] = [(x * inv) % l for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % l:
                f = M[i][c]
                M[i] = [(a - f * b) % l for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def part2():
    print("Part 2: Lemma C, conductor along Sigma_0  [exact mod l]")
    ok = True
    for p in range(4, 8):
        m = p - 1                     # number of small roots
        N = math.factorial(p - 2)
        l = next(l for l in range(2 * m * 5000 + 1, 10**7, 2 * m) if sp.isprime(l))
        g = sp.primitive_root(l); zeta = pow(g, (l - 1) // m, l)
        pts = {}
        for perm in itertools.permutations(range(m)):
            v = [pow(zeta, perm[j], l) for j in range(m)]
            inv0 = pow(v[0], l - 2, l)
            key = tuple((x * inv0) % l for x in v)     # projective normalisation
            pts[key] = v
        pts = list(pts.values())
        # check e_1..e_{m-1} vanish at these points (mod l)
        def esym(v, k):
            e = [1] + [0] * len(v)
            for x in v:
                for j in range(len(v), 0, -1):
                    e[j] = (e[j] + e[j - 1] * x) % l
            return e[k]
        ok &= all(esym(v, k) == 0 for v in pts for k in range(1, m))
        ok &= len(pts) == N
        cp = (p - 2) * (p - 3) // 2
        H_ci = ci_hilbert(list(range(1, p - 1)), m, cp + 1)
        H = []
        for k in range(cp + 2):
            mons = list(itertools.combinations_with_replacement(range(m), k))
            rows = [[math.prod(v[i] for i in mon) % l for v in pts] for mon in mons]
            H.append(rank_mod(rows, l))
        reg = next(k for k in range(cp + 2) if all(H[j] == N for j in range(k, cp + 2)))
        delta = sum(N - h for h in H)
        good = (H == [min(h, N) for h in H_ci]) and reg == cp and 2 * delta == N * cp
        ok &= good
        print(f"  p={p}: N={N} points, H={H}, regularity c_p={reg} (formula {cp}), delta={delta}, 2delta=N*c_p: {2*delta==N*cp}, matches CI: {good}")
    return ok


def jac_rank(y, p):
    S = [k for k in range(1, 2 * p) if k not in (p - 1, p, p + 1)]
    def esym(vals, k):
        e = [mp.mpc(1)] + [mp.mpc(0)] * len(vals)
        for v in vals:
            for j in range(len(vals), 0, -1):
                e[j] += e[j - 1] * v
        return e[k] if 0 <= k <= len(vals) else mp.mpc(0)
    M = mp.matrix(len(S), len(y))
    for r_, k in enumerate(S):
        for i in range(len(y)):
            M[r_, i] = esym(y[:i] + y[i + 1:], k - 1)
    sv = mp.svd_c(M, compute_uv=False)
    return sum(1 for s in sv if abs(s) > mp.mpf(10)**(-25))


def roots_of(coeffs):   # coeffs highest first
    return list(mp.polyroots(coeffs, maxsteps=400, extraprec=400))


def coeffs_F(p, B1, B2, B3, B4):
    co = [mp.mpc(0)] * (2 * p + 1); co[0] = mp.mpc(1)
    co[p - 1] += B1; co[p] += B2; co[p + 1] += B3; co[2 * p] += B4
    return co


def part3():
    print("Part 3: Theorem 1, Jacobian ranks on the strata  [numerical]")
    mp.mp.dps = 50
    random.seed(7)
    ok = True
    for p in (5, 6, 7, 8):
        full = 2 * p - 4
        rq = lambda: mp.mpf(random.randint(1, 9)) / 7
        res = {}
        # generic
        res['generic'] = jac_rank(roots_of(coeffs_F(p, rq(), rq(), rq(), rq())), p) == full
        # one double root at xi: choose b1,b2 and solve F(xi)=F'(xi)=0 for b3,b4 (linear)
        def solve_lin(conds_rows, rhs):
            A = mp.matrix(conds_rows); bvec = mp.matrix(rhs)
            return mp.lu_solve(A, bvec)
        xi = mp.mpf(3) / 5
        B1, B2 = rq(), rq()
        # F = xi^{2p} + B1 xi^{p+1} + B2 xi^p + b3 xi^{p-1} + b4 ;  F' = 2p xi^{2p-1} + (p+1)B1 xi^p + p B2 xi^{p-1} + (p-1) b3 xi^{p-2}
        sol = solve_lin([[xi**(p - 1), 1], [(p - 1) * xi**(p - 2), 0]],
                        [-(xi**(2 * p) + B1 * xi**(p + 1) + B2 * xi**p), -(2 * p * xi**(2 * p - 1) + (p + 1) * B1 * xi**p + p * B2 * xi**(p - 1))])
        y = roots_of(coeffs_F(p, B1, B2, sol[0], sol[1]))
        res['double root (delta=1)'] = jac_rank(y, p) == full
        # triple root at xi: unknowns b2,b3,b4 given b1
        rows, rhs = [], []
        for d in range(3):
            def dd(e, c):   # d-th derivative of c*z^e at xi
                return c * (mp.factorial(e) / mp.factorial(e - d) if e >= d else 0) * (xi**(e - d) if e >= d else 0)
            rows.append([dd(p, 1), dd(p - 1, 1), dd(0, 1)])
            rhs.append(-(dd(2 * p, 1) + dd(p + 1, B1)))
        s3 = solve_lin(rows, rhs)
        y = roots_of(coeffs_F(p, B1, s3[0], s3[1], s3[2]))
        res['triple root (delta=2)'] = jac_rank(y, p) == full
        # two double roots xi, eta: unknowns b1..b4
        eta = mp.mpf(-4) / 3
        rows, rhs = [], []
        for w in (xi, eta):
            rows.append([w**(p + 1), w**p, w**(p - 1), 1]); rhs.append(-w**(2 * p))
            rows.append([(p + 1) * w**p, p * w**(p - 1), (p - 1) * w**(p - 2), 0]); rhs.append(-2 * p * w**(2 * p - 1))
        s4 = solve_lin(rows, rhs)
        y = roots_of(coeffs_F(p, s4[0], s4[1], s4[2], s4[3]))
        res['two double roots (delta=2)'] = jac_rank(y, p) == full
        # Sigma_0 general: b4 = 0
        y = [mp.mpc(0)] * (p - 1) + roots_of([1] + [0] * (p - 2) + [rq(), rq(), rq()])
        res['Sigma_0 general: singular'] = jac_rank(y, p) < full
        # Sigma_00 general: b3 = b4 = 0
        y = [mp.mpc(0)] * p + roots_of([1] + [0] * (p - 2) + [rq(), rq()])
        res['Sigma_00: singular'] = jac_rank(y, p) < full
        # P_*: F = z^{p+1}(z^{p-1}+b1)
        y = [mp.mpc(0)] * (p + 1) + roots_of([1] + [0] * (p - 2) + [rq()])
        res['P_*: singular'] = jac_rank(y, p) < full
        # mu_p point
        lam = mp.mpf(2)
        y = 2 * [lam**(mp.mpf(1) / p) * mp.exp(2j * mp.pi * k / p) for k in range(p)]
        res['mu_p point: singular'] = jac_rank(y, p) < full
        print(f"  p={p}:", res)
        ok &= all(res.values())
    return ok


def d4points(p):
    F = z**(2 * p) + b1 * z**(p + 1) + b2 * z**p + b3 * z**(p - 1) + 1
    dF = sp.diff(F, z)
    q = (p - 1) * b1 * z**2 + p * b2 * z + (p + 1) * b3
    r = (p + 1) * b1 * z**2 + p * b2 * z + (p - 1) * b3
    R = sp.Poly(sp.expand(r * q - 4 * p**2 * z**2), z)
    conds = []
    for P in (F, dF):
        rem = sp.prem(sp.Poly(P, z), R)
        conds += [sp.expand(c) for c in rem.all_coeffs() if c != 0]
    G = sp.groebner(conds + [u * b1 - 1], u, b1, b2, b3, order='grevlex', domain='QQ')
    G = sp.groebner(G.exprs, u, b1, b2, b3, order='lex', domain='QQ')
    E = [g for g in G.exprs if g.free_symbols <= {b3}][0]
    Gs = [g for g in G.exprs if not g.has(u)]
    P2 = [g for g in Gs if not g.has(b1) and g.has(b2)]
    P1 = [g for g in Gs if g.has(b1)]
    sols = []
    tol = lambda q_: 1e-30 * max(1, max(abs(x) for x in q_.all_coeffs()))
    for rt in sp.Poly(E, b3).nroots(n=60, maxsteps=500):
        polys2 = [sp.Poly(sp.N(g.subs(b3, rt), 60), b2) for g in P2]
        polys2 = sorted([q_ for q_ in polys2 if q_.degree() > 0 and max(abs(c) for c in q_.all_coeffs()) > 1e-40], key=lambda q_: q_.degree())
        for B2 in polys2[0].nroots(n=60, maxsteps=500):
            if not all(abs(q_.eval(B2)) < tol(q_) for q_ in polys2):
                continue
            polys1 = [sp.Poly(sp.N(g.subs({b3: rt, b2: B2}), 60), b1) for g in P1]
            polys1 = sorted([q_ for q_ in polys1 if q_.degree() > 0 and max(abs(c) for c in q_.all_coeffs()) > 1e-40], key=lambda q_: q_.degree())
            for B1 in polys1[0].nroots(n=60, maxsteps=500):
                if all(abs(q_.eval(B1)) < tol(q_) for q_ in polys1):
                    sols.append(tuple(mp.mpc(str(sp.re(v)), str(sp.im(v))) for v in (B1, B2, rt)))
    return sp.degree(E, b3), sols


def part4():
    print("Part 4: deficiency-4 points off Sigma_0 and mu_p; Prop. O  [exact eliminant, numerical roots]")
    mp.mp.dps = 60
    ok = True
    for p in (4, 5, 6):
        deg, sols = d4points(p)
        pats = {}
        for (B1, B2, B3) in sols:
            rts = roots_of(coeffs_F(p, B1, B2, B3, mp.mpc(1)))
            cl = []
            for x in rts:
                for c in cl:
                    if abs(c[0] - x) < mp.mpf(10)**-6:
                        c.append(x); break
                else:
                    cl.append([x])
            mult = tuple(sorted([len(c) for c in cl if len(c) > 1], reverse=True))
            xis = [sum(c) / len(c) for c in cl if len(c) > 1]
            qv = lambda x: (p - 1) * B1 * x**2 + p * B2 * x + (p + 1) * B3
            ident = max(abs(qv(x) * x**(p - 1) + 2 * p) for x in xis)        # b4 = 1
            # residue relation: functional G -> sum_xi Res_xi(G q / g) must vanish on <1, z^{p-1}, z^p, z^{p+1}>
            def res_q(e):
                tot = mp.mpc(0)
                for c in cl:
                    if len(c) < 2:
                        continue
                    xi = sum(c) / len(c); m = len(c)
                    others = [x for cc in cl if cc is not c for x in ([sum(cc) / len(cc)] * (len(cc) - 1) if len(cc) > 1 else [])]
                    f = lambda w: w**e * qv(w) / mp.fprod([(w - o) for o in others]) if others else w**e * qv(w)
                    tot += mp.diff(f, xi, m - 2) / mp.factorial(m - 2)
                return tot
            relq = max(abs(res_q(e)) for e in (0, p - 1, p, p + 1))
            key = mult
            pats.setdefault(key, [0, 0.0, 0.0])
            pats[key][0] += 1
            pats[key][1] = max(pats[key][1], float(ident))
            pats[key][2] = max(pats[key][2], float(relq))
            ok &= sum(m - 1 for m in mult) == 4 and ident < 1e-20 and relq < 1e-15
        print(f"  p={p}: eliminant degree {deg}, {len(sols)} points with b4=1 (orbits of mu_2p);")
        for k, v in pats.items():
            print(f"     multiplicities {k}: {v[0]} points, max|q(xi)xi^(p-1)+2p b4| = {v[1]:.1e}, max|q-residue on W4| = {v[2]:.1e}")
    return ok


def part5():
    print("Part 5: Theorem K_S section budget  [exact]")
    ok = True
    rows = []
    for p in range(4, 31):
        K = 2 * p * p - 6 * p
        req_S0 = (p - 2) * (p - 3) // 2          # conductor along Sigma_0, b4 has order p-1
        req_E00 = p * (p - 3) // 2               # E_00, b4 has order p   (p(p-3) is even)
        req_Es = (p - 3) * (p + 2) // 2          # E_*, b4 has order p+1  ((p-3)(p+2) is even)
        k = max(-(-req_S0 // (p - 1)), -(-req_E00 // p), -(-req_Es // (p + 1)))
        j = max(0, -(-(p - 5) // 2))             # mu_p point: ord >= p-5, b1 has order 2
        qp = K - 2 * p * k - (p - 1) * j
        closed = (p - 5) * (p + 1) // 2 if p % 2 else (p - 4) * (p + 1) // 2
        ok &= (qp == closed) or p == 4
        rows.append((p, 2 * p, K, k, j, qp, qp + 2, qp + 2 > 2 * p))
    print("   p  n=2p  K-degree  k_p  j_p  q_p  cov.gon>=  >n?")
    for r in rows:
        print("  %2d  %4d  %8d  %3d  %3d  %4d  %8d  %s" % r)
    first = min(r[0] for r in rows if all(rr[7] for rr in rows if rr[0] >= r[0]))
    print("  closed forms (p-5)(p+1)/2 (odd), (p-4)(p+1)/2 (even) hold:", ok, "; bound exceeds n=2p for all p >=", first)
    return ok and first == 8


if __name__ == '__main__':
    results = [part1(), part2(), part3(), part4(), part5()]
    print("ALL CHECKS PASS:", all(results))
