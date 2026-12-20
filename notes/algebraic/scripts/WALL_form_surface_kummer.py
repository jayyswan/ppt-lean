"""Exact checks for Wall-Offset-Kummer.md (form surface S_f = Sym^2(C_f)/V).

S_f = {[w] in P(A): w^2 in <1,X,X^2>}, A = k[X]/f, deg f = D.  V = F_2^D/<1> acts by signs.
Lines: eps*l0 (eps in V), l0 = P<1,X>.  l0.eps l0 = 4-D (eps=0), 1 (|eps|=1), 0 otherwise.

Checks (all exact integer/rational arithmetic unless stated):
 1. Euler number c2(S_f) (complete intersection of D-3 quadrics in P^{D-1}) equals
    2 + b2 with b2 = 1 + sum_{|I| even >= 4} binom(2 g_I, 2), g_I = |I|/2 - 1
    (Kummer decomposition H^2 = Q + sum_I Lambda^2 H^1(H_I)).
 2. p_g = h^0(O_S(D-6)) (Koszul) equals sum_I binom(g_I, 2).
 3. Line Gram matrix: chi_I is an eigenvector with eigenvalue 4-2|I| (exact), so the rank is
    2^{D-1} - binom(D,2).  Also a numerical rank cross-check with numpy for D <= 10.
 4. D = 5: identification of the 16 lines of a quartic del Pezzo (blow-up of P^2 in 5 points)
    with V; Gram matrices agree, and sum_eps chi_{ij}(eps) eps*l0 = 0 in Pic for every pair.
 5. Orbit sums: sum_{|W| = w} chi_I(W) = N_w K_k(w) / binom(D,k)  (brute force, D <= 10).
 6. Weight relation: minimal 4d over A_D-stable profiles m_w >= 0 with sum c_w m_w = 0.
 7. With Zarhin (rho minimal): exact Gamma^2, p_a, Gamma.eps(Gamma) for small profiles, D = 9..12.
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, gcd
import heapq

import numpy as np

OUT = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    OUT.append(s)


def kraw(k, w, D):
    """Krawtchouk K_k(w) = sum_{|I|=k} (-1)^{|I cap W|}, |W| = w."""
    return sum((-1) ** j * comb(w, j) * comb(D - w, k - j) for j in range(0, k + 1))


# ---------------------------------------------------------------- 1, 2 topology
say("== 1-2. Euler number and p_g of S_f vs the Kummer decomposition ==")
for D in range(5, 21):
    H2 = 2 ** (D - 3)
    c2 = Fr(D * D - 9 * D + 24, 2) * H2
    b2 = 1 + sum(comb(D, k) * comb(2 * (k // 2 - 1), 2) for k in range(4, D + 1, 2))
    m = D - 6
    if m >= 0:
        hK = sum((-1) ** j * comb(D - 3, j) * comb(m - 2 * j + D - 1, D - 1)
                 for j in range(0, D - 2) if m - 2 * j >= 0)
    else:
        hK = 0
    pg = sum(comb(D, k) * comb(k // 2 - 1, 2) for k in range(4, D + 1, 2))
    ok = (c2 == 2 + b2) and (hK == pg)
    say(f"D={D:2d}: c2={c2}, 2+b2={2 + b2}, h0(K)={hK}, sum binom(g_I,2)={pg}  {'OK' if ok else 'FAIL'}")
    assert ok

# ---------------------------------------------------------------- 3 line Gram matrix
say("\n== 3. Gram matrix of the 2^{D-1} lines ==")


def vreps(D):
    # representatives of V = F_2^D/<1>: bitmasks with top bit 0
    return list(range(2 ** (D - 1)))


def popc(x):
    return bin(x).count("1")


def wt(eps, D):
    p = popc(eps)
    return min(p, D - p)


for D in range(5, 12):
    reps = vreps(D)
    full = (1 << D) - 1

    def gram(a, b):
        e = a ^ b
        w = wt(e, D)
        return 4 - D if w == 0 else (1 if w == 1 else 0)

    # exact eigenvector check for every even I
    bad = 0
    for I in range(1 << D):
        if popc(I) % 2:
            continue
        chi = [(-1) ** popc(I & r) for r in reps]
        lam = 4 - 2 * popc(I)
        # (G chi)(a) = (4-D) chi(a) + sum_j chi(a ^ e_j)   (a ^ e_j reduced mod <1>)
        for ai, a in enumerate(reps[:64]):
            s = (4 - D) * chi[ai]
            for j in range(D):
                b = a ^ (1 << j)
                if b >> (D - 1):
                    b ^= full
                s += chi[b]
            if s != lam * chi[ai]:
                bad += 1
    rank_formula = 2 ** (D - 1) - comb(D, 2)
    line = f"D={D:2d}: eigenvector check {'OK' if bad == 0 else 'FAIL'}; rank = 2^(D-1)-C(D,2) = {rank_formula}"
    if D <= 10:
        G = np.array([[gram(a, b) for b in reps] for a in reps], dtype=float)
        r = np.linalg.matrix_rank(G)
        line += f"; numpy rank {r}"
        assert r == rank_formula
    say(line)
    assert bad == 0

# ---------------------------------------------------------------- 4 dP4
say("\n== 4. D=5: the 16 lines of a quartic del Pezzo ==")
# Pic = Z h + Z e1..e5, h^2=1, e_i^2=-1.  Vectors (a; b1..b5) meaning a h - sum b_i e_i.


def ip(x, y):
    return x[0] * y[0] - sum(x[i] * y[i] for i in range(1, 6))


def cls(a, bs):
    return (a,) + tuple(bs)


L0 = cls(2, [1, 1, 1, 1, 1])
lines = {}
for r in range(16):
    # representative subset W of {0..4} of size <= 2 (V = F_2^5/<1>)
    W = [j for j in range(5) if r >> j & 1]
    if len(W) > 2:
        W = [j for j in range(5) if j not in W]
    if len(W) == 0:
        c = L0
    elif len(W) == 1:
        b = [0] * 5
        b[W[0]] = -1  # class e_j  (written a h - sum b e with b_j = -1)
        c = cls(0, b)
    else:
        b = [0] * 5
        b[W[0]] = 1
        b[W[1]] = 1
        c = cls(1, b)  # h - e_i - e_j
    lines[frozenset(W)] = c
keys = list(lines)


def vkey(W):
    W = set(W)
    if len(W) > 2:
        W = set(range(5)) - W
    return frozenset(W)


okg = True
for A in keys:
    for B in keys:
        e = vkey(set(A) ^ set(B))
        expect = -1 if len(e) == 0 else (1 if len(e) == 1 else 0)
        if ip(lines[A], lines[B]) != expect:
            okg = False
say("Gram matrix of dP4 lines = (4-D)I + Cayley(V,{e_j}) (Clebsch graph):", "OK" if okg else "FAIL")
assert okg
okr = True
for i, j in combinations(range(5), 2):
    tot = [0] * 6
    for W, c in lines.items():
        sgn = (-1) ** len(set(W) & {i, j})
        for t in range(6):
            tot[t] += sgn * c[t]
    if any(tot):
        okr = False
say("sum_eps chi_ij(eps) eps*l0 = 0 in Pic(dP4) for all 10 pairs:", "OK" if okr else "FAIL")
assert okr

# ---------------------------------------------------------------- 5 orbit sums
say("\n== 5. Orbit sums of characters ==")
for D in range(5, 11):
    ok = True
    for k in range(0, D + 1, 2):
        I = (1 << k) - 1
        for w in range(0, D // 2 + 1):
            if 2 * w == D:
                orbit = [sum(1 << j for j in W) for W in combinations(range(D), w) if 0 in W]
                Nw = comb(D, w) // 2
            else:
                orbit = [sum(1 << j for j in W) for W in combinations(range(D), w)]
                Nw = comb(D, w)
            s = sum((-1) ** popc(I & x) for x in orbit)
            if Fr(s) != Fr(Nw * kraw(k, w, D), comb(D, k)):
                ok = False
    say(f"D={D}: sum over weight-w orbit of chi_I = N_w K_k(w)/C(D,k):", "OK" if ok else "FAIL")
    assert ok


# ---------------------------------------------------------------- 6 weight relation
def orbit_data(D):
    ws = list(range(0, D // 2 + 1))
    N = [comb(D, w) // (2 if 2 * w == D else 1) for w in ws]
    c = [N[w] * ((D - 2 * w) ** 2 - D) for w in ws]
    return ws, N, c


def min_profile(D, cap):
    """Dijkstra on (constraint value, total mod 4): minimal total sum N_w m_w > 0 with
    sum c_w m_w = 0 and total = 0 mod 4.  Returns (total, m) or None if > cap."""
    ws, N, c = orbit_data(D)
    g = 0
    for x in c:
        g = gcd(g, abs(x))
    cc = [x // g for x in c]
    # Do not seed the empty profile: (0, 0) must be reached with positive total.
    best = {}
    pq = []
    for w in ws:
        st = (cc[w], N[w] % 4)
        tot = N[w]
        if tot <= cap and (st not in best or best[st][0] > tot):
            best[st] = (tot, (w,))
            heapq.heappush(pq, (tot, st, (w,)))
    bound = max(abs(x) for x in cc) * 4
    while pq:
        tot, st, path = heapq.heappop(pq)
        if best.get(st, (None,))[0] != tot:
            continue
        if st == (0, 0):
            m = [0] * len(ws)
            for w in path:
                m[w] += 1
            return tot, m
        for w in ws:
            v = st[0] + cc[w]
            if abs(v) > bound:
                continue
            t2 = tot + N[w]
            if t2 > cap:
                continue
            s2 = (v, (st[1] + N[w]) % 4)
            if s2 not in best or best[s2][0] > t2:
                best[s2] = (t2, path + (w,))
                heapq.heappush(pq, (t2, s2, path + (w,)))
    return None


say("\n== 6. Weight relation: minimal degree of an A_D-stable curve other than a line ==")
say("   N_w = orbit size, c_w = N_w((D-2w)^2-D); need sum c_w m_w = 0, 4d = sum N_w m_w.")
for D in range(5, 41):
    ws, N, c = orbit_data(D)
    neg = [w for w in ws if c[w] <= 0]
    lb = -(-min(N[w] for w in neg) // 4)
    cap = 2 ** (D - 1)
    res = min_profile(D, cap) if D <= 15 else None
    if res:
        tot, m = res
        prof = {w: m[w] for w in ws if m[w]}
        say(f"D={D:2d}: lower bound ceil(min_(c_w<=0) N_w /4) = {lb}; exact min d = {tot // 4} "
            f"(profile {prof}); hyperplane d = 2^(D-3) = {2 ** (D - 3)}; old Thm L bound: D")
    else:
        say(f"D={D:2d}: lower bound ceil(min_(c_w<=0) N_w /4) = {lb}; hyperplane d = {2 ** (D - 3)}")


# ---------------------------------------------------------------- 7 exact Gamma^2 under Zarhin
def gamma_data(D, m):
    """m: dict weight -> m_w (A_D-stable profile).  Returns d, Gamma^2, p_a, [Gamma.epsGamma by w]."""
    ws, N, c = orbit_data(D)
    d4 = sum(N[w] * m.get(w, 0) for w in ws)
    d = Fr(d4, 4)
    g = {}
    for k in range(0, D + 1, 2):
        if k == 2:
            g[k] = Fr(0)
            continue
        mh = sum(m.get(w, 0) * Fr(N[w] * kraw(k, w, D), comb(D, k)) for w in ws)
        g[k] = mh * mh / (2 ** (D - 1) * (4 - 2 * k))  # Gamma_I^2 for |I| = k
    G2 = sum(comb(D, k) * g[k] for k in g)
    pa = 1 + (G2 + (D - 6) * d) / 2
    cross = [sum(g[k] * kraw(k, w, D) for k in g) for w in ws]
    return d, G2, pa, cross


say("\n== 7. Exact Gamma^2 (Zarhin: NS spanned by lines) — sanity and small profiles ==")
for D in (7, 9, 10, 11):
    ws, N, c = orbit_data(D)
    d, G2, pa, cr = gamma_data(D, {w: 1 for w in ws})
    say(f"D={D}: hyperplane profile m=1: d={d}, Gamma^2={G2} (expect {2 ** (D - 3)}), p_a={pa}")
    assert G2 == 2 ** (D - 3)
    # l0 itself: m_0 = 4-D, m_1 = 1 (self-intersection profile), should give Gamma^2 = 4-D
    d, G2, pa, cr = gamma_data(D, {0: 4 - D, 1: 1})
    say(f"D={D}: line profile (m_0=4-D, m_1=1): d={d}, Gamma^2={G2} (expect {4 - D}), p_a={pa}")
    assert G2 == 4 - D and d == 1

# enumerate small A_D-stable profiles for D = 9, 10, 11 and test the sign-free constraints
say("\n   Small A_D-stable profiles satisfying: weight relation, Gamma^2 in Z, Gamma^2 = (D-6)d mod 2,")
say("   Gamma.eps(Gamma) in Z_{>=0} for eps != 0 (sign-free), p_a >= 1 + d(D-8)/4 (G0).")
for D, cap4 in ((9, 4 * 2 ** 6), (10, 4 * 2 ** 7), (11, 4 * 160)):
    ws, N, c = orbit_data(D)
    found = []

    def rec(i, m, tot, cs):
        if i == len(ws):
            if tot == 0 or cs != 0 or tot % 4:
                return
            mm = {w: m[w] for w in ws if m[w]}
            d, G2, pa, cr = gamma_data(D, mm)
            if G2.denominator != 1 or (G2 - (D - 6) * d) % 2:
                return
            if any(x < 0 or x.denominator != 1 for x in cr[1:]):
                return
            if pa < 1 + d * (D - 8) / 4:
                return
            found.append((d, G2, pa, mm))
            return
        w = ws[i]
        k = 0
        while tot + k * N[w] <= cap4:
            m[w] = k
            rec(i + 1, m, tot + k * N[w], cs + k * c[w])
            k += 1
        m[w] = 0

    rec(0, {w: 0 for w in ws}, 0, 0)
    found.sort(key=lambda t: t[0])
    say(f"D={D}: {len(found)} admissible profiles with d <= {cap4 // 4}; smallest:")
    for t in found[:6]:
        say(f"     d={t[0]}, Gamma^2={t[1]}, p_a={t[2]}, m={t[3]}")

with open(__file__.replace(".py", "_out.txt"), "w") as fh:
    fh.write("\n".join(OUT) + "\n")
say("\nAll checks passed.")
