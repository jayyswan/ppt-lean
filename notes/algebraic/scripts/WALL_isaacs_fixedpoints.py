#!/usr/bin/env python3
"""Exact group-theoretic checks for notes/algebraic/Wall-Isaacs.md (pure Python, no CAS).

Theorem I of Wall-Isaacs.md: a real tower of trinomial and solvable steps that reaches a real
target theta must contain an imprimitive ("decisive") trinomial step whenever every subgroup
K with c in K <= G* = G^inf<c>, K not containing G^inf, has >= 4 c-fixed cosets in G*/K.
Here c is complex conjugation in G = Gal(N/E).  The number of c-fixed cosets of K is
    fix(K) = |C_{G*}(c)| * |c^{G*} & K| / |K|.

Checks:
 (1) CRT_5 data: G* = (A5 x A5) x| <c>, c the swap.  Enumerate every subgroup K with c in K
     via Goursat (K = K0 u K0 c, K0 a c-stable subgroup of A5 x A5).  Report min fix(K) and
     min index over proper K.  Expected: min fix = 5, min index = 25 ((A4 x A4) x| <c>).
     Cross-check fix(K) by the direct coset count on a sample of K, acting on 10 points.
 (2) Brute force over all subgroups K of G* = A5<c> containing c, for c = (12)(34) and
     c = (12) (quintics with 1 and 3 real roots): min fix over K not containing A5.
     Expected <= 3 (not 4-real; consistent with these quintics lying in M).
 (3) The same in S6 for c = (12)(34)(56) (no real root: real-data CRT_6), c = (12) (4 real
     roots) and c = (12)(34) (2 real roots).  Expected <= 3 in all three cases.
 (4) c = 1 (totally real): fix(K) = index, min over K not containing A_n is n (n = 5, 6).
"""
from itertools import permutations
from fractions import Fraction


def mul(p, q):  # (p*q)(i) = p(q(i)): apply q first
    return tuple(p[i] for i in q)


def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, L = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            L += 1
        if L % 2 == 0:
            s = -s
    return s


def closure(gens, ident):
    elems = {ident}
    frontier = [ident]
    gens = list(gens)
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in elems:
                    elems.add(y)
                    new.append(y)
        frontier = new
    return frozenset(elems)


def subgroups_containing(G, c, ident):
    """All subgroups K with c in K <= G: upward search from <c>, adding one element at a time.
    Every such K is reached, since K = <c, g1, ..., gk> for some elements gi."""
    start = closure([c], ident)
    seen = {start}
    stack = [start]
    while stack:
        K = stack.pop()
        gens = _small_gens(K, ident)
        done = set(K)
        for g in G:
            if g in done:
                continue
            T = closure(list(gens) + [g], ident)
            # <K, kg> = <K, g> = <K, gk> for k in K: skip the rest of the double coset KgK
            done |= {mul(mul(k1, g), k2) for k1 in K for k2 in K}
            if T not in seen:
                seen.add(T)
                stack.append(T)
    return seen


_gen_cache = {}


def _small_gens(S, ident):
    if S in _gen_cache:
        return _gen_cache[S]
    gens, H = [], frozenset([ident])
    for x in sorted(S):
        if x not in H:
            gens.append(x)
            H = closure(gens, ident)
            if H == S:
                break
    _gen_cache[S] = gens
    return gens


def fix_count(Gstar, K, c):
    """number of c-fixed left cosets gK in Gstar/K = #{g: g^-1 c g in K}/|K|"""
    n = sum(1 for g in Gstar if mul(inv(g), mul(c, g)) in K)
    assert n % len(K) == 0
    return n // len(K)


def fix_formula(Gstar, K, c):
    C = [g for g in Gstar if mul(g, c) == mul(c, g)]
    cls = {mul(mul(g, c), inv(g)) for g in Gstar}
    return Fraction(len(C) * len(cls & K), len(K))


# ---------------------------------------------------------------- (1) CRT_5 via Goursat
def check_crt5():
    e5 = tuple(range(5))
    A5 = [p for p in permutations(range(5)) if sign(p) == 1]
    A5set = frozenset(A5)
    # subgroups of A5 (all 2-generated)
    subs = {frozenset([e5])}
    for a in A5:
        for b in A5:
            subs.add(closure([a, b], e5))
    subs = list(subs)
    assert len(subs) == 59, len(subs)

    def normal_in(N, H):
        return all(mul(mul(h, n), inv(h)) in N for h in H for n in N)

    records = []
    for H in subs:
        Hl = sorted(H)
        for N in subs:
            if not N <= H or not normal_in(N, H):
                continue
            # quotient Q = H/N
            cos = {}
            for h in Hl:
                cos[h] = frozenset(mul(h, n) for n in N)
            Q = sorted(set(cos.values()), key=lambda s: min(s))
            rep = {q: min(q) for q in Q}
            qmul = {(x, y): cos[mul(rep[x], rep[y])] for x in Q for y in Q}
            qid = cos[e5]
            # generators of Q
            gens, span = [], {qid}

            def qclose(gs):
                S, fr = {qid}, [qid]
                while fr:
                    nw = []
                    for x in fr:
                        for g in gs:
                            y = qmul[(x, g)]
                            if y not in S:
                                S.add(y)
                                nw.append(y)
                    fr = nw
                return S
            for q in Q:
                if q not in span:
                    gens.append(q)
                    span = qclose(gens)
            assert len(span) == len(Q)
            # enumerate automorphisms theta with theta^2 = 1, via images of gens
            from itertools import product
            auts = []
            for imgs in product(Q, repeat=len(gens)):
                # build hom by BFS on words
                th = {qid: qid}
                fr = [qid]
                ok = True
                while fr and ok:
                    nw = []
                    for x in fr:
                        for g, gi in zip(gens, imgs):
                            y = qmul[(x, g)]
                            ty = qmul[(th[x], gi)]
                            if y in th:
                                if th[y] != ty:
                                    ok = False
                                    break
                            else:
                                th[y] = ty
                                nw.append(y)
                        if not ok:
                            break
                    fr = nw
                if not ok or len(th) != len(Q):
                    continue
                # homomorphism check on all pairs
                if any(th[qmul[(x, y)]] != qmul[(th[x], th[y])] for x in Q for y in Q):
                    continue
                if len(set(th.values())) != len(Q):
                    continue
                if any(th[th[x]] != x for x in Q):
                    continue
                auts.append(th)
            for th in auts:
                K0 = [(x, y) for x in Hl for y in Hl if cos[y] == th[cos[x]]]
                K0set = set(K0)
                a = sum(1 for g in Hl if (g, inv(g)) in K0set)
                fix = Fraction(60 * a, len(K0))
                index = Fraction(7200, 2 * len(K0))
                records.append((H, N, th, len(K0), a, fix, index))
    proper = [r for r in records if r[3] != 3600]
    full = [r for r in records if r[3] == 3600]
    assert len(full) == 1
    print("(1) CRT_5: c-stable subgroups K0 of A5xA5 (Goursat):", len(records))
    mf = min(r[5] for r in proper)
    mi = min(r[6] for r in proper)
    print("    min fix(K) over proper K containing c:", mf)
    print("    min index [G*:K] over proper K containing c:", mi)
    small = sorted({(r[6], r[5]) for r in proper if r[5] <= 6 or r[6] <= 36})
    print("    (index, fix) pairs with fix<=6 or index<=36:", small)
    assert all(r[5] == int(r[5]) for r in records)
    assert mf == 5 and mi == 25
    # fixed-point / index relation along the Goursat formula fix = [A5:H] * b
    for (H, N, th, k0, a, fix, index) in proper:
        b = Fraction(a, len(N))
        assert fix == Fraction(60, len(H)) * b
    print("    formula fix = [A5:H]*b verified on all", len(proper), "proper K")

    # cross-check by direct coset count on 10 points for a sample
    def emb(x, y):  # (x,y) acting on {0..4} u {5..9}
        return tuple(list(x) + [5 + y[i] for i in range(5)])
    cperm = tuple(list(range(5, 10)) + list(range(5)))
    A5A5 = [emb(x, y) for x in A5 for y in A5]
    Gstar = A5A5 + [mul(g, cperm) for g in A5A5]
    import random
    random.seed(1)
    sample = random.sample(proper, 40) + [r for r in proper if r[5] == 5]
    for (H, N, th, k0, a, fix, index) in sample:
        Hl = sorted(H)
        cosf = {h: frozenset(mul(h, n) for n in N) for h in Hl}
        K0 = [emb(x, y) for x in Hl for y in Hl if cosf[y] == th[cosf[x]]]
        K = frozenset(K0 + [mul(g, cperm) for g in K0])
        assert cperm in K
        assert fix_count(Gstar, K, cperm) == fix, (fix_count(Gstar, K, cperm), fix)
    print("    direct coset count agrees on", len(sample), "sampled K")


# ------------------------------------------------------- (2),(3),(4) brute force in S5, S6
def orbits(K, n):
    seen, out = set(), []
    for i in range(n):
        if i in seen:
            continue
        o = {k[i] for k in K}
        seen |= o
        out.append(len(o))
    return out


def check_sym(n, cycles, label):
    e = tuple(range(n))
    Sn = list(permutations(range(n)))
    An = frozenset(p for p in Sn if sign(p) == 1)
    c = list(range(n))
    for (i, j) in cycles:
        c[i], c[j] = j, i
    c = tuple(c)
    Gstar = closure(list(An) + [c], e) if c != e else An
    subs = subgroups_containing(Gstar, c, e)
    best = None
    for K in subs:
        if c not in K or An <= K:
            continue
        f = fix_count(Gstar, K, c)
        idx = len(Gstar) // len(K)
        if best is None or (f, idx) < best[:2]:
            best = (f, idx, len(K), K)
    print(f"({label}) S{n}, c={cycles}: |G*|={len(Gstar)}, #subgroups of G* containing c = {len(subs)}; "
          f"min (fix, index) over K containing c, K not containing A{n}: {best[:2]}; "
          f"witness |K|={best[2]}, orbits on points {orbits(best[3], n)}")
    return best


if __name__ == "__main__":
    check_crt5()
    # not 4-real (min fix <= 3): a primitive trinomial step is not excluded by Theorem I
    assert check_sym(5, [(0, 1), (2, 3)], "2a")[0] <= 3   # quintic, 1 real root
    assert check_sym(5, [(0, 1)], "2b")[0] <= 3           # quintic, 3 real roots
    assert check_sym(6, [(0, 1), (2, 3), (4, 5)], "3a")[0] <= 3  # sextic, 0 real roots (CRT_6 real data)
    assert check_sym(6, [(0, 1)], "3b")[0] <= 3           # sextic, 4 real roots
    assert check_sym(6, [(0, 1), (2, 3)], "3c")[0] <= 3   # sextic, 2 real roots
    # totally real (c = 1): fix = index, min = n
    assert check_sym(5, [], "4a")[0] == 5
    assert check_sym(6, [], "4b")[0] == 6
    print("all checks passed")
