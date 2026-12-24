#!/usr/bin/env python3
"""Step checks for notes/algebraic/Wall-Infinite-Bases.md (SymPy + cypari2, under a minute).

Gamma_T : s^2 + t_j z^2 = w_j^2 (j = 1..m) in P^{m+1}, V = (Z/2)^m flipping the w_j (Lemma F of
Wall-Odd-Towers-General.md).  Sigma_T = (Gamma_T x Gamma_T)/V (diagonal action).

[1] Character decomposition: g_m = sum_k C(m,k)(k-1) = 1 + 2^(m-1)(m-2); the trivial character has
    no 1-forms (Gamma_T/V = P^1), so V-invariant 1-forms vanish (q = 0 for Gamma_T^n / V).
[2] Fixed points: among the 2^m - 1 nontrivial elements sigma_S of V, only single flips (|S| = 1)
    have fixed points on Gamma_T, exactly 2^m each (checked for two sample T, m = 3 and m = 4).
[3] Chern numbers of the minimal resolution of Sigma_T from [2]:
    c1^2 = 2^(m+1)(m-2)^2, c2 = 2^m((m-2)^2 + 3m); c1^2 > c2 iff m >= 7 (Bogomolov range).
[4] Degree-one relations: a Moebius map mu with [mu(u)^2 + t_j] = [u^2 + t_j] in C(u)^x/squares for
    two distinct positive t_j is mu = +-u.
[5] Twist-prime lemma, key step, on examples: if p is unramified in K, prime to the shifts and to the
    index of Z[s], then the valuations v_P(s^2 + t), P | p, are not all odd.
"""
import itertools
import sympy as sp


def check_characters():
    for m in range(1, 13):
        g = 1 + 2 ** (m - 1) * (m - 2)
        dec = sum(sp.binomial(m, k) * (k - 1) for k in range(1, m + 1))
        assert dec == g, (m, dec, g)
    print("[1] g_m = sum_k C(m,k)(k-1) = 1 + 2^(m-1)(m-2) for m = 1..12; "
          "trivial character contributes g(P^1) = 0, so H^0(Omega^1)^V = 0: ok")


def fixed_points(T):
    m = len(T)
    s = sp.Symbol('s')
    w = sp.symbols(f'w1:{m+1}')
    counts = {}
    for k in range(1, m + 1):
        for S in itertools.combinations(range(m), k):
            # lambda = +1, chart z = 1 (z = 0 forces s = 0 and then all w = 0)
            eqs = [s ** 2 + T[j] - w[j] ** 2 for j in range(m)] + [w[j] for j in S]
            sols = sp.solve(eqs, [s, *w], dict=True)
            counts[S] = len(sols)
            # lambda = -1 forces s = z = 0, w_l = 0 (l not in S); then w_j^2 = 0 for all j: no point
    return counts


def check_fixed_points():
    for T in ([1, 2, 3], [1, 2, 3, 5]):
        m = len(T)
        counts = fixed_points(T)
        for S, c in counts.items():
            if len(S) == 1:
                assert c == 2 ** m, (T, S, c)
            else:
                assert c == 0, (T, S, c)
        print(f"[2] T = {T}: single flips have {2**m} fixed points each, "
              f"all {sum(1 for S in counts if len(S) > 1)} multi-flips none: ok")


def check_chern():
    rows = []
    for m in range(2, 13):
        g = 1 + 2 ** (m - 1) * (m - 2)
        V = 2 ** m
        K2 = sp.Rational(2 * (2 * g - 2) ** 2, V)
        e_prod = (2 * g - 2) ** 2
        fix_per_flip = 2 ** m
        pre = m * fix_per_flip ** 2            # points of Gamma x Gamma with stabiliser Z/2
        sing = sp.Rational(pre, V // 2)        # A1 points of Sigma_T
        e_sigma = sp.Rational(e_prod - pre, V) + sing
        e_res = e_sigma + sing                 # each A1 point replaced by a (-2)-curve
        c1sq, c2 = K2, e_res
        assert c1sq == 2 ** (m + 1) * (m - 2) ** 2 and c2 == 2 ** m * ((m - 2) ** 2 + 3 * m)
        chi = (c1sq + c2) / 12
        assert chi.is_integer
        rows.append((m, int(c1sq), int(c2), int(c1sq - c2)))
        if m <= 6:
            assert c1sq <= c2
        else:
            assert c1sq > c2
    print("[3] (m, c1^2, c2, c1^2 - c2) for the resolved Sigma_T:")
    for r in rows:
        print("     ", r)
    print("    closed forms match, chi(O) integral, c1^2 > c2 exactly for m >= 7: ok")


def check_moebius():
    al, be, ga, de, u = sp.symbols('alpha beta gamma delta u')
    for (t1, t2) in [(1, 2), (2, 7), (3, 5), (sp.Rational(1, 2), 5)]:
        eqs = []
        for t in (t1, t2):
            N = sp.expand((al * u + be) ** 2 + t * (ga * u + de) ** 2)
            # N must be kappa (u^2 + t): u-coefficient 0 and constant = t * (u^2-coefficient)
            eqs.append(N.coeff(u, 1))
            eqs.append(N.coeff(u, 0) - t * N.coeff(u, 2))
        sols = sp.solve(eqs, [be, ga, de], dict=True)
        ok = []
        for sol in sols:
            mu = sp.simplify(((al * u + be) / (ga * u + de)).subs(sol))
            if mu.has(sp.nan) or mu == 0 or sp.simplify(sp.diff(mu, u)) == 0:
                continue   # degenerate (not invertible)
            ok.append(sp.simplify(mu))
        assert set(ok) <= {u, -u} and ok, (t1, t2, sols)
    print("[4] degree-one Moebius maps preserving both classes [u^2 + t_j]: only mu = +-u "
          "(4 sample pairs of shifts): ok")


def check_twist_primes():
    import cypari2
    pari = cypari2.Pari()
    f = pari('x^5 - 5*x^3 + 4*x - 1')        # S_5, totally real (repo example)
    nf = pari.nfinit(f)
    dK = pari.nfdisc(f)
    shifts = [1, 2, 3]
    tested = 0
    allodd_at_index = 0
    import random
    random.seed(1)
    for _ in range(40):
        b = [random.randint(-3, 3) for _ in range(5)]
        sx = pari(f'Mod({b[0]} + {b[1]}*x + {b[2]}*x^2 + {b[3]}*x^3 + {b[4]}*x^4, x^5 - 5*x^3 + 4*x - 1)')
        g = pari.charpoly(sx)
        if pari.poldegree(g) != 5 or not pari.polisirreducible(g):
            continue
        ind2 = pari.poldisc(g) / dK
        ind = pari.sqrtint(pari.abs(ind2))
        assert ind ** 2 == pari.abs(ind2)
        for t in shifts:
            x = pari.lift(sx ** 2 + t)
            for p in pari.primes(40):
                p = int(p)
                if p == 2 or dK % p == 0 or int(ind) % p == 0 or t % p == 0:
                    continue
                vals = [int(pari.nfeltval(nf, x, P)) for P in pari.idealprimedec(nf, p)]
                assert not all(v % 2 == 1 for v in vals), (b, t, p, vals)
                tested += 1
            for p in pari.primes(40):
                p = int(p)
                if p == 2 or dK % p == 0 or int(ind) % p != 0 or t % p == 0:
                    continue
                vals = [int(pari.nfeltval(nf, x, P)) for P in pari.idealprimedec(nf, p)]
                if all(v % 2 == 1 for v in vals):
                    allodd_at_index += 1
    print(f"[5] {tested} (s, t, p) triples with p prime to 2 disc(K) t index(s): never all valuations odd: ok"
          f" (all-odd occurrences at primes dividing the index: {allodd_at_index}, allowed by the lemma)")


if __name__ == '__main__':
    check_characters()
    check_fixed_points()
    check_chern()
    check_moebius()
    check_twist_primes()
