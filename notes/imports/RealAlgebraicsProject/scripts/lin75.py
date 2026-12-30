import sys, random
import sympy as sp
exec(open('pair75.py').read().split("for seed in range")[0].replace("n = int(sys.argv[1]); seeds = int(sys.argv[2]); pos = len(sys.argv) > 3", "n = int(sys.argv[1]); pos = False"))
for seed in (1, 2, 4):
    rng = random.Random(100 + seed); sv = []
    while len(sv) < n:
        v = rng.randint(-12, 12)
        if v != 0 and v not in sv: sv.append(v)
    sj = [[(0, 0), (v, 0)] for v in sv]
    plus = [gadd(x, [(0, 1)]) for x in sj]; minus = [gadd(x, [(0, -1)]) for x in sj]
    a1 = [(0, 0)]; a2 = [(0, 0)]
    for j in range(n):
        a1 = gadd(a1, gmul(plus[j], gprod([minus[k] for k in range(n) if k != j])))
        a2 = gadd(a2, gmul(gpow(plus[j], 2), gprod([gpow(minus[k], 2) for k in range(n) if k != j])))
    Q12 = q_of(impart(gmul(gpow(gconj(a1), 2), a2)))
    lins = [f for f, m in sp.factor_list(Q12.as_expr())[1] if sp.Poly(f, mu).degree() == 1]
    roots = [sp.solve(f, mu)[0] for f in lins]
    prods = sorted(set(sp.Rational(1, abs(a * b)) for a in sv for b in sv if a < 0 < b or b < 0 < a))
    print('s* =', sv, ' rational roots mu =', roots, ' candidates 1/|s_j s_k| (opposite signs) contain them:', all(r in prods for r in roots))
