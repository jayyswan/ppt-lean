"""Calibration of the expected-count model (Wall-Count-Before-Searching.md §5).

Rule 2(a) heuristic test.  For totally real S_n fields K and the fixed helper
g = prod_{j=0}^{m-1}(x-j) (m = n-1, J = Q), enumerate integral a in K with small
coordinates in an integral basis, a not rational, and count those with
(g(a)) a square ideal outside R = primes <= m-1 (equivalently each (a-j) square
outside R, since the factors are coprime outside R).  Compare with the model
E = sum_a prod_j p(N'_j), p(1)=1, p(N)=N^{-1/2}/2, N'_j = R-free part of |N(a-j)|.
Usage: python3 COUNT_calibration.py n C nfields seed
"""
import sys, itertools, random, math
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)

n, C, nf_count, seed = (int(s) for s in sys.argv[1:5])
m = n - 1
R = [p for p in range(2, m) if all(p % q for q in range(2, p))]
if 2 not in R: R = [2] + R
random.seed(seed)

def find_fields(k):
    out, seen = [], set()
    tries = 0
    while len(out) < k and tries < 200000:
        tries += 1
        # perturb the Chebyshev-type polynomial 2T_n(x/2) (roots in (-2,2)),
        # scaled by s, so the fields have small generators and small discriminants
        s = 1
        pert = [random.randint(-s, s) for _ in range(n)]
        f = pari('round(%d^%d*2*polchebyshev(%d,1,x/(2*%d)))' % (s, n, n, s)) + pari('Pol(%s)' % pert)
        if not pari.polisirreducible(f) or pari.polsturm(f) != n: continue
        if int(pari.polgalois(f)[0]) != math.factorial(n): continue
        g = pari.polredabs(f)
        d = int(pari.nfdisc(g))
        if d in seen: continue
        seen.add(d); out.append((d, g))
    out.sort(key=lambda t: t[0])
    return out

def rfree(N):
    N = abs(N)
    for p in R:
        while N % p == 0: N //= p
    return N

def issq(N):
    r = math.isqrt(N); return r * r == N

fields = [t for t in find_fields(40) if t[0] < 10**11]
# spread: take nf_count fields evenly over the discriminant range
idx = sorted(set(round(i * (len(fields) - 1) / max(1, nf_count - 1)) for i in range(nf_count)))
for i in idx:
    d, f = fields[i]
    nf = pari.nfinit(f)
    zk = nf[6]  # integral basis as polynomials
    pred = 0.0; hits = []; total = 0; sqnorm = 0
    rng = range(-C, C + 1)
    for c in itertools.product(rng, repeat=n):
        if all(ci == 0 for ci in c[1:]): continue  # rational (zk[0] = 1)
        total += 1
        apol = sum(ci * zk[k] for k, ci in enumerate(c) if ci)
        P = pari.charpoly(pari.Mod(apol, f))
        Ns = [int(pari.subst(P, 'x', j)) for j in range(m)]
        if any(N == 0 for N in Ns): continue
        Np = [rfree(N) for N in Ns]
        pr = 1.0
        for N in Np:
            pr *= 1.0 if N == 1 else 0.5 / math.sqrt(N)
        pred += pr
        if all(issq(N) for N in Np):
            sqnorm += 1
            ok = True
            for j in range(m):
                fa = pari.idealfactor(nf, apol - j)
                for r in range(int(pari.matsize(fa)[0])):
                    p = int(fa[0][r][0]); e = int(fa[1][r])
                    if p not in R and e % 2: ok = False; break
                if not ok: break
            if ok: hits.append(c)
    print(f"n={n} m={m} R={R} D={d} f={f} box={C} elements={total} "
          f"predicted={pred:.3f} square-norms={sqnorm} hits={len(hits)} {hits[:5]}", flush=True)
