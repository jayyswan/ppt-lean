"""Session 81: for n <= NMAX, check (i) every r = n mod 2, 1 <= r <= n, is the number of simple real roots
of T_n(x) + a x + c for some real (a, c) [Sturm-free: numpy roots with separation checks, then mpmath
recount at 60 digits]; (ii) for a random a, x -> T_n(x) + a x has n-1 simple critical points with distinct
critical values (Morse), so the monodromy of T_n(x) + a x - t is S_n and M_{n,K} is geometrically integral."""
import sys, numpy as np, mpmath as mp
from numpy.polynomial import chebyshev as C
mp.mp.dps = 60
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
rng = np.random.default_rng(1)
def realcount_mp(n, a, c):
    # exact-ish count: T_n via mpmath chebyt coefficients
    coeffs = [mp.mpf(x) for x in C.cheb2poly([0]*n + [1])[::-1]]
    coeffs[-2] += mp.mpf(a); coeffs[-1] += mp.mpf(c)
    rts = mp.polyroots(coeffs, maxsteps=400, extraprec=400)
    re = [x for x in rts if abs(mp.im(x)) < mp.mpf(10)**-40]
    re = sorted(mp.re(x) for x in re)
    sep = min([re[i+1]-re[i] for i in range(len(re)-1)] or [1])
    return len(re), sep
bad = []
for n in range(3, NMAX + 1):
    need = set(range(n % 2 if n % 2 else 2, n + 1, 2)) if n % 2 else set(range(2, n + 1, 2)) | {0}
    need.discard(0)
    found = {}
    # a = 0, c in (-1,1): n roots; a = 0, c large: 0 or 1; intermediate counts from c near critical values with tilt a
    for trial in range(4000):
        if len(found) == len(need): break
        a = rng.normal() * rng.choice([0.01, 0.1, 1, 3, 10, n, n*n])
        c = rng.normal() * rng.choice([0.5, 1, 2, 5, 20])
        p = C.cheb2poly([0]*n + [1]).astype(float)
        p[1] += a; p[0] += c
        rt = np.roots(p[::-1])
        m = int(np.sum(np.abs(rt.imag) < 1e-9))
        if m in need and m not in found:
            k, sep = realcount_mp(n, a, c)
            if k == m and sep > 1e-12:
                found[m] = (a, c)
    miss = sorted(need - set(found))
    # Morse test
    a = 0.37 + 0.11 * rng.random()
    p = C.cheb2poly([0]*n + [1]).astype(float); p[1] += a
    dp = np.polyder(p[::-1])
    cp = np.roots(dp)
    cv = np.polyval(p[::-1], cp)
    dcp = np.abs(cp[:, None] - cp[None, :]) + np.eye(len(cp)) * 9
    dcv = np.abs(cv[:, None] - cv[None, :]) + np.eye(len(cv)) * 9
    print(f"n={n}: signatures missing {miss}; Morse a={a:.3f}: min crit-pt sep {dcp.min():.2e}, min crit-value sep {dcv.min():.2e}", flush=True)
    if miss or dcv.min() < 1e-8: bad.append(n)
print("problem n:", bad)
