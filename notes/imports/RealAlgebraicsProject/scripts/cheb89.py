#!/usr/bin/env python3
"""Session 89: the two-parameter Chebyshev engine f = T_p(x) + a T_q(x) + c (fact 7, a != 0).

Modes (python3 cheb89.py <mode> ...):
  disc PMAX        For coprime 1 <= q < p <= PMAX: disc_x(f) in Q[a,c] -- factor degrees,
                   squarefree test, degree in c.  Squarefree + transitive  =>  generic group S_p.
  inf P Q          Numerical monodromy at infinity: loops c = R e^{it} (a fixed) and
                   a = R e^{it} (c fixed); prints cycle types (Newton-polygon prediction).
  crit PMAX        Critical values of T_p + a T_q at random rational a: distinct?  (multiple
                   double roots only at special a); also the a = 0 fibre T_p -/+ 1.
  lis P Q          Lissajous check: m random roots of one fibre are collinear on
                   gamma(t) = (T_q(t), T_p(t)); m random points of gamma are not.
Run times: disc 12 about 20 s; others seconds.
"""
import sys, math, cmath, random
import cypari
pari = cypari.pari
pari.allocatemem(2*10**9)

def cheb(n, v='x'):
    return pari(f'polchebyshev({n},1,{v})')

def mode_disc(pmax):
    for p in range(2, pmax+1):
        for q in range(1, p):
            if math.gcd(p, q) != 1:
                continue
            f = pari(f'polchebyshev({p},1,x) + a*polchebyshev({q},1,x) + c')
            D = pari.poldisc(f, 'x')
            fa = pari.factor(D)
            nf = int(pari.matsize(fa)[0])
            degs = []
            sqfree = True
            for i in range(nf):
                g = fa[0][i]; e = int(fa[1][i])
                if int(pari.poldegree(g, 'c')) == 0 and int(pari.poldegree(g, 'a')) == 0:
                    continue  # constant
                degs.append((int(pari.poldegree(g, 'a')), int(pari.poldegree(g, 'c')), e))
                if e > 1:
                    sqfree = False
            print(f'p={p} q={q}: disc factors (deg_a, deg_c, mult) = {degs}  squarefree={sqfree}', flush=True)

def roots(p, q, a, c):
    import numpy as np
    Tp = [float(z) for z in pari.Vec(cheb(p))]
    Tq = [float(z) for z in pari.Vec(cheb(q))]
    coef = np.array(Tp, dtype=complex)
    coef[p-q:] += a*np.array(Tq, dtype=complex)
    coef[-1] += c
    return np.roots(coef)

def track(p, q, path, steps=4000):
    import numpy as np
    a0, c0 = path(0.0)
    r0 = roots(p, q, a0, c0)
    cur = r0.copy()
    for k in range(1, steps+1):
        a, c = path(k/steps)
        new = roots(p, q, a, c)
        # match by nearest
        perm = []
        used = set()
        nxt = np.empty_like(cur)
        for i, z in enumerate(cur):
            d = np.abs(new - z)
            for j in np.argsort(d):
                if j not in used:
                    used.add(j); nxt[i] = new[j]; break
        cur = nxt
    # permutation: start root i -> end root which start index
    perm = []
    for z in cur:
        perm.append(int(np.argmin(np.abs(r0 - z))))
    return perm

def cycles(perm):
    n = len(perm); seen = [False]*n; ct = []
    for i in range(n):
        if not seen[i]:
            L = 0; j = i
            while not seen[j]:
                seen[j] = True; j = perm[j]; L += 1
            ct.append(L)
    return sorted(ct, reverse=True)

def mode_inf(p, q):
    R = 1e3
    a_fix = 0.7+0.2j
    print('loop c = R e^{it}, a fixed:', cycles(track(p, q, lambda t: (a_fix, R*cmath.exp(2j*math.pi*t)))))
    c_fix = 0.3-0.1j
    print('loop a = R e^{it}, c fixed:', cycles(track(p, q, lambda t: (R*cmath.exp(2j*math.pi*t), c_fix))))
    print('prediction: (p) for the c-loop; (p-q, q) for the a-loop  [Newton polygon]')

def mode_crit(pmax):
    random.seed(1)
    for p in range(3, pmax+1):
        for q in range(1, p):
            if math.gcd(p, q) != 1:
                continue
            a = pari(f'{random.randint(1,97)}/{random.randint(1,89)}')
            g = cheb(p) + a*cheb(q)
            dg = pari.deriv(g, 'x')
            # critical values: resultant in y of dg(x) and y - g(x)
            R = pari.polresultant(dg, pari('y') - g, 'x')
            sq = int(pari.poldegree(pari.gcd(R, pari.deriv(R, 'y')), 'y'))
            print(f'p={p} q={q} a={a}: crit-value poly deg {int(pari.poldegree(R,"y"))}, repeated-value degree {sq}')
        f1 = cheb(p) - 1; f2 = cheb(p) + 1
        print(f'   a=0: T_{p}-1 factors {[(int(pari.poldegree(fa,"x")), int(e)) for fa, e in zip(*pari.factor(f1))]}, '
              f'T_{p}+1 factors {[(int(pari.poldegree(fa,"x")), int(e)) for fa, e in zip(*pari.factor(f2))]}')

def mode_lis(p, q, m=6):
    import numpy as np
    rs = roots(p, q, 0.37+0.11j, -0.52+0.3j)
    idx = random.sample(range(p), m)
    pts = [(complex(pari(f'polchebyshev({q},1,{z.real}+I*({z.imag}))')), complex(pari(f'polchebyshev({p},1,{z.real}+I*({z.imag}))'))) for z in rs[idx]]
    M = np.array([[u, v, 1] for u, v in pts])
    print('fibre roots: singular values of [T_q, T_p, 1]:', np.linalg.svd(M, compute_uv=False))
    ts = np.random.randn(m) + 1j*np.random.randn(m)
    pts = [(complex(pari(f'polchebyshev({q},1,{z.real}+I*({z.imag}))')), complex(pari(f'polchebyshev({p},1,{z.real}+I*({z.imag}))'))) for z in ts]
    M = np.array([[u, v, 1] for u, v in pts])
    print('random t:     singular values of [T_q, T_p, 1]:', np.linalg.svd(M, compute_uv=False))

if __name__ == '__main__':
    md = sys.argv[1]
    if md == 'disc':
        mode_disc(int(sys.argv[2]))
    elif md == 'inf':
        mode_inf(int(sys.argv[2]), int(sys.argv[3]))
    elif md == 'crit':
        mode_crit(int(sys.argv[2]))
    elif md == 'lis':
        mode_lis(int(sys.argv[2]), int(sys.argv[3]))
