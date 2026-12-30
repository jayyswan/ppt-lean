#!/usr/bin/env python3
"""Session 89: triple roots of f = T_p + a T_q + c (coprime p > q).
A root of multiplicity >= 3 at x0 <=> W(x0) = T_p'T_q'' - T_p''T_q' = 0, a = -T_p'(x0)/T_q'(x0).
Checks (exact where stated): gcd(T_p', T_q') = 1 [exact]; gcd(W, W2) = 1 with W2 = T_p'T_q''' - T_p'''T_q'
(no root of multiplicity >= 4) [exact]; distinct roots of W give distinct (a, c) (no fibre with two
triple roots) [numerical, 80 digits].  Usage: python3 trip89.py PMAX   (seconds)."""
import sys, math, cypari
pari = cypari.pari
pari.set_real_precision(80)
pmax = int(sys.argv[1])
for p in range(3, pmax+1):
    for q in range(1, p):
        if math.gcd(p, q) != 1: continue
        Tp = pari(f'polchebyshev({p},1,x)'); Tq = pari(f'polchebyshev({q},1,x)')
        d = lambda g, k: pari.deriv(g, 'x') if k == 1 else pari.deriv(d(g, k-1), 'x')
        g1 = int(pari.poldegree(pari.gcd(d(Tp,1), d(Tq,1)), 'x'))
        W = d(Tp,1)*d(Tq,2) - d(Tp,2)*d(Tq,1)
        W2 = d(Tp,1)*d(Tq,3) - d(Tp,3)*d(Tq,1)
        g2 = int(pari.poldegree(pari.gcd(W, W2), 'x')) if q >= 1 else -1
        sqW = int(pari.poldegree(pari.gcd(W, pari.deriv(W,'x')), 'x'))
        rts = pari.polroots(W)
        pts = []
        for z in rts:
            a = -pari.subst(d(Tp,1),'x',z)/pari.subst(d(Tq,1),'x',z)
            c = -pari.subst(Tp,'x',z) - a*pari.subst(Tq,'x',z)
            pts.append((complex(a), complex(c)))
        mind = min((abs(pts[i][0]-pts[j][0]) + abs(pts[i][1]-pts[j][1]) for i in range(len(pts)) for j in range(i)), default=float('inf'))
        print(f'p={p} q={q}: deg W={int(pari.poldegree(W,"x"))}, gcd(Tp\',Tq\')={g1}, W squarefree={sqW==0}, gcd(W,W2)={g2}, min (a,c)-distance between triple-root fibres={mind:.3g}')
