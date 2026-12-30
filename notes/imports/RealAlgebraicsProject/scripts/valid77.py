#!/usr/bin/env python3
"""Session 77 validation of the conic-count method of conic77.py: conics through a
point of a quartic del Pezzo surface (2,2) in P^4 (expected 10: one per conic class).
Usage: python3 valid77.py <seed> [p]"""
import sys, random, subprocess
seed = int(sys.argv[1]); p = int(sys.argv[2]) if len(sys.argv) > 2 else 32003
rng = random.Random(seed)
x = [1, 0, 0, 0, 0]  # put x at e0: quadrics without y1^2 term
def quad():
    terms = []
    for i in range(5):
        for j in range(i, 5):
            if (i, j) == (0, 0): continue
            terms.append('%d*y(%d)*y(%d)' % (rng.randrange(p), i + 1, j + 1))
    return '+'.join(terms)
lu = [rng.randrange(p) for _ in range(5)]
s = ['LIB "elim.lib";', 'ring R0 = %d, (y(1..5)), dp;' % p, 'poly F = %s; poly G = %s;' % (quad(), quad()),
     'ring R = %d, (u(1..5), w(1..5), t), dp;' % p,
     'map phi = R0, ' + ', '.join('%d + t*u(%d) + t^2*w(%d)' % (x[i], i + 1, i + 1) for i in range(5)) + ';',
     'matrix C1 = coeffs(phi(F), t); matrix C2 = coeffs(phi(G), t);',
     'ideal I = t, u(1), %s - 1;' % '+'.join('%d*u(%d)' % (lu[i], i + 1) for i in range(5)),
     'int k; for (k = 2; k <= nrows(C1); k++) { I = I, C1[k,1]; } for (k = 2; k <= nrows(C2); k++) { I = I, C2[k,1]; }',
     'matrix M[3][5] = ' + ', '.join(map(str, x)) + ', ' + ', '.join('u(%d)' % (i + 1) for i in range(5)) + ', ' + ', '.join('w(%d)' % (i + 1) for i in range(5)) + ';',
     'ideal J = std(I); dim(J); vdim(J); ideal Js = sat(J, minor(M, 3)); Js = std(Js); dim(Js); vdim(Js); vdim(std(radical(Js)));', 'quit;']
open('/tmp/valid77.sing', 'w').write('\n'.join(s) + '\n')
print(subprocess.run(['Singular', '-q', '/tmp/valid77.sing'], capture_output=True, text=True).stdout)
