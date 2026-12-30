# Session 73: identify the repeated linear factor of disc_x(q4) on F_p-lines of X_A.
# Usage: python3 sq73.py <p> <nlines> <seed>
import sys, random
exec(open('hdeg73.py').read().split("\ndef main")[0])
p, n, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
for i in range(n):
    A, B, tries = line_XA(p, rng)
    d, q4 = q4disc(A, B, p)
    dd = pari('Mod(1,%d)' % p) * d
    f = pari.factor(dd)
    for j in range(len(f[0])):
        if int(pari.poldegree(f[0][j], 't')) == 1 and int(f[1][j]) >= 2:
            lin = pari.lift(f[0][j]); t0 = (-int(pari.polcoef(lin, 0, 't')) * pow(int(pari.polcoef(lin, 1, 't')), -1, p)) % p
            u = [(a + t0*b) % p for a, b in zip(A, B)]
            coll = len(u) - len(set(u))
            q = pari.subst(pari.lift(q4), 't', t0); q = pari('Mod(1,%d)' % p) * q
            fq = pari.factor(q) if q != 0 else 'zero'
            p2 = sum(x*x for x in u) % p; p3 = sum(x**3 for x in u) % p
            pairs = sum(1 for a in range(10) for b in range(a+1, 10) if (u[a] + u[b]) % p == 0)
            print('line', i, 't0', t0, 'mult', int(f[1][j]), '| coinciding coords', coll, '| pairs u_i = -u_j:', pairs, '| p2', p2, 'p3', p3, '| q4(t0) factors', fq if fq == 'zero' else [(int(pari.poldegree(fq[0][k])), int(fq[1][k])) for k in range(len(fq[0]))], '| deg q4', pari.poldegree(q), flush=True)
