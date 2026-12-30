# irr76.py (session 76): one integer affine 3-plane in the split model; for several primes p, the univariate
# eliminant (finduni) of E ∩ plane mod p and its factor degrees; common subset sums {0, 315} => irreducible over Q.
# usage: python3 irr76.py <seed> <nprimes>
import sys, random, subprocess, itertools
seed, npr = int(sys.argv[1]), int(sys.argv[2]); random.seed(seed)
lin = ['+'.join([str(random.randint(-9, 9))] + [f'({random.randint(-9, 9)})*t{k+1}' for k in range(3)]) for j in range(10)]
primes = [p for p in range(10007, 20000) if all(p % q for q in range(2, 142))][:npr]
sums_all = None
for p in primes:
    src = [f'ring r = {p}, (t1,t2,t3), dp;', 'option(redSB);', 'matrix E[1][11]; E[1,1] = 1;', 'poly L; int k;']
    for j in range(10):
        src.append(f'L = {lin[j]};'); src.append('for (k = 10; k >= 1; k--) { E[1,k+1] = E[1,k+1] + L*E[1,k]; }')
    src += ['poly e1 = E[1,2]; poly e3 = E[1,4]; poly e5 = E[1,6]; poly e7 = E[1,8]; poly e9 = E[1,10];',
            'ideal I = e5 - 3*e3 + 6*e1, e7 - 3*e3 + 8*e1, e9 - e3 + 3*e1;',
            'map ch = r, t1 + 3*t2 - 5*t3, t2, t3; I = ch(I);',
            'ideal G = std(I); print("vdim " + string(vdim(G)));',
            'ideal U = finduni(G); poly u = U[1]; print("deg " + string(deg(u)));',
            'list F = factorize(u); int i; string sd = ""; for (i = 1; i <= size(F[1]); i++) { if (deg(F[1][i]) > 0) { sd = sd + string(deg(F[1][i])) + "^" + string(F[2][i]) + " "; } } print("factors " + sd);', 'quit;']
    open(f'irr76_{p}.sing', 'w').write('\n'.join(src) + '\n')
    out = subprocess.run(['Singular', '-q', f'irr76_{p}.sing'], capture_output=True, text=True, timeout=600).stdout
    print(p, out.replace('\n', ' | '), flush=True)
    degs = []
    for tok in out.split('factors')[-1].split():
        d, m = tok.split('^'); degs += [int(d)] * int(m)
    sums = {0}
    for d in degs: sums |= {x + d for x in sums}
    sums_all = sums if sums_all is None else sums_all & sums
    print('  common subset sums so far:', sorted(sums_all) if len(sums_all) < 12 else len(sums_all), flush=True)
