# zeq74.py (session 74, Nov 28): the nonic egg-row hypersurface Z_EQ (egg x P-affine image of y = x^5 -+ x^3,
# one auxiliary crossing s).  Good nonic tau (up to translation):  (x - s) chi_tau(x) = T(x)^2 + q4(x),
# T = x^5 - L x^3 + al x + be (L of either sign: y = x^5 - x^3 or x^5 + x^3; L = 0 is y = x^5),
# q4 = c (x - r)^2 (x^2 + p x + q)  (egg: double root r = rho, simple roots nu1, nu2).
# Coefficient reduction (tau translated by m, chi = x^9 - e1 x^8 + ...):
#   x^9: s = -e1;  x^8: L = -(e2 + s e1)/2;  x^7: X7 := e3 + s e2 = 0 (Y_K);  x^6: al = (e4 + s e3 - L^2)/2;
#   x^5: be = -(e5 + s e4)/2;  x^4: c = e6 + s e5 + 2 L al;  x^3: c (p - 2r) = -(e7 + s e6) + 2 L be;
#   x^2: c (q - 2 r p + r^2) = e8 + s e7 - al^2;  x^1: c (r^2 p - 2 r q) = -(e9 + s e8) - 2 al be;  x^0: c r^2 q = s e9 - be^2.
# Modes:
#   python3 zeq74.py check <seed>          numerical check of the reduction on planted complex data
#   python3 zeq74.py line <seed> [prime]   exact count mod p: tau_i = a_i + k b_i + m on a random F_p-plane
#                                          (line + translation), Singular: vdim, eliminant degree in k, factor degrees
import sys, random, subprocess, os

def red_eqs(e, m_unused=None):
    pass

def check(seed):
    import numpy as np
    rng = np.random.default_rng(seed)
    L = rng.normal(); al, be = rng.normal(size=2)
    T = np.poly1d([1, 0, -L, 0, al, be])
    r, pp, qq = rng.normal(size=3)
    s = rng.normal()
    base = np.poly1d([1, -r])**2 * np.poly1d([1, pp, qq])
    c = -T(s)**2 / base(s)
    F = T * T + base * float(c)
    chi, rem = np.polydiv(F.coeffs, [1, -s])
    tau = np.roots(chi)
    m = rng.normal()          # translate tau: tau' = tau + m must be good with T centred after undoing m
    tau2 = tau + m
    e = np.poly(tau2 - m)     # undo the translation (the script's plane parameter m plays this role)
    E = [1] + [(-1)**j * e[j] for j in range(1, 10)]
    s_ = -E[1]; L_ = -(E[2] + s_ * E[1]) / 2; X7 = E[3] + s_ * E[2]
    al_ = (E[4] + s_ * E[3] - L_**2) / 2; be_ = -(E[5] + s_ * E[4]) / 2
    c_ = E[6] + s_ * E[5] + 2 * L_ * al_
    print('remainder', np.max(np.abs(rem)), ' s', abs(s_ - s), ' L', abs(L_ - L), ' X7', abs(X7), ' al', abs(al_ - al),
          ' be', abs(be_ - be), ' c', abs(c_ - c))
    p_ = 2 * r + (-(E[7] + s_ * E[6]) + 2 * L_ * be_) / c_
    q_ = 2 * r * p_ - r**2 + (E[8] + s_ * E[7] - al_**2) / c_
    eq1 = c_ * (r**2 * p_ - 2 * r * q_) - (-(E[9] + s_ * E[8]) - 2 * al_ * be_)
    eq0 = c_ * r**2 * q_ - (s_ * E[9] - be_**2)
    print('p', abs(p_ - pp), ' q', abs(q_ - qq), ' eq1', abs(eq1), ' eq0', abs(eq0))

SING = r'''
ring R = PRIME, (X,k,m,r,c,p,q), dp;
poly chi = 1;
CHIPROD
matrix C = coeffs(chi, X);
poly e1 = -C[9,1]; poly e2 = C[8,1]; poly e3 = -C[7,1]; poly e4 = C[6,1]; poly e5 = -C[5,1];
poly e6 = C[4,1]; poly e7 = -C[3,1]; poly e8 = C[2,1]; poly e9 = -C[1,1];
poly s = -e1; poly L = -(e2 + s*e1)/2; poly X7 = e3 + s*e2;
poly al = (e4 + s*e3 - L^2)/2; poly be = -(e5 + s*e4)/2;
ideal I = c - (e6 + s*e5 + 2*L*al),
          c*(p - 2*r) - (-(e7 + s*e6) + 2*L*be),
          c*(q - 2*r*p + r^2) - (e8 + s*e7 - al^2),
          c*(r^2*p - 2*r*q) - (-(e9 + s*e8) - 2*al*be),
          c*r^2*q - (s*e9 - be^2),
          X7;
ring S = PRIME, (k,m,r,c,p,q), dp;
ideal I = imap(R, I);
option(redSB);
LIB "elim.lib";
def SJ = sat(I, c*(r^2+p*r+q)*(p^2-4*q)); if (typeof(SJ) == "list") { ideal J = SJ[1]; } else { ideal J = SJ; }
J = std(J);
print("dim " + string(dim(J)) + " vdim " + string(vdim(J)));
ideal E = eliminate(J, m*r*c*p*q);
poly f = E[1];
print("eliminant degree " + string(deg(f)));
list F = factorize(f);
string sdeg = "";
int i;
for (i = 1; i <= size(F[1]); i++) { sdeg = sdeg + string(deg(F[1][i])) + "^" + string(F[2][i]) + " "; }
print("factors: " + sdeg);
quit;
'''

def line(seed, prime):
    random.seed(seed)
    a = [random.randrange(prime) for _ in range(9)]
    b = [random.randrange(prime) for _ in range(9)]
    prod = '\n'.join(f'chi = chi*(X - ({a[i]} + {b[i]}*k + m));' for i in range(9))
    code = SING.replace('PRIME', str(prime)).replace('CHIPROD', prod)
    fn = f'zeq74_{seed}.sing'
    open(fn, 'w').write(code)
    out = subprocess.run(['Singular', '-q', fn], capture_output=True, text=True, timeout=3000)
    print(out.stdout.strip().replace('\n', ' | '))
    print(f'seed {seed}, p = {prime}:', out.stdout.strip().replace('\n', ' | '), out.stderr.strip()[:300])

if __name__ == '__main__':
    if sys.argv[1] == 'irr':
        pass
    elif sys.argv[1] == 'check':
        check(int(sys.argv[2]))
    else:
        line(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 32003)

def irr(seed, primes):
    # one integer line, factor degrees of the eliminant mod several primes; common subset sums
    random.seed(seed)
    a = [random.randint(-20, 20) for _ in range(9)]
    b = [random.randint(-20, 20) for _ in range(9)]
    prod = '\n'.join(f'chi = chi*(X - (({a[i]}) + ({b[i]})*k + m));' for i in range(9))
    common = None
    for P in primes:
        code = SING.replace('PRIME', str(P)).replace('CHIPROD', prod)
        fn = f'zeq74_irr_{seed}_{P}.sing'
        open(fn, 'w').write(code)
        out = subprocess.run(['Singular', '-q', fn], capture_output=True, text=True, timeout=3000).stdout
        line_f = [l for l in out.splitlines() if l.startswith('factors')]
        line_v = [l for l in out.splitlines() if l.startswith('dim')]
        degs = [int(t.split('^')[0]) for t in line_f[0].split(':')[1].split()] if line_f else []
        degs = [d for d in degs if d > 0]
        sums = {0}
        for d in degs:
            sums |= {x + d for x in sums}
        common = sums if common is None else common & sums
        print(P, line_v[0] if line_v else out[:200], sorted(degs))
    print('common subset sums:', sorted(common))

if __name__ == '__main__' and sys.argv[1] == 'irr':
    irr(int(sys.argv[2]), [int(x) for x in sys.argv[3].split(',')])
