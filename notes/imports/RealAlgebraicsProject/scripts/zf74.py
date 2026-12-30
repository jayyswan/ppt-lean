# zf74.py (session 74, Nov 28): row F under the Nov 20 rules for nonics: egg x P-affine image of a fixed Q-sextic
# graph with the Chebyshev shape (T6 ~ x^6 - (3/2)x^4 + (9/16)x^2), three auxiliary crossings A(x).
# Good nonic tau (up to translation m): A(x) chi_tau(x) = T(x)^2 + q4(x), T = x^6 - Lam x^4 + (Lam^2/4) x^2 + al x + be,
# q4 = c (x - r)^2 (x^2 + p x + q), A monic cubic.  12 unknowns (k, m on an F_p-plane line + translation), 12 equations;
# A, al, be, c are eliminated linearly (coefficients x^11, x^10, x^9, x^7, x^6, x^4), leaving 7 variables.
#   python3 zf74.py <seed> [prime]   Singular: dim, vdim, eliminant degree in k, factor degrees
import sys, random, subprocess
SING = r'''
ring R = PRIME, (X,k,m,Lam,r,c,p,q), dp;
poly chi = 1;
CHIPROD
matrix C = coeffs(chi, X);
poly e1 = -C[9,1]; poly e2 = C[8,1]; poly e3 = -C[7,1]; poly e4 = C[6,1]; poly e5 = -C[5,1];
poly e6 = C[4,1]; poly e7 = -C[3,1]; poly e8 = C[2,1]; poly e9 = -C[1,1];
poly a2 = e1;
poly a1 = a2*e1 - e2 - 2*Lam;
poly a0 = a1*e1 - a2*e2 + e3;
poly E4 = -a0*e1 + a1*e2 - a2*e3 + e4 - 3*(Lam^2)/2;
poly al = (a0*e2 - a1*e3 + a2*e4 - e5)/2;
poly be = (-a0*e3 + a1*e4 - a2*e5 + e6 + (Lam^3)/2)/2;
poly E7 = a0*e4 - a1*e5 + a2*e6 - e7 + 2*Lam*al;
ideal I = E4, E7,
  c - (-a0*e5 + a1*e6 - a2*e7 + e8 + 2*Lam*be - (Lam^4)/16),
  c*(p - 2*r) - (a0*e6 - a1*e7 + a2*e8 - e9 - (Lam^2)*al/2),
  c*(q - 2*r*p + r^2) - (-a0*e7 + a1*e8 - a2*e9 - (Lam^2)*be/2 - al^2),
  c*(r^2*p - 2*r*q) - (a0*e8 - a1*e9 - 2*al*be),
  c*r^2*q - (-a0*e9 - be^2);
ring S = PRIME, (k,m,Lam,r,c,p,q), dp;
ideal I = imap(R, I);
LIB "elim.lib";
def SJ = sat(I, c*(r^2+p*r+q)*(p^2-4*q)*Lam); if (typeof(SJ) == "list") { ideal J = SJ[1]; } else { ideal J = SJ; }
J = std(J);
print("dim " + string(dim(J)) + " vdim " + string(vdim(J)));
ideal E = eliminate(J, m*Lam*r*c*p*q);
poly f = E[1];
print("eliminant degree " + string(deg(f)));
list FF = factorize(f);
string sdeg = "";
int i;
for (i = 1; i <= size(FF[1]); i++) { sdeg = sdeg + string(deg(FF[1][i])) + "^" + string(FF[2][i]) + " "; }
print("factors: " + sdeg);
quit;
'''
seed = int(sys.argv[1]); prime = int(sys.argv[2]) if len(sys.argv) > 2 else 32003
random.seed(seed)
a = [random.randrange(prime) for _ in range(9)]; b = [random.randrange(prime) for _ in range(9)]
prod = '\n'.join(f'chi = chi*(X - ({a[i]} + {b[i]}*k + m));' for i in range(9))
fn = f'zf74_{seed}.sing'
open(fn, 'w').write(SING.replace('PRIME', str(prime)).replace('CHIPROD', prod))
out = subprocess.run(['Singular', '-q', fn], capture_output=True, text=True)
print(f'seed {seed}, p = {prime}:', out.stdout.strip().replace('\n', ' | '), out.stderr.strip()[:300])
