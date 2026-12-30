# slice76.py (session 76): exact counts for the egg locus E = {a5 = 3a3 - 6a1, a7 = 3a3 - 8a1, a9 = a3 - 3a1}
# (a_k = coefficient of x^(10-k) in chi_s) on random affine linear slices of the split model F_p^10, by Singular.
# usage: python3 slice76.py <mode> <seed> [p]
#   mode plane : random affine 3-plane: vdim, vdim of the radical (distinct points)
#   mode origin: random 3-plane through s = 0: vdim, vdim after saturating the origin (multiplicity of 0)
#   mode curve : random affine 4-plane: dim of the singular locus of the curve E ∩ Pi (R1 test; -1 = smooth)
#   mode inf   : boundary {e5 = e7 = e9 = 0} on a random linear 3-space through 0 (projective count)
import sys, random, subprocess
mode, seed = sys.argv[1], int(sys.argv[2]); p = int(sys.argv[3]) if len(sys.argv) > 3 else 32003
random.seed(seed)
nv = 4 if mode in ('curve', 'inf') else 3
vs = ','.join(f't{k+1}' for k in range(nv))
lin = []
for j in range(10):
    c0 = 0 if mode in ('origin', 'inf') else random.randrange(p)
    lin.append('+'.join([str(c0)] + [f'{random.randrange(p)}*t{k+1}' for k in range(nv)]))
src = [f'ring r = {p}, ({vs}), dp;', 'option(redSB);', 'matrix E[1][11]; E[1,1] = 1;', 'poly L; int j; int k;']
for j in range(10):
    src.append(f'L = {lin[j]};')
    src.append('for (k = 10; k >= 1; k--) { E[1,k+1] = E[1,k+1] + L*E[1,k]; }')
# a_k = (-1)^k e_k; for odd k a_k = -e_k (common sign, irrelevant); use e's
src.append('poly e1 = E[1,2]; poly e3 = E[1,4]; poly e5 = E[1,6]; poly e7 = E[1,8]; poly e9 = E[1,10];')
if mode == 'inf':
    src.append('ideal I = e5, e7, e9, ' + '+'.join(['1'] + [f'{random.randrange(p)}*t{k+1}' for k in range(nv)]) + ';')
else:
    src.append('ideal I = e5 - 3*e3 + 6*e1, e7 - 3*e3 + 8*e1, e9 - e3 + 3*e1;')
src.append('ideal G = std(I); print("dim " + string(dim(G)) + " vdim " + string(vdim(G)));')
if mode == 'plane':
    src += ['LIB "primdec.lib";', 'ideal R = std(radical(I)); print("radical vdim " + string(vdim(R)));']
if mode == 'origin':
    src += ['LIB "elim.lib";', 'def S0 = sat(I, maxideal(1)); ideal S; if (typeof(S0) == "list") { S = S0[1]; } else { S = S0; } S = std(S); print("saturated vdim " + string(vdim(S)));']
if mode == 'inf':
    src += ['LIB "elim.lib";', 'def S0 = sat(I, maxideal(1)); ideal S; if (typeof(S0) == "list") { S = S0[1]; } else { S = S0; } S = std(S); print("saturated (projective points of the cone) dim " + string(dim(S)) + " vdim " + string(vdim(S)));']
if mode == 'curve':
    src += ['ideal J = I + minor(jacob(I), 3);', 'J = std(J); print("singular locus dim " + string(dim(J)) + " vdim " + string(vdim(J)));']
src.append('quit;')
open(f'slice76_{mode}_{seed}.sing', 'w').write('\n'.join(src) + '\n')
out = subprocess.run(['Singular', '-q', f'slice76_{mode}_{seed}.sing'], capture_output=True, text=True)
print(mode, seed, p, out.stdout.strip(), out.stderr.strip()[:300])
