# inv90.py (session 90): exact Molien counts for PSL(2,8) < S_9 acting on St_8 = (permutation rep) - 1.
# Usage: python3 inv90.py [DMAX]
#  (1) dim Sym^d(St_8)^G for G = PSL(2,8) and for S_9 (d <= DMAX): the number of P-rational
#      polynomial functions of degree d on K_0 for a PSL(2,8)-field beyond the trace polynomials;
#  (2) multiplicity of St_8 in Sym^d(St_8) (degree-d covariant maps St -> St), against the number of
#      G-invariant conditions of degrees 4d and 5d that a covariant landing in D = {p1 = Q4 = Q5 = 0}
#      must satisfy (Chevalley-Weil-type count; a heuristic, not an obstruction).
# Eigenvalues of a permutation matrix are determined by its cycle type, so everything is exact.
import sys
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from psl28_90 import G, ctype
from collections import Counter
DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
N = 5 * DMAX + 2

def series_inv(types, weights, chi=None):
    """(1/|G|) sum_g chi(g) * (1-t) * prod_l 1/(1-t^l) truncated at degree N (St_8 Molien)."""
    tot = [Fr(0)] * (N + 1)
    order = sum(weights)
    for ty, w in zip(types, weights):
        s = [Fr(0)] * (N + 1); s[0] = Fr(1)
        for l in ty:
            # multiply by 1/(1 - t^l)
            for i in range(l, N + 1):
                s[i] += s[i - l]
        # multiply by (1 - t): remove the trivial summand
        s = [s[i] - (s[i - 1] if i else 0) for i in range(N + 1)]
        c = Fr(w) * (chi(ty) if chi else 1)
        for i in range(N + 1):
            tot[i] += c * s[i]
    return [x / order for x in tot]

cG = Counter(ctype(p) for p in G)
typesG, wG = list(cG), [cG[k] for k in cG]
# S_9 conjugacy classes by cycle type with sizes
from math import factorial
def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k): yield (k,) + p
def csize(p):
    c = Counter(p); d = 1
    for l, m in c.items(): d *= l ** m * factorial(m)
    return factorial(9) // d
typesS = list(partitions(9)); wS = [csize(p) for p in typesS]
invG = series_inv(typesG, wG); invS = series_inv(typesS, wS)
chiSt = lambda ty: ty.count(1) - 1
covG = series_inv(typesG, wG, chiSt)
print('d : dim Sym^d(St)^PSL(2,8) , ^S_9 , extra ; mult of St in Sym^d(St) for PSL(2,8)')
for d in range(0, DMAX + 1):
    print('%2d : %4d %4d %4d ; %4d' % (d, invG[d], invS[d], invG[d] - invS[d], covG[d]))
print('\ncovariant St -> St of degree d with image in D = {p1 = Q4 = Q5 = 0}: unknowns vs conditions')
for d in range(2, DMAX + 1):
    u = covG[d]
    c4 = invG[4 * d] if 4 * d <= N else None
    c5 = invG[5 * d] if 5 * d <= N else None
    print('d = %2d: unknowns %4d (projectively %d) ; conditions Q4: %s, Q5: %s' % (d, u, u - 1, c4, c5))
