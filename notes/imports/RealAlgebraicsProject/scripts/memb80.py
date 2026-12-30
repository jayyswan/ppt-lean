# memb80.py (session 80): batched membership test for the A_9-stability of a clean component C.
# Reads mono80_<k>.npz (witness set W, possibly partial, for the slice (A, b); chart F; v0). Picks `ng` random
# g in A_9, forms v(g.Lambda) for both orders (q, q') and (q', q), chooses d linear slice equations through all of
# these points (2*ng <= 35 - d), tracks W to that slice and counts endpoints equal to some v(g.Lambda).
# If A_9 stabilises C, every g.Lambda lies on C, so a fraction ~ |W|/deg C of them should be hit.
# Control: the same with g = identity-type points v(Lambda) itself is automatic (v0 lies on C).
# Usage: python3 memb80.py <k> <ng> [seed] [group: A9|S9|cyc]
import sys, numpy as np
k_in = int(sys.argv[1]); ng = int(sys.argv[2]); sd = int(sys.argv[3]) if len(sys.argv) > 3 else 5
grp = sys.argv[4] if len(sys.argv) > 4 else 'A9'
sys.argv = ['mono80.py', str(k_in), '0']
exec(open('mono80.py').read().split("if __name__ == '__main__':")[0])
Dm = np.load(f'mono80_{k_in}.npz'); F = Dm['F']; W = list(Dm['W']); A1, b1 = Dm['A'], Dm['b']; v0 = Dm['v0']
C0 = cn @ v0[16:26]
D = np.load('clean80.npz'); Z, s, t = D['Z'][k_in], D['s'][k_in], D['t'][k_in]
d = A1.shape[0]
r2 = np.random.default_rng(sd)
def rand_even():
    while True:
        p = r2.permutation(9)
        # parity
        sgn = 1; seen = [False] * 9
        for i in range(9):
            if not seen[i]:
                j = i; L = 0
                while not seen[j]: seen[j] = True; j = p[j]; L += 1
                sgn *= (-1) ** (L - 1)
        if grp == 'S9' or sgn == 1: return p
def perm_mat(p): P = np.zeros((9, 9)); P[np.arange(9), p] = 1; return P
def tov(Zg, a, b):
    # v-coordinates of (Lambda_g, q, q') on the normalisation cn . s = C0 used by the witness set
    v = to_v(Zg, a, b).copy(); lam = C0 / (cn @ v[16:26])
    v[16:26] *= lam; v[26:36] /= lam
    for _ in range(8):                         # min-norm Gauss-Newton onto the defining equations
        R, J = RJ(v); v = v + np.linalg.lstsq(J, -R, rcond=None)[0]
    return v
# the point v0 itself must be on C: check that W tracked to a slice through v0 hits it (sanity)
pts = []
gs = [rand_even() for _ in range(ng)]
for p in gs:
    Zg = perm_mat(p) @ Z
    pts.append(tov(Zg, s, t)); pts.append(tov(Zg, t, s))
pts.append(v0)                                       # control: v0 is on C
print('max residual of the target points on the defining equations:', [f'{np.linalg.norm(RJ(p)[0]):.0e}' for p in pts])
Pm = np.array(pts)                                   # (2 ng + 1) x 36
# d slice equations A v = b through all points: rows of [A | -b] orthogonal to [Pm | 1]
Mx = np.hstack([Pm, np.ones((len(Pm), 1))])
U, sv, Vh = np.linalg.svd(Mx)
Nul = Vh[len(Pm):].conj().T                          # (37) x (37 - npts) null space basis
Cf = Nul @ (r2.normal(size=(Nul.shape[1], d)) + 1j * r2.normal(size=(Nul.shape[1], d)))
Ast = Cf[:36].T; bst = -Cf[36]
print(f"component {D['src'][k_in]} dim {d}; |W| = {len(W)}; {len(Pm)} target points (last = v0 control); max slice residual {np.max(np.abs(Pm @ Ast.T - bst)):.1e}", flush=True)
hits = []; ok = 0
for x in W:
    y = track(x, (A1, b1), (Ast, bst), rg())
    if y is None: continue
    ok += 1
    for j, pv in enumerate(pts):
        if same(y, pv): hits.append(j)
print(f"paths ok {ok}/{len(W)}; hits: {sorted(set(hits))} (index {len(Pm) - 1} = v0 control)")
