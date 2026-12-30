# frac80.py (session 80): completeness estimate of a (partial) witness set W of a component C:
# take 30 points of C (W tracked to random slices, one point each), slice through all of them, track W there
# and count hits; hits/30 estimates |W|/deg C. Usage: python3 frac80.py <k> [npts] [seed]
import sys, numpy as np
k_in = int(sys.argv[1]); npts = int(sys.argv[2]) if len(sys.argv) > 2 else 30; sd = int(sys.argv[3]) if len(sys.argv) > 3 else 3
sys.argv = ['mono80.py', str(k_in), '0']
exec(open('mono80.py').read().split("if __name__ == '__main__':")[0])
Dm = np.load(f'mono80_{k_in}.npz'); F = Dm['F']; W = list(Dm['W']); A1, b1 = Dm['A'], Dm['b']; v0 = Dm['v0']
C0 = cn @ v0[16:26]; d = A1.shape[0]
r2 = np.random.default_rng(sd)
pts = []
while len(pts) < npts:
    x = W[r2.integers(len(W))]
    y = track(x, (A1, b1), rslice(d), rg())
    if y is not None: pts.append(y)
Pm = np.array(pts); Mx = np.hstack([Pm, np.ones((len(Pm), 1))])
Vh = np.linalg.svd(Mx)[2]; Nul = Vh[len(Pm):].conj().T
Cf = Nul @ (r2.normal(size=(Nul.shape[1], d)) + 1j * r2.normal(size=(Nul.shape[1], d)))
Ast = Cf[:36].T; bst = -Cf[36]
hits = set(); ok = 0
for x in W:
    y = track(x, (A1, b1), (Ast, bst), rg())
    if y is None: continue
    ok += 1
    for j, pv in enumerate(pts):
        if same(y, pv): hits.add(j)
print(f"|W| = {len(W)}, paths ok {ok}; hits {len(hits)} of {npts}: estimated deg C ~ {len(W) * npts / max(1, len(hits)):.0f}")
