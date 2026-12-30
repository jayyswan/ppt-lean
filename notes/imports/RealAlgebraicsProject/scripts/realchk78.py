# realchk78.py: real planes in Y in the chart W = Er [I_3; N] (N real 5x3 after a random rotation), scipy least_squares,
# residual |Q4 coeffs| on an orthonormal real frame of the plane (QR inside the residual); prints the minimum over starts. Usage: realchk78.py <r> <starts> <seed>
import sys, numpy as np
from scipy.optimize import least_squares
exec(open('plane78.py').read().split("\nif mode == 'c':")[0].replace("seed = int(sys.argv[1]); starts = int(sys.argv[2])","seed=0; starts=0").replace("n = int(sys.argv[3]) if len(sys.argv) > 3 else 9","n = 9").replace("mode = sys.argv[4] if len(sys.argv) > 4 else 'c'","mode='x'"))
r = int(sys.argv[1]); st = int(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3])); s = (n - r)//2
T = np.zeros((n, n), complex)
for i in range(r): T[i, i] = 1
for j in range(s):
    a, b = r+2*j, r+2*j+1; T[a, a] = 1; T[a, b] = 1j; T[b, a] = 1; T[b, b] = -1j
tr = np.array([1.0]*r + [2.0, 0.0]*s)
Er = np.linalg.svd(tr.reshape(1, -1))[2][1:].T
R = np.linalg.qr(rng.normal(size=(n-1, n-1)))[0]
def res(x):
    N = x.reshape(n-4, 3); M = np.vstack([np.eye(3), N]); W = Er @ R @ M
    W = np.linalg.qr(W)[0]          # orthonormal real frame: no collapse to lower rank
    Z = T @ W; f = quartic_coeffs(Z)
    return np.concatenate([f.real, f.imag])
best = []
for k in range(st):
    out = least_squares(res, rng.normal(size=3*(n-4))*2, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=800)
    best.append(np.linalg.norm(out.fun))
print(f"r = {r}: min normalised residual over {st} starts: {np.round(np.sort(best)[:6], 8)}")
