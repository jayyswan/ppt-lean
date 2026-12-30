# cls80.py (session 80): classify complex quadric-surface solutions Lambda in Y (from quad79.py c, npz files).
# For each solution: intrinsic local family dimension (tangent space of {(Lambda, q, q')} modulo the scaling
# (q, q') -> (c q, q'/c)), small-support relations (triples rank <= 2, 4-subsets rank <= 3), |Stab| in S_9,
# CLEAN flag. Usage: python3 cls80.py quad79_c_1.npz quad79_c_2.npz  -> writes clean80.npz (clean ones).
import sys, itertools, numpy as np
from blocks79 import rels, rels4
from stab79 import stab
n = 9
idx = [(i, j) for i in range(4) for j in range(i, 4)]
E = np.linalg.qr(np.vstack([np.ones(n), np.eye(n)[:-1]]).T)[0][:, 1:]      # n x 8 trace-zero basis

def Q4(Zx): return 6 * np.sum(Zx**4, axis=0) - np.sum(Zx**2, axis=0)**2
def gradQ4(Zx):
    p2 = np.sum(Zx**2, axis=0); return 24 * Zx**3 - 4 * p2 * Zx

def famdim(Z, s, t, m=60, seed=0, ret_sv=False):
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(4, m)) + 1j * rng.normal(size=(4, m))
    MON = np.array([X[i] * X[j] for (i, j) in idx])
    # complement of Lambda inside trace-zero: 4 vectors
    Ez = E.astype(complex)
    Pz = Z @ np.linalg.pinv(Z)
    C = Ez - Pz @ Ez
    U, sv, _ = np.linalg.svd(C); W = U[:, :4]                       # n x 4, spans trace-zero / Lambda
    G = gradQ4(Z @ X)                                                 # n x m
    GW = W.T @ G                                                      # 4 x m
    J = np.zeros((m, 36), complex)
    for a in range(4):
        for b in range(4):
            J[:, 4 * a + b] = X[a] * GW[b]                            # Lambda -> Lambda + W M, M_{b a}
    qs, qt = s @ MON, t @ MON
    J[:, 16:26] = -(MON * qt).T
    J[:, 26:36] = -(MON * qs).T
    sv = np.linalg.svd(J, compute_uv=False)
    rank = int(np.sum(sv > 1e-8 * sv[0]))
    d = 36 - rank - 1                                                  # minus the (q, q') scaling
    return (d, sv) if ret_sv else d

def classify(Z, s, t):
    d = famdim(Z, s, t)
    R3 = rels(Z, 1e-6); R4 = rels4(Z, 1e-6); S = stab(Z)
    clean = (len(R3) == 0 and len(R4) == 0 and len(S) == 1)
    return d, len(R3), len(R4), len(S), clean

if __name__ == '__main__':
    keep = {'Z': [], 's': [], 't': [], 'src': []}
    for f in sys.argv[1:]:
        D = np.load(f)
        for k in range(len(D['Z'])):
            Z, s, t = D['Z'][k], D['s'][k], D['t'][k]
            d, n3, n4, ns, cl = classify(Z, s, t)
            print(f"{f} #{k}: dim {d} triples {n3} quads {n4} |Stab| {ns} {'CLEAN' if cl else ''}", flush=True)
            if cl:
                keep['Z'].append(Z); keep['s'].append(s); keep['t'].append(t); keep['src'].append(f'{f}#{k}')
    np.savez('clean80.npz', Z=np.array(keep['Z']), s=np.array(keep['s']), t=np.array(keep['t']), src=np.array(keep['src']))
    print('clean:', keep['src'])
