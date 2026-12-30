# stab79.py: stabiliser in S_9 of Lambda (permutations tau of the 9 split coordinates with tau(Lambda) = Lambda).
# A P-rational Lambda for a primitive Galois group G must have trivial stabiliser (G normalises it).
# Usage: python3 stab79.py c <seed>  |  python3 stab79.py r <r> <seed> <k1,k2,...>
import sys, itertools, numpy as np
from blocks79 import rels
perms = np.array(list(itertools.permutations(range(9))))
def stab(Z, tol=1e-7):
    Q, _ = np.linalg.qr(Z)                 # 9 x 4 orthonormal (Hermitian) basis
    P = Q @ Q.conj().T
    out = []
    for chunk in np.array_split(perms, 20):
        Zp = Z[chunk]                        # B x 9 x 4
        Rr = Zp - np.einsum('ij,bjk->bik', P, Zp)
        nr = np.linalg.norm(Rr, axis=(1, 2)) / np.linalg.norm(Z)
        out += [tuple(p) for p, x in zip(chunk, nr) if x < tol]
    return out
def cyc(p):
    seen, cs = set(), []
    for i in range(9):
        if i in seen: continue
        c = [i]; seen.add(i); j = p[i]
        while j != i: c.append(j); seen.add(j); j = p[j]
        if len(c) > 1: cs.append(tuple(c))
    return cs
if __name__ == '__main__' and sys.argv[1] == 'c':
    d = np.load(f'quad79_c_{sys.argv[2]}.npz')
    Zs = list(d['Z']); labels = range(len(Zs))
elif __name__ == '__main__':
    r, seed = int(sys.argv[2]), int(sys.argv[3]); ks = [int(x) for x in sys.argv[4].split(',')]
    src = open('quad79.py').read()
    sys.argv = ['quad79.py', 'r', str(r), str(seed), '0']
    exec(src.split("    out = []\n    for st in range(starts):")[0])
    U = np.load(f'quad79_r{r}_{seed}.npy')
    Zs = [T @ lam_of(U[k]) for k in ks]; labels = ks
if __name__ == '__main__':
  for k, Z in zip(labels, Zs):
    S = stab(Z)
    print(k, f"triples {len(rels(Z))} |Stab| {len(S)} nontrivial: {[cyc(p) for p in S if cyc(p)][:6]}", flush=True)
