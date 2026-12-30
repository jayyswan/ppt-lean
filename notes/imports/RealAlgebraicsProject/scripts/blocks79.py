# blocks79.py: small-support linear relations among the 9 coordinate forms on Lambda (rows of Z, n x 4).
# For each triple of rows of rank <= 2 print the triple and the normalised relation; also 4-subsets of rank <= 3
# are generic for d = 4 (rank 4 needs 4 rows), so only triples are informative.
import sys, itertools, numpy as np
def rels(Z, tol=1e-6):
    rows = Z / np.abs(Z).max()
    out = []
    for tr in itertools.combinations(range(Z.shape[0]), 3):
        M = rows[list(tr)]
        u, sv, vh = np.linalg.svd(M.T)          # 4 x 3, kernel = relation among the 3 rows
        if sv[2] < tol * sv[0]:
            c = vh[2].conj(); c = c / c[np.argmax(np.abs(c))]
            out.append((tr, np.round(c, 3)))
    return out
if __name__ == '__main__':
    f = sys.argv[1]
    if f.endswith('.npz'):
        Zs = np.load(f)['Z']
    else:
        raise SystemExit('npz only here')
    for k, Z in enumerate(Zs):
        R = rels(Z)
        print(k, len(R), [(t, list(c)) for t, c in R][:4])

def rels4(Z, tol=1e-6):
    """4-subsets of coordinate rows of rank <= 3 (relations of support <= 4), with the normalised relation."""
    rows = Z / np.abs(Z).max(); out = []
    for q in itertools.combinations(range(Z.shape[0]), 4):
        sv = np.linalg.svd(rows[list(q)], compute_uv=False)
        if sv[3] < tol * sv[0]:
            vh = np.linalg.svd(rows[list(q)].T)[2]; c = vh[3].conj(); c = c / c[np.argmax(np.abs(c))]
            out.append((q, np.round(c, 3)))
    return out
