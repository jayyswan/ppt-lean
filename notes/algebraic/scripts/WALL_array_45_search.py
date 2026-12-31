"""Search for 4-column x 5-row square arrays over Qbar(z) with Laurent-degree-1 entries.

Entry Z_i + T_j = a w + b/w + c (w = z^2) is a square in Qbar(z) iff
  c^2 = 4ab (cone, (sqrt(a) z + sqrt(b)/z)^2)   or   a = b = 0, c != 0 (axis, constant).
Columns s_1 = 0, s_2, s_3, s_4 in C^3; rows r_i in C^3. Row types:
  ('cone',)   all four entries on the cone;
  ('axis', j) entry with column j on the axis, the other three on the cone.
Translation Gonality §6's 4x4 array is the type [axis1, axis1, axis2, axis2].
Numerical least squares from random complex starts; candidates are then checked
for distinct rows/columns, nonzero entries and non-trivial (non-proportional) data.
"""
import numpy as np, itertools, sys
from scipy.optimize import least_squares

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

def q(v):
    return v[2]**2 - 4*v[0]*v[1]

def unpack(x, types):
    z = x[0::2] + 1j*x[1::2]
    k = 0
    c2 = z[k]; k += 1
    S = [np.zeros(3, complex), np.array([-1, -1, c2])]
    for _ in range(2):
        S.append(z[k:k+3]); k += 3
    R = []
    for t in types:
        if t[0] == 'cone':
            R.append(z[k:k+3]); k += 3
        else:
            j = t[1]; C = z[k]; k += 1
            R.append(np.array([-S[j][0], -S[j][1], C - S[j][2]]))
    return S, R

def nvars(types):
    return 1 + 6 + sum(3 if t[0] == 'cone' else 1 for t in types)

def resid(x, types):
    S, R = unpack(x, types)
    out = []
    for r, t in zip(R, types):
        for j in range(4):
            if t[0] == 'axis' and t[1] == j:
                continue
            out.append(q(r + S[j]))
    out = np.array(out)
    return np.concatenate([out.real, out.imag])

def good(S, R, types, tol=1e-6):
    E = [[r + s for s in S] for r in R]
    for i, row in enumerate(E):
        for j, e in enumerate(row):
            if np.linalg.norm(e) < 1e-4:
                return False
    for a, b in itertools.combinations(R, 2):
        if np.linalg.norm(a - b) < 1e-4: return False
    for a, b in itertools.combinations(S, 2):
        if np.linalg.norm(a - b) < 1e-4: return False
    # trivial family: all (a,b) parts of entries proportional to one isotropic vector
    M = np.array([e for row in E for e in row])
    if np.linalg.matrix_rank(M, tol=1e-6) <= 1: return False
    return True

def search(types, tries=400):
    hits = []
    n = nvars(types)
    for _ in range(tries):
        x0 = rng.normal(size=2*n) * 1.5
        sol = least_squares(resid, x0, args=(types,), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        if np.max(np.abs(sol.fun)) < 1e-10:
            S, R = unpack(sol.x, types)
            if good(S, R, types):
                hits.append((S, R))
    return hits

if __name__ == '__main__':
    cases = {
        'check 4x4 [a1,a1,a2,a2]': [('axis', 1), ('axis', 1), ('axis', 2), ('axis', 2)],
    }
    rowtypes = [('cone',)] + [('axis', j) for j in range(4)]
    for combo in itertools.combinations_with_replacement(rowtypes, 5):
        if sum(1 for t in combo if t[0] == 'cone') > 2: continue
        cases[str(combo)] = list(combo)
    for name, types in cases.items():
        hits = search(types, tries=int(sys.argv[2]) if len(sys.argv) > 2 else 150)
        print(name, 'vars', nvars(types), 'eqs', len(resid(np.zeros(2*nvars(types)), types))//2, 'hits', len(hits), flush=True)
        if hits and 'check' not in name:
            S, R = hits[0]
            print('  S =', np.round(S, 6).tolist()); print('  R =', np.round(R, 6).tolist())
