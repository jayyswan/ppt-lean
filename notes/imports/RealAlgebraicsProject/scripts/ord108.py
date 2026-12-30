# ord108.py (session 108): Noether-Fano test for maximal singularities of Vbar = {p1 = p3 = p5 = 0} in P^9
# at its singular strata. For a point Q of Vbar and a degree n, computes the largest k such that some form f of
# degree n NOT vanishing on Vbar lies in I_V + m_Q^k (m-adic order on O_{V,Q} = ord along the exceptional divisor
# of the ordinary blow-up of Q when the tangent cone is integral), and compares with n * a(E).
# Usage: python3 ord108.py node NMAX         (Q = (1^5, (-1)^5), one of the 126 points (+-1)^5)
#        python3 ord108.py line NMAX a b     (general point of the singular line (a,a,-a,-a,b,b,b,-b,-b,-b),
#                                             restricted to a transversal hyperplane slice, so ord = ord along E_line)
#        python3 ord108.py smooth NMAX seed  (control: a random smooth point of Vbar)
# Also prints the Hilbert-Samuel function of O_{V,Q} (gives multiplicity and the tangent-cone degrees).
# Exact linear algebra mod p = 1000003 (python-flint nmod_mat).
import sys, itertools, random
import sympy as sp
from flint import nmod_mat
P = 1000003

mode = sys.argv[1]; NMAX = int(sys.argv[2])
NV = 10
if mode == 'node':
    Q = [1]*5 + [-1]*5
elif mode == 'line':
    a, b = int(sys.argv[3]), int(sys.argv[4])
    Q = [a, a, -a, -a, b, b, b, -b, -b, -b]
elif mode == 'smooth':
    # random smooth point: solve p1=p3=p5=0 numerically is not exact; instead use a point of the
    # involution type over Q: (x, -x, y, -y, z, -z, w, -w, s, -s) is in Vbar; it is smooth iff the squares take
    # >= 3 distinct values (S64 criterion: singular iff <= 2 distinct squares).
    random.seed(int(sys.argv[3]))
    vals = random.sample(range(2, 40), 5)
    Q = []
    for v in vals:
        Q += [v, -v]
else:
    sys.exit('mode?')
assert sum(Q) == 0 and sum(q**3 for q in Q) == 0 and sum(q**5 for q in Q) == 0

z = sp.symbols('z0:%d' % NV)
# chart: y_0 = Q_0 fixed (Q_0 != 0); p1 eliminates y_9 = -(y_0 + ... + y_8)
y = [sp.Integer(Q[0])] + [Q[i] + z[i] for i in range(1, NV - 1)]
y.append(-sum(y))
loc = list(z[1:NV - 1])                      # 8 local variables
if mode == 'line':
    # slice transversal to the line: the line direction at Q is d = e_B-part (vary b): (0,0,0,0,1,1,1,-1,-1,-1)
    # in the chart y_0 fixed it is the direction z_i = d_i (i = 1..8). Impose one linear equation that is
    # nonzero on d: sum_{i in B, i<=8} sign_i z_i = 0 -> eliminate z_4.
    d = [0, 0, 0, 0, 1, 1, 1, -1, -1, -1]
    rel = -(sum(d[i] * z[i] for i in range(5, NV - 1)))   # z4 = rel since d4 = 1
    y = [e.subs(z[4], rel) for e in y]
    loc = [v for v in loc if v != z[4]]
nl = len(loc)
G = [sp.Poly(sp.expand(sum(e**k for e in y)), *loc) for k in (3, 5)]


def monos(maxdeg):
    out = []
    for d in range(maxdeg + 1):
        for c in itertools.combinations_with_replacement(range(nl), d):
            e = [0] * nl
            for i in c:
                e[i] += 1
            out.append(tuple(e))
    return out


def orderof(poly):
    return min(sum(m) for m in poly.monoms())


def run(K, nmax):
    """Return (U rref basis over monomials of degree < K, index) ."""
    cols = monos(K - 1)
    idx = {m: i for i, m in enumerate(cols)}
    rows = []
    for g in G:
        og = orderof(g)
        terms = [(m, int(c)) for m, c in zip(g.monoms(), g.coeffs())]
        for mm in monos(K - 1 - og):
            r = {}
            for m, c in terms:
                s = tuple(a + b for a, b in zip(m, mm))
                if sum(s) < K:
                    r[idx[s]] = (r.get(idx[s], 0) + c) % P
            rows.append(r)
    M = nmod_mat(len(rows), len(cols), P)
    for i, r in enumerate(rows):
        for j, c in r.items():
            M[i, j] = c
    R, rank = M.rref()
    return cols, idx, R, rank


def hilbert_samuel(K):
    # dim O/(I + m^K) = #monomials of degree < K - rank(U_K)
    cols, idx, R, rank = run(K, 0)
    return len(cols) - rank


print('mode', mode, 'Q =', Q, 'local vars', nl)
print('orders of the local equations:', [orderof(g) for g in G])
hs = [hilbert_samuel(K) for K in range(1, 7)]
print('Hilbert-Samuel dim O/(I+m^K), K=1..7:', hs)
print('  first differences (Hilbert function of the tangent cone):', [hs[0]] + [hs[i] - hs[i - 1] for i in range(1, len(hs))])

# forms of degree <= n in the chart = deg <= n polys in the local vars (p1 eliminated, y_0 = const)
for n in range(1, NMAX + 1):
    Sn = monos(n)
    # dimension of forms vanishing on V in degree n: p3*S_{n-3} + p5*S_{n-5} (CI; no syzygy below degree 8)
    from math import comb
    dimI = (comb(nl + n - 3, n - 3) if n >= 3 else 0) + (comb(nl + n - 5, n - 5) if n >= 5 else 0)
    if mode == 'line':
        dimI = None     # on the slice the count differs; we report the kernel dimension against K = infinity proxy
    best = 0
    res = []
    thr = {'node': 2, 'line': 3, 'smooth': 5}[mode]
    Ks = range(1, thr * n + 3) if n <= 2 else range(thr * n - 1, thr * n + 2)
    for K in Ks:
        cols, idx, R, rank = run(K, n)
        # reduce each monomial of S_n (truncated to degree < K) modulo the row space R
        piv = {}
        for i in range(rank):
            for j in range(len(cols)):
                if int(R[i, j]) != 0:
                    piv[j] = i
                    break
        # build matrix of residues: for each f in S_n, residue vector over non-pivot columns
        nonpiv = [j for j in range(len(cols)) if j not in piv]
        npi = {j: t for t, j in enumerate(nonpiv)}
        Mres = nmod_mat(len(Sn), max(1, len(nonpiv)), P)
        for a, m in enumerate(Sn):
            if sum(m) >= K:
                continue
            j = idx[m]
            if j in piv:
                i = piv[j]
                # m = row_i - sum over nonpivot entries; residue = -(row_i restricted to nonpivots) + 0
                for jj in nonpiv:
                    c = int(R[i, jj])
                    if c:
                        Mres[a, npi[jj]] = (-c) % P
            else:
                Mres[a, npi[j]] = 1
        rk = Mres.rank() if nonpiv else 0
        kern = len(Sn) - rk          # dim of {f in S_n : f in I + m^K locally}
        res.append((K, kern))
    print('n = %d: dim{f in S_n : ord_Q f >= K} for K = %s: %s ; dim S_n = %d ; dim (I_V)_n = %s ; threshold n*a(E) to beat'
          % (n, [K for K, _ in res], [k for _, k in res], len(Sn), dimI))
    sys.stdout.flush()
