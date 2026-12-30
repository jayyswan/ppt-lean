# loc87.py: local type of M_9 at a point y with charpoly T_9 + c, c = +-1 (four double roots).
# Coordinates: pairs (y, y') near (b_i, b_i) -> u_i = y + y', v_i = (y - y')^2 (smooth on the
# quotient), simple coordinate z. p_k(u, v, z) = z^k + sum_i 2 sum_j C(k,2j) (u_i/2)^(k-2j) (v_i/4)^j.
# M_9 = preimage of S' = {p_k = pi_k, k <= 7} in (u, v, z)-space under w_i -> v_i = w_i^2.
# Checks: (1) rank 7 of d(p_1..p_7)/d(u, v, z) (S' smooth); (2) the four forms l_i = dv_i|T S'
# are pairwise independent (tangent cone = cone over a smooth (2,2) curve in P^3: simple
# elliptic singularity of degree 4, log canonical).
from mpmath import mp, mpf, matrix, binomial, polyroots
mp.dps = 50
for c in (1, -1):
    # double roots of T9 + c: for c = 1: 1/2 and roots of 8x^3 - 6x - 1; simple root -1
    if c == 1:
        dbl = [mpf(1)/2] + [r.real for r in polyroots([8, 0, -6, -1])]; simp = mpf(-1)
    else:
        dbl = [-mpf(1)/2] + [r.real for r in polyroots([8, 0, -6, 1])]; simp = mpf(1)
    # variables order: u1..u4, v1..v4, z ; at the point u_i = 2 b_i, v_i = 0, z = simp
    J = matrix(7, 9)
    for k in range(1, 8):
        for i, b in enumerate(dbl):
            J[k-1, i] = k * b**(k-1)                       # d/du_i of 2 (u/2)^k = k (u/2)^(k-1)
            J[k-1, 4+i] = (k*(k-1)/mpf(4)) * b**(k-2) if k >= 2 else 0   # d/dv_i: 2 C(k,2)(u/2)^(k-2)/4
        J[k-1, 8] = k * simp**(k-1)
    U, S, V = mp.svd_r(J, full_matrices=True)
    print('c = %d: singular values of J (7x9):' % c, [mp.nstr(s, 5) for s in S])
    # kernel: last two rows of V
    K = [V[7, :], V[8, :]]
    ell = [(K[0][4+i], K[1][4+i]) for i in range(4)]
    minors = []
    for i in range(4):
        for j in range(i+1, 4):
            minors.append(ell[i][0]*ell[j][1] - ell[i][1]*ell[j][0])
    print('   |l_i| =', [mp.nstr(mp.sqrt(a*a + b*b), 5) for a, b in ell])
    print('   pairwise 2x2 minors of (l_1..l_4):', [mp.nstr(m, 5) for m in minors])
