#!/usr/bin/env python3
"""[exact mod p] Check of the two restriction claims in Wall-Canonical-Forms.md §9 on the divisor Z = {w_vu = 0}:
  (F1)  P_{D(G)}|_Z = +- A * w_{q,R1} w_{p,R2} * P_G,  A = prod_{i old, i not in {q,p,s}} w_{iu} * w_{v,R3} * prod_{old helpers l} w_{vl};
  (F2)  P_{G''}|_Z = 0 for the swapped graph G''.
Points of Z over F_p: old coordinates as in WALL_canonical_map_rank_modp.point, then z_u with every Y_i + z_u and z_j - z_u a square,
Y_v = -z_u, w_vu = 0."""
import random, sys
sys.path.insert(0, '.')
from WALL_canonical_map_rank_modp import point, sqrt_mod, p as P
from WALL_canonical_map_rank_det import inv_det
from WALL_C2_anchor_induction import base_family, Dmove, swap_rows, R1, R2, R3

def form_value(n, m, r0, G, W):
    S = set((i, j) for i in range(n) for j in range(m)) - set(G)
    k = m - r0
    R = [[i for i in range(n) if (i, r0 + a) in S] for a in range(k)]
    M = [[1] * k for _ in range(k)]
    for a in range(k):
        for l in range(k):
            for i in R[a]: M[a][l] = M[a][l] * W[i][r0 + l] % P
    det, _ = inv_det(M)
    rat = 1
    for (i, j) in S:
        if j < r0: rat = rat * W[i][j] % P
    return rat * det % P

if __name__ == "__main__":
  rng = random.Random(31)
  fam, rich, anc, w = base_family()
  n, m = 6, 4; pp, q, s, s2 = anc
  ok1 = ok2 = tot = 0
  for G in rng.sample(fam, 20) + [rich]:
      Y, z, W = point(n, m, rng)
      while True:
          zu = rng.randrange(1, P)
          cu = [sqrt_mod(Y[i] + zu) for i in range(n)]; cv = [sqrt_mod(z[j] - zu) for j in range(m)]
          if all(cu) and all(x is not None for x in cv) and all(cv[j] for j in range(1, m)): break
      W2 = [W[i][:] + [cu[i]] for i in range(n)] + [cv + [0]]   # row v = n, column u = m, w_vu = 0
      Dg = Dmove(n, m, G, q, pp, s)
      lhs = form_value(n + 1, m + 1, 3, Dg, W2)
      A = W2[n][R3]
      for i in range(n):
          if i not in (q, pp, s): A = A * W2[i][m] % P
      for l in range(3, m): A = A * W2[n][l] % P
      rhs = A * W[q][R1] % P * W[pp][R2] % P * form_value(n, m, 3, G, W) % P
      tot += 1; ok1 += lhs in (rhs, (-rhs) % P) and lhs != 0
      Gpp = swap_rows(Dmove(n, m, rich, q, pp, s), n, w)
      ok2 += form_value(n + 1, m + 1, 3, Gpp, W2) == 0
  print(f"(F1) factorization holds and is nonzero: {ok1}/{tot};  (F2) P_G'' vanishes on Z: {ok2}/{tot}")
