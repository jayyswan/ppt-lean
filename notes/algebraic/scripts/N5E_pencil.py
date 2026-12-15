"""N5E_pencil.py -- calibration: Eckardt count on a generic pencil f0 + s f1 in P^19.
Each f_i is a sum of five weighted cubes of random linear forms. Expect deg(Eckardt divisor)."""
import sys
import numpy as np
from N5E_core import *
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
rng = np.random.default_rng(seed)
n = 10
G = rc(rng, 4, 4)
mask = {'B1': np.zeros((n, 4), bool), 'w0': np.arange(n) < 5, 'w1': np.arange(n) >= 5}
z0, V = start_pair(mask, rng, n, G)
# Jacobian check
Z = 0.5 * rc(rng, 3, 6); VV = np.broadcast_to(V, (3, len(V)))
Jm = J(Z, VV, G, n); e = 1e-6
num = np.stack([(F(Z + e * np.eye(6)[k], VV, G, n) - F(Z - e * np.eye(6)[k], VV, G, n)) / (2 * e)
                for k in range(6)], axis=2)
print("jacobian rel err", np.max(np.abs(Jm - num)) / np.max(np.abs(Jm)))
dV = rc(rng, len(V))
numV = (F(Z, VV + e * dV, G, n) - F(Z, VV - e * dV, G, n)) / (2 * e)
print("param-derivative rel err", np.max(np.abs(FV(Z, VV, dV, G, n) - numV)) / np.max(np.abs(numV)))
S = monodromy_solve(z0, V, G, n, rng, mask, stable=int(sys.argv[2]) if len(sys.argv) > 2 else 5)
print("pencil Eckardt count (monodromy, lower bound):", len(S))
print("distinct s values:", len(np.unique(np.round(S[:, 5], 6))))
