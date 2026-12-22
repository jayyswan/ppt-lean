"""Small numerical helpers.  Path trackers stay with their scripts: their step and acceptance
rules differ, and changing them can change solution counts."""
import numpy as np


def fd_jacobian(f, z, h=1e-7):
    """Forward-difference Jacobian of f at the complex vector z."""
    f0 = f(z)
    J = np.zeros((len(f0), len(z)), complex)
    for k in range(len(z)):
        e = np.zeros(len(z), complex)
        e[k] = h
        J[:, k] = (f(z + e) - f0) / h
    return J


def elementary_symmetric(vals, k):
    """e_k(vals), for any number type; 0 outside 0 <= k <= len(vals)."""
    if not 0 <= k <= len(vals):
        return 0
    e = [1] + [0] * k
    for v in vals:
        for j in range(k, 0, -1):
            e[j] += e[j - 1] * v
    return e[k]
