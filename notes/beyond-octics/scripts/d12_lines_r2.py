"""Real lines on V(p1,p3,p5) in degree 12, signature (2 real, 5 pairs).

Note: notes/beyond-octics/D12-two-real.md, section 2.
Tag: [numerical] (double precision least squares, then a rank check).

K_R = R^2 x C^5, coordinates of v: (a1, a2, z1..z5).  T(v^k) = a1^k + a2^k + 2 sum Re z_j^k.
A line <y,z> lies in V(p1,p3,p5) iff T(y^a z^b) = 0 for all a+b in {1,3,5} (12 equations
on 24 unknowns, GL2 gauge of dimension 4, expected family dimension 8).

For each line found we record
  * odd_resid : max |T(y^a z^b)| over a+b in {7,9,11}.  Zero means the line lies in
                V(all odd power sums), i.e. in an anti-invariant space Z_tau (section 2.1);
  * rank      : rank of the Jacobian of the 12 equations at the line (12 = smooth point
                of the expected dimension 8);
  * minsep    : the smallest distance between two coordinates of a random point of the line
                (positive means the point has 12 distinct coordinates: no forced symmetry).
"""
import numpy as np
from scipy.optimize import least_squares

R, S = 2, 5
rng = np.random.default_rng(20261230)


def coords(v):
    return np.concatenate([v[:R].astype(complex), v[R::2] + 1j * v[R + 1::2]])


def T(c):
    return c[:R].real.sum() + 2 * c[R:].real.sum()


DEG = [(a, d - a) for d in (1, 3, 5) for a in range(d + 1)]
DEG_HI = [(a, d - a) for d in (7, 9, 11) for a in range(d + 1)]


def eqs(x, degs=DEG):
    y, z = coords(x[:12]), coords(x[12:])
    return np.array([T(y ** a * z ** b) for a, b in degs])


def fun(x):
    return np.concatenate([eqs(x), [x[:12] @ x[:12] - 1, x[12:] @ x[12:] - 1, x[:12] @ x[12:]]])


def jac_rank(x, h=1e-7):
    J = np.array([(eqs(x + h * e) - eqs(x - h * e)) / (2 * h) for e in np.eye(24)]).T
    sv = np.linalg.svd(J, compute_uv=False)
    return int((sv > 1e-6 * sv[0]).sum()), sv


def run(trials=400):
    out = []
    for t in range(trials):
        x0 = rng.normal(size=24)
        sol = least_squares(fun, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        x = sol.x
        res = np.abs(fun(x)).max()
        if res > 1e-10:
            out.append(("fail", res))
            continue
        # normalise the size of the higher traces by the size of the coordinates
        odd = np.abs(eqs(x, DEG_HI)).max()
        rk, sv = jac_rank(x)
        lam = rng.normal(size=2)
        c = coords(lam[0] * x[:12] + lam[1] * x[12:])
        allc = np.concatenate([c[:R], c[R:], np.conj(c[R:])])
        d = np.abs(allc[:, None] - allc[None, :]) + np.eye(12) * 9
        out.append(("ok", res, odd, rk, d.min()))
    return out


if __name__ == "__main__":
    out = run()
    ok = [o for o in out if o[0] == "ok"]
    print(f"signature (r,s)=({R},{S}); trials {len(out)}, converged {len(ok)}")
    zt = [o for o in ok if o[2] < 1e-8]
    nz = [o for o in ok if o[2] >= 1e-8]
    print(f"  lines inside V(all odd) (Z_tau type): {len(zt)}")
    print(f"  other lines: {len(nz)}")
    for name, grp in (("Z_tau", zt), ("other", nz)):
        if grp:
            rks = sorted(set(o[3] for o in grp))
            print(f"  {name}: Jacobian ranks {rks}; odd-trace residual range "
                  f"{min(o[2] for o in grp):.2e}..{max(o[2] for o in grp):.2e}; "
                  f"min coordinate separation range {min(o[4] for o in grp):.2e}..{max(o[4] for o in grp):.2e}")
