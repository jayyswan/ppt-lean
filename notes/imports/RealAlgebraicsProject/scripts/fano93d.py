"""Session 93: are the complex lines of V_4 (degree 10) of Laurent type, and what is the dimension of the family?
(1) Laurent test: with t = a'/b' (coordinatewise, generic basis), fit b'*Q(t) = L(t) (Q quadratic, L linear):
    smallest singular value of the 10 x 5 system ~ 0 means Laurent type.
(2) Dimension test: from a solution, step eps along each of the 3 null vectors of the Jacobian, then Newton with the
    component along that vector frozen; report residual and retained displacement (both small residual and
    displacement ~ eps for all 3 directions => the family is 3-dimensional at that point).
usage: python3 fano93d.py <seed> <starts>"""
import sys, numpy as np
src = open('fano93.py').read().split("\nfound = 0")[0]
exec(src)
for st in range(starts):
    z = rng.normal(size=16) + 1j * rng.normal(size=16)
    for it in range(200):
        f = F(z)
        if not np.all(np.isfinite(f)) or np.linalg.norm(f) < 1e-13: break
        z = z + np.linalg.lstsq(jac(z), -f, rcond=None)[0]
    f = F(z)
    if not np.all(np.isfinite(f)) or np.linalg.norm(f) > 1e-10: continue
    a, b = unpack(z)
    a2, b2 = a - 0.7 * b, b + 0.3 * a
    t = a2 / b2
    M = np.stack([b2 * t**2, b2 * t, b2, -t, -np.ones(n)], 1)
    svL = np.linalg.svd(M / np.linalg.norm(M, axis=0), compute_uv=False)
    J = jac(z); U, S, Vh = np.linalg.svd(J); null = Vh[13:].conj()
    res = []
    for v in null:
        eps = 1e-3
        w = z + eps * v
        for it in range(60):
            f = F(w)
            if np.linalg.norm(f) < 1e-13: break
            Jw = jac(w)
            # freeze the component along v: add the row v^H as an extra equation
            A = np.vstack([Jw, v.conj()[None, :]])
            rhs = np.concatenate([-f, [0]])
            w = w + np.linalg.lstsq(A, rhs, rcond=None)[0]
        res.append((np.linalg.norm(F(w)), abs(v.conj() @ (w - z))))
    print(f"start {st}: Laurent fit sv_min/sv_max = {svL[-1]/svL[0]:.1e}; jac sv[12], sv[13] = {S[12]:.1e}, {S[13]:.1e}; "
          f"null-step tests (residual, displacement): " + ", ".join(f"({r:.0e},{d:.0e})" for r, d in res))
