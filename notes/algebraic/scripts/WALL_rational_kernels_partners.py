"""Partner fibre for n=2 (Wall-Rational-Kernels-Partners.md, 2027-01-01, Claude).

[numerical] Complex solutions of the sibling system for the symmetric two-term partner
    W(s) = diag(a,e) (V_{beta1}(s) + k V_{beta2}(s)),   Z(t) = V_2(t) + h2 V_3(t),
with beta1, beta2 frozen at rational values, input F = X^2 - 6X + 7 (roots 3 +- sqrt 2).
Unknowns h2, a, e, k and, per representative sibling point, (s, w1, w2) with
w_j^2 (s^2 + beta_j) = 1.  16 polynomial equations in 16 unknowns.
We collect the nondegenerate solutions, then recognise the monic polynomial whose
roots are the values of h2 (and of k), to see over which field the partner settings live.

Run: python3 notes/algebraic/scripts/WALL_rational_kernels_partners.py
"""
import numpy as np
import mpmath as mp

rng = np.random.default_rng(7)
B1, B2 = 2.0, 3.0
BE1, BE2 = 5.0, 7.0          # frozen partner shifts (rational)
r2 = np.sqrt(2.0)
XR = [3 + r2, 3 - r2]


def zpoints(h2):
    pts = []
    for X in XR:
        t = np.sqrt(X)
        q1, q2 = 1 / np.sqrt(X + B1), 1 / np.sqrt(X + B2)
        for eps in (1, -1):
            pts.append((t * (q1 + h2 * eps * q2), -(B1 * q1 + h2 * B2 * eps * q2)))
    return pts


def F(v):
    h2, a, e, k = v[:4]
    out = []
    for idx, (px, py) in enumerate(zpoints(h2)):
        s, w1, w2 = v[4 + 3 * idx: 7 + 3 * idx]
        out += [w1 * w1 * (s * s + BE1) - 1, w2 * w2 * (s * s + BE2) - 1,
                a * s * (w1 + k * w2) - px, -e * (BE1 * w1 + k * BE2 * w2) - py]
    return np.array(out)


def jac(v, hstep=1e-7):
    f0 = F(v)
    J = np.empty((16, 16), dtype=complex)
    for j in range(16):
        dv = np.zeros(16, dtype=complex)
        dv[j] = hstep
        J[:, j] = (F(v + dv) - F(v - dv)) / (2 * hstep)
    return J, f0


def newton(v, iters=80):
    for _ in range(iters):
        J, f0 = jac(v)
        try:
            dv = np.linalg.solve(J, -f0)
        except np.linalg.LinAlgError:
            return None
        v = v + dv
        if np.linalg.norm(dv) < 1e-13:
            break
        if np.linalg.norm(v) > 1e6:
            return None
    if np.linalg.norm(F(v)) < 1e-10:
        return v
    return None


sols = []
for trial in range(6000):
    v0 = rng.normal(size=16) + 1j * rng.normal(size=16)
    v = newton(v0)
    if v is None:
        continue
    h2, a, e, k = v[:4]
    if min(abs(h2), abs(a), abs(e), abs(k)) < 1e-6:
        continue
    key = tuple(np.round([h2.real, h2.imag, k.real, k.imag, (a * a).real, (e * e).real], 6))
    if all(np.max(np.abs(np.array(key) - np.array(s0))) > 1e-5 for s0 in sols):
        sols.append(key)
print("distinct nondegenerate (h2, k, a^2, e^2) found:", len(sols))
h2vals = sorted({(round(s[0], 6), round(s[1], 6)) for s in sols})
kvals = sorted({(round(s[2], 6), round(s[3], 6)) for s in sols})
print("distinct h2 values:", len(h2vals), " distinct k values:", len(kvals))
nreal = sum(1 for s in sols if abs(s[1]) < 1e-8 and abs(s[3]) < 1e-8)
print("solutions with h2, k real:", nreal)
# polynomial with the h2 values as roots; are its coefficients rational or in Q(sqrt 2)?
hs = [complex(x, y) for x, y in h2vals]
coeffs = np.poly(hs)
print("deg of h2-polynomial:", len(hs))
print("coefficients (real parts, imag max %.1e):" % np.max(np.abs(coeffs.imag)))
mp.mp.dps = 15
for c in coeffs.real:
    print("   ", mp.nstr(c, 12), " identify:", mp.identify(c, ['sqrt(2)']))
