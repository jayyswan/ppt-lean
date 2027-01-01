"""n = 2 main component (s*^2 not in K(X*)): Wall-Rational-Kernels-Partners.md §10, 2027-01-01, Claude.

Takes the real solution of the §5 sibling system (beta = (5,7), F = X^2-6X+7, b = (2,3), h1 = k1 = 1),
refines it to high precision [numerical], and checks:
  (i)   s = t(P + Q omega) with Q != 0, so s*^2 is not in K(X*)  (K = field of the settings);
  (ii)  the twisted decomposition of §10: over K1 = K0(omega) every gamma_j lies in K1 * rho_1, i.e.
        gamma_j / rho_1 = A_j/... in K1  -- equivalently (s^2+beta_j)(X+2) is a square in K1 (per-term witness in K1);
  (iii) both Z-terms enter the single component (no further split): the crossing is not a union of
        single-term (ellipse) crossings, tested by checking W(s*) - h_i V_{b_i}(t*) != 0 for every sub-sum;
  (iv)  algdep of the settings h2, k, a^2, e^2 to bound the degree of the settings field K over Q.
"""
import numpy as np
import mpmath as mp
import cypari2
import runpy, io, contextlib, sys

rng = np.random.default_rng(7)
B1, B2, BE1, BE2 = 2, 3, 5, 7


def make_F(lib, r2, sqrt):
    XR = [3 + r2, 3 - r2]

    def zpoints(h2):
        pts = []
        for X in XR:
            t = sqrt(X)
            q1, q2 = 1 / sqrt(X + B1), 1 / sqrt(X + B2)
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
        return out
    return F, XR


Fn, _ = make_F(np, np.sqrt(2.0), np.sqrt)


def newton_np(v):
    for _ in range(80):
        f0 = np.array(Fn(v))
        J = np.empty((16, 16), dtype=complex)
        for j in range(16):
            dv = np.zeros(16, dtype=complex); dv[j] = 1e-7
            J[:, j] = (np.array(Fn(v + dv)) - np.array(Fn(v - dv))) / 2e-7
        try:
            d = np.linalg.solve(J, -f0)
        except np.linalg.LinAlgError:
            return None
        v = v + d
        if np.linalg.norm(d) < 1e-13 or np.linalg.norm(v) > 1e6:
            break
    return v if np.linalg.norm(Fn(v)) < 1e-10 else None


sol = None
for trial in range(6000):
    v = newton_np(rng.normal(size=16) + 1j * rng.normal(size=16))
    if v is None:
        continue
    if min(abs(v[:4])) < 1e-6:
        continue
    if np.max(np.abs(v.imag)) < 1e-8:
        sol = v.real
        break
print("real solution found at trial", trial)

DPS = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
mp.mp.dps = DPS + 30
Fm, XR = make_F(mp, mp.sqrt(2), mp.sqrt)
v = mp.matrix([mp.mpf(x) for x in sol])
for it in range(40):
    f0 = mp.matrix(Fm(v))
    h = mp.mpf(10) ** (-(mp.mp.dps // 2))
    J = mp.matrix(16, 16)
    for j in range(16):
        dv = mp.matrix(16, 1); dv[j] = h
        col = (mp.matrix(Fm(v + dv)) - mp.matrix(Fm(v - dv))) / (2 * h)
        for i in range(16):
            J[i, j] = col[i]
    d = mp.lu_solve(J, -f0)
    v = v + d
    if mp.norm(d) < mp.mpf(10) ** (-DPS):
        break
print("Newton iterations:", it + 1, " residual:", mp.nstr(mp.norm(mp.matrix(Fm(v))), 5))
h2, a, e, k = v[0], v[1], v[2], v[3]
print("h2, k, a, e =", [mp.nstr(x, 20) for x in (h2, k, a, e)])

# (i) P, Q from the two sibling points over the root X* = 3+sqrt2 (eps = +1, -1): s = t(P +- Q omega)
X = XR[0]; t = mp.sqrt(X); q1, q2 = 1 / mp.sqrt(X + B1), 1 / mp.sqrt(X + B2); om = q1 * q2
s_plus, s_minus = v[4], v[7]
Pv = (s_plus + s_minus) / (2 * t); Qv = (s_plus - s_minus) / (2 * t * om)
print("(i) at X*=3+sqrt2: P(X*) =", mp.nstr(Pv, 15), " Q(X*) =", mp.nstr(Qv, 15), " -> Q != 0, s*^2 not in K(X*)")

# (ii) gamma_j = 1/w_j at eps=+1 and eps=-1:  gamma = A rho1 + B rho2  (A,B in K0), flip rho2 sign
for j, BE in ((0, BE1), (1, BE2)):
    gp, gm = 1 / v[5 + j], 1 / v[8 + j]
    Aj = (gp + gm) / (2 * q1); Bj = (gp - gm) / (2 * q2)
    # check (s^2 + beta)(X+2) = (A + B (X+2) omega)^2  in K1 (real embedding, omega = rho1 rho2)
    lhs = (s_plus**2 + BE) * (X + B1); rhs = (Aj + Bj * (X + B1) * om)**2
    print(f"(ii) term {j+1}: A={mp.nstr(Aj, 12)}, B={mp.nstr(Bj, 12)};"
          f" (s^2+beta)(X+2) - (A+B(X+2)omega)^2 = {mp.nstr(lhs - rhs, 3)}")

# (iii) no single-term split: compare W(s*) with each single Z-term
gs = [1 / v[5], 1 / v[6]]
Wx = a * s_plus * (1 / gs[0] * 0 + v[5] + k * v[6]); Wy = -e * (BE1 * v[5] + k * BE2 * v[6])
Z1 = (t * q1, -B1 * q1); Z2 = (h2 * t * q2, -h2 * B2 * q2)
print("(iii) |W(s*) - Z(t*)| =", mp.nstr(mp.sqrt((Wx - Z1[0] - Z2[0])**2 + (Wy - Z1[1] - Z2[1])**2), 3),
      "; |W - Z_1| =", mp.nstr(mp.sqrt((Wx - Z1[0])**2 + (Wy - Z1[1])**2), 6),
      "; |W - Z_2| =", mp.nstr(mp.sqrt((Wx - Z2[0])**2 + (Wy - Z2[1])**2), 6),
      "; W-terms separately:", [mp.nstr(x, 6) for x in (a * s_plus * v[5], a * s_plus * k * v[6])])

# (iv) algdep
pari = cypari2.Pari(); pari.allocatemem(2 * 10**9)
pari.set_real_precision(DPS)
for name, val in (("h2", h2), ("k", k), ("a^2", a * a), ("e^2", e * e)):
    x = pari(mp.nstr(val, DPS))
    found = None
    for deg in (2, 4, 8, 12, 16, 20, 24, 32, 40, 48):
        p = pari.algdep(x, deg)
        # accept if residual tiny and coefficients much shorter than the precision
        if abs(pari.subst(p, 'x', x)) < pari(10) ** (-(DPS - 50)) and len(str(p)) < DPS * deg / 6:
            found = p
            break
    if found is None:
        print(f"(iv) {name}: no algebraic relation of degree <= 48 found at {DPS} digits")
    else:
        fac = pari.factor(found)
        print(f"(iv) {name}: algdep degree {pari.poldegree(found)}, factors {fac}")
