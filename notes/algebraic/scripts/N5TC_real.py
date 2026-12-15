"""N5TC_real.py -- real-type solutions and goodness for the twisted-cubic mechanism
(notes/algebraic/Nonic-five-twisted-cubic.md).

K (x) R = R^5 x C^2.  Coordinates: 5 real places, then two conjugate pairs (6,7), (8,9).
A real-type element v has v_1..v_5 real, v_7 = conj(v_6), v_9 = conj(v_8).  T(v) is real.

For random real-type g, solve the twisted-cubic system for real-type t (8 real equations in a
real projective 8-space) by damped Newton from random starts, then for each solution build
   V4 = h <1,g,g^2,g^3>,  M = h q(g) <1,g>,  h = 1/t,
the real roots u of the binary cubic 81 T(u^3) = T(u)^3 on V4/M, N = <u - T(u)/9, M>,
and test goodness:  p2|N indefinite (real conic) and p4 changes sign on the real conic.
Backend: numpy double precision.  [numerical]
"""
import sys
import numpy as np

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
NTRIAL = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
n = 9


def to_c(x):
    """real 9-vector -> real-type complex 9-vector"""
    v = np.zeros(n, dtype=complex)
    v[:5] = x[:5]
    v[5] = x[5] + 1j * x[6]
    v[6] = x[5] - 1j * x[6]
    v[7] = x[7] + 1j * x[8]
    v[8] = x[7] - 1j * x[8]
    return v


def to_r(v):
    return np.array([v[0].real, v[1].real, v[2].real, v[3].real, v[4].real,
                     v[5].real, v[5].imag, v[7].real, v[7].imag])


T = lambda v: np.sum(v).real


def system(g):
    fp = np.array([np.prod([g[i] - g[j] for j in range(n) if j != i]) for i in range(n)])
    c = 1 / fp
    A = [c * g**k for k in range(2)]
    B = [c**2 * g**k for k in range(6)]
    sc = [1 / np.max(np.abs(a)) for a in A] + [1 / np.max(np.abs(b)) for b in B]

    def F(x, patch):
        t = to_c(x)
        e = [np.sum(a * t**2).real for a in A] + [np.sum(b * t**3).real for b in B]
        e = [s * v for s, v in zip(sc, e)]
        e.append(patch @ x - 1)
        return np.array(e)

    def J(x, patch, eps=1e-7):
        f0 = F(x, patch)
        Jm = np.zeros((9, 9))
        for k in range(9):
            dx = np.zeros(9)
            dx[k] = eps
            Jm[:, k] = (F(x + dx, patch) - F(x - dx, patch)) / (2 * eps)
        return Jm
    return F, J, fp


def solve_real(g):
    F, J, fp = system(g)
    sols = []
    for trial in range(NTRIAL):
        patch = rng.normal(size=9)
        x = rng.normal(size=9)
        x = x / (patch @ x)
        ok = False
        for it in range(80):
            f = F(x, patch)
            if np.linalg.norm(f) < 1e-13:
                ok = True
                break
            try:
                d = np.linalg.solve(J(x, patch), -f)
            except np.linalg.LinAlgError:
                break
            lam = 1.0
            while lam > 1e-5:
                xn = x + lam * d
                if np.linalg.norm(F(xn, patch)) < np.linalg.norm(f):
                    break
                lam /= 2
            x = xn
        if not ok:
            continue
        t = to_c(x)
        if np.min(np.abs(t)) < 1e-7 * np.max(np.abs(t)):
            continue
        if np.linalg.cond(J(x, patch)) > 1e9:
            continue
        # projective normalisation: unit norm, first coordinate positive
        x = x / np.linalg.norm(x)
        x = x * np.sign(x[0])
        if any(np.linalg.norm(x - y) < 1e-6 for y in sols):
            continue
        sols.append(x)
    return sols, fp


def goodness(g, x):
    t = to_c(x)
    h = 1 / t
    V4 = [h * g**j for j in range(4)]
    M = [h * t**3 * h**0 / 1 for _ in range(1)]  # placeholder, replaced below
    fp = np.array([np.prod([g[i] - g[j] for j in range(n) if j != i]) for i in range(n)])
    qv = t**3 / fp
    M = [h * qv, h * qv * g]
    # real-type checks
    chk = max(abs(T(m)) for m in M) / np.max(np.abs(M[0]))
    # complement R inside V4 (real-type basis vectors h g^j are real-type)
    R = []
    for v in V4:
        if np.linalg.matrix_rank(np.array([to_r(w) for w in M + R + [v]]), tol=1e-9) == 3 + len(R):
            R.append(v)
        if len(R) == 2:
            break
    cub = lambda a, b: 81 * T((a * R[0] + b * R[1])**3) - T(a * R[0] + b * R[1])**3
    Amat = np.array([[a**3, a**2 * b, a * b**2, b**3] for a, b in [(1, 0), (0, 1), (1, 1), (1, -1)]], dtype=float)
    co = np.linalg.solve(Amat, np.array([cub(a, b) for a, b in [(1, 0), (0, 1), (1, 1), (1, -1)]]))
    out = []
    for lam in np.roots(co):
        if abs(lam.imag) > 1e-9 * (1 + abs(lam)):
            continue
        u = lam.real * R[0] + R[1]
        w0 = u - T(u) / 9
        N = [w0, M[0], M[1]]
        G2 = np.array([[T(a * b) for b in N] for a in N])
        ev = np.linalg.eigvalsh(G2)
        sig = (int(np.sum(ev > 1e-12 * np.max(np.abs(ev)))), int(np.sum(ev < -1e-12 * np.max(np.abs(ev)))))
        if min(sig) == 0:
            out.append((sig, None))
            continue
        # parametrise the real conic: diagonalise p2|N, Q = diag(e) in eigenbasis
        e, U = np.linalg.eigh(G2)
        pos = [i for i in range(3) if e[i] > 0]
        neg = [i for i in range(3) if e[i] < 0]
        vals = []
        for th in np.linspace(0, 2 * np.pi, 2001)[:-1]:
            coef = np.zeros(3)
            if len(pos) == 2:
                coef[pos[0]] = np.cos(th) / np.sqrt(e[pos[0]])
                coef[pos[1]] = np.sin(th) / np.sqrt(e[pos[1]])
                coef[neg[0]] = 1 / np.sqrt(-e[neg[0]])
            else:
                coef[neg[0]] = np.cos(th) / np.sqrt(-e[neg[0]])
                coef[neg[1]] = np.sin(th) / np.sqrt(-e[neg[1]])
                coef[pos[0]] = 1 / np.sqrt(e[pos[0]])
            s = U @ coef
            w = s[0] * N[0] + s[1] * N[1] + s[2] * N[2]
            vals.append((T(w**2), T(w**3), T(w**4) / np.sum(np.abs(w)**4)))
        vals = np.array(vals)
        out.append((sig, (np.max(np.abs(vals[:, 0])), np.max(np.abs(vals[:, 1])), vals[:, 2].min(), vals[:, 2].max())))
    return chk, out


if __name__ == "__main__":
    for rep in range(int(sys.argv[3]) if len(sys.argv) > 3 else 3):
        x = rng.normal(size=9)
        g = to_c(x)
        sols, fp = solve_real(g)
        print(f"g #{rep}: real-type nondegenerate solutions found: {len(sols)}")
        ngood = 0
        for xs in sols:
            chk, out = goodness(g, xs)
            for sig, v in out:
                if v is None:
                    print(f"   T(M)={chk:.1e}  conic signature {sig}: definite, no real conic")
                else:
                    good = v[2] < 0 < v[3]
                    ngood += good
                    print(f"   T(M)={chk:.1e}  sig {sig}  |p2|,|p3| on conic {v[0]:.1e},{v[1]:.1e}  "
                          f"p4/|w|^4 in [{v[2]:.3e}, {v[3]:.3e}]  {'GOOD' if good else ''}")
        print(f"   good (p4 sign change on real conic): {ngood}")
