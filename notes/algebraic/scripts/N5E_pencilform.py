"""N5E_pencilform.py -- check the v-first form of the Eckardt condition.
For an Eckardt point v of S_{x,L}: on U_v = {w in W_x : B_x(v,w) = T(v^2 w) = 0}/<v> (dim 4) the
pencil <B_x, Q_v>, Q_v(w) = T(v w^2), contains a common isotropic 2-plane (= Pi/<v>, Pi the
tangent plane), so its base quartic curve contains a line and det(B_x + t Q_v) has two double
roots.  Control: a random isotropic v with T(v^3) = 0 (no Eckardt).  [numerical]"""
import numpy as np
import N5E_real as R
from N5E_target import x, emb, Bx
from N5E_core import pack, _pieces

E = np.array([emb(np.eye(9)[i]) for i in range(9)])          # real basis, embedding rows
lin = np.array([[np.sum(e).real, np.sum(x * x * e).real] for e in E])
Wx = np.linalg.svd(lin.T)[2][2:]                               # 7 x 9 real coefficient rows

def to_emb(c):
    return c @ E

def disc_roots(v):
    # w = c @ Wx coefficients; conditions B_x(v,w)=0, T(v^2 w)=0
    WxE = Wx @ E                                               # 7 embedding vectors
    cond = np.array([[Bx(v, w).real, np.sum(v * v * w).real] for w in WxE])
    ker = np.linalg.svd(cond.T)[2][2:]                         # 5 x 7
    Ub = ker @ WxE                                             # 5 embedding vectors, contains v
    # remove v: coordinates of v in Ub, then take a complement
    cv = np.linalg.lstsq(Ub.T, v, rcond=None)[0].real
    comp = np.linalg.svd(cv[None])[2][1:]                      # 4 x 5, orthogonal to cv
    U4 = comp @ Ub
    Bm = np.array([[Bx(a, b).real for b in U4] for a in U4])
    Qm = np.array([[np.sum(v * a * b).real for b in U4] for a in U4])
    ts = np.linspace(-2, 2, 5)
    poly = np.polyfit(ts, [np.linalg.det(Bm + t * Qm) for t in ts], 4)
    return np.roots(poly)

for z in [z for z in R.S if abs(z[5].imag) < 1e-8][:4]:
    s = z[5].real
    V = pack(R.B0, R.B1, np.ones(9), np.zeros(9))[None]
    *_, pi, Bj, P = _pieces(z[None], V, R.G, 9)
    p = pi[0] / pi[0][np.argmax(np.abs(pi[0]))]
    v = (R.B0 + s * R.B1) @ p.real
    rts = disc_roots(v)
    print(f"s={s:+.5f}  roots of det(B+tQ):", np.sort_complex(np.round(rts, 6)))
# control: random isotropic v in W_x with T(v^3) = 0 -- take a point on the certificate line
v = R.B0[:, 1] + 0.37 * R.B0[:, 2]
print("control (point on the certificate line, not Eckardt):", np.sort_complex(np.round(disc_roots(v), 6)))
