r"""N5E_target.py -- the family S_{x,L(s)} of Nonic-five-cubic.md along a line of the spinor P^3.

x = x_* is the certificate's x (nonic_five_cubic.py `center`), A = R^5 x C^2 in the embedding
model C^9 (T = sum of coordinates).  W_x = {T(v) = T(x^2 v) = 0}, B_x(v, v') = T(x v v'),
r = 1/x - x spans the radical, L_* = <y, z, r, d>.

A line of the spinor P^3 through L_*: pick nn in L_* (not in <r>).  Every maximal isotropic L
of the same family with L /\ L_* >= <r, nn> lies in nn^perp; in U = nn^perp / <r, nn> (split,
dim 4) the L's are one ruling of a quadric surface:
     L(s) = <r, nn, a1 - s b2, a2 + s b1>,  B(a_i, b_j) = delta_ij, a_i, b_j isotropic,
with <a1, a2> = L_* mod <r, nn>.  s = 0 is L_*.  All data real for real nn.

target_family(coeffs) returns (B0, B1) in C^{9 x 4} for nn = coeffs . (y, z, d) (complex allowed;
the construction is a rational function of coeffs, so monodromy loops in coeffs are honest).
"""
import numpy as np
from fractions import Fraction

CENTER = """
0.1007689074121185358615821669 1.9489928292380072 1.0747035919272703
-1.077906079053776375570627658 -0.4336020747909216 2.858216841291999266525827760
0.8352966132092338240291685885 0.8353045713416517033286949853 -2.612703687712115432217859651
0.34119545075937113 0.5244976242045847 0.3658687295211861
-0.4154299853210679218876824339 0.2202044072360688314058521242 0.1178976612692909011247871750
0.7933860401027080228321012224 -0.6360657744693623208838720202 -0.453447890358974
0.3239282110687522 0.02108644043584573393098169369 -0.8884378997921744320593549917
0.8565392340698588 0.4180130977816991 -0.04198874302188476611365422123
0.2897814389154859577339742873 -0.3235757987601059348221591297 -0.08044830918584509659972515024
0.2499722390035271141142670236 -0.036737560462958424 0.7695559421574589
-0.2871957191886014 0.3229904024246685 -1.3117639957808533
0.1342826728674825615650785012 0.1695578164272276635683847709 0.1372927925576603004349214988
-0.1631660428436870545255924411
""".split()

c = np.array([float(Fraction(a)) for a in CENTER])


def emb(v9):
    """9 real coordinates (5 reals, re/im, re/im) -> C^9 embedding vector."""
    v9 = np.asarray(v9)
    return np.array([*v9[:5], v9[5] + 1j*v9[6], v9[5] - 1j*v9[6],
                     v9[7] + 1j*v9[8], v9[7] - 1j*v9[8]], dtype=complex)


x = emb(c[0:9]); y = emb(c[9:18]); z = emb(c[18:27]); d = emb(c[28:37])
r = 1/x - x
T = np.sum


def Bx(a, b):
    return T(x * a * b)


def isotropic_basis_checks():
    L = [y, z, r, d]
    gram = np.array([[Bx(a, b) for b in L] for a in L])
    lin = np.array([[T(a), T(x*x*a)] for a in L])
    return np.max(np.abs(gram)), np.max(np.abs(lin)), [T(a**3) for a in (y, z)]


# fixed generic auxiliary vectors in W_x (complexified), for the complement construction
_rng = np.random.default_rng(20261215)


def _project_Wx(v):
    """Project v into W_x along the fixed complement <1, x^2>-dual (any fixed choice works)."""
    # solve for alpha, beta with T(v - alpha*u1 - beta*u2) = T(x^2 (v - ...)) = 0
    u1, u2 = np.ones(9, complex), x**2
    M = np.array([[T(u1), T(u2)], [T(x*x*u1), T(x*x*u2)]])
    ab = np.linalg.solve(M, np.array([T(v), T(x*x*v)]))
    return v - ab[0]*u1 - ab[1]*u2


_g = [_project_Wx(emb(_rng.normal(size=9))) for _ in range(3)]   # g1, g2 complement seeds; g3 = m


def family_through(base, coef):
    """Lines of the spinor P^3 through L' = <r, base[0], base[1], base[2]> (maximal isotropic).
    nn = coef . base; complement a1, a2 = base[1], base[2]; the second point of the line is
    built from fixed seeds, so the result is a rational function of coef.  Returns B0, B1."""
    yb, a1, a2 = base
    nn = coef[0]*yb + coef[1]*a1 + coef[2]*a2
    if abs(coef[0]) < 1e-3:
        raise ValueError("chart: need coef[0] != 0")
    m = _g[2]
    cs = [g - Bx(nn, g) / Bx(nn, m) * m for g in _g[:2]]      # seeds forced into nn^perp
    P = np.array([[Bx(a, cj) for cj in cs] for a in (a1, a2)])
    Pinv = np.linalg.inv(P)
    b = [Pinv[0, j]*cs[0] + Pinv[1, j]*cs[1] for j in range(2)]     # B(a_i, b_j) = delta_ij
    Bb = np.array([[Bx(bi, bj) for bj in b] for bi in b])
    b = [b[j] - 0.5*(Bb[j, 0]*a1 + Bb[j, 1]*a2) for j in range(2)]
    B0 = np.stack([r, nn, a1, a2], axis=1)
    B1 = np.stack([0*r, 0*r, -b[1], b[0]], axis=1)
    return B0, B1


def target_family(coef):
    """Lines through the certificate's L_* = <r, y, z, d>. coef: 3 complex numbers."""
    return family_through((y, z, d), coef)


def check_family(coef, svals=(0.3, -1.7, 2+1j)):
    B0, B1 = target_family(coef)
    out = []
    for s in svals:
        Ls = [B0[:, i] + s*B1[:, i] for i in range(4)]
        gram = np.array([[Bx(a, b) for b in Ls] for a in Ls])
        lin = np.array([[T(a), T(x*x*a)] for a in Ls])
        out.append((np.max(np.abs(gram)), np.max(np.abs(lin)), abs(np.linalg.svd(np.stack(Ls))[1][-1])))
    return out


if __name__ == "__main__":
    print("L_* checks (gram, linear, T(y^3), T(z^3)):", isotropic_basis_checks())
    print("T(x^k)-9:", [abs(T(x**k) - 9) for k in (1, 2, 3, -1)])
    for row in check_family(np.array([1.0, 0.0, 0.0])):
        print("family check (max gram, max linear, min sv):", row)
    for row in check_family(np.array([1.0, 0.3-0.2j, -0.7+0.5j])):
        print("complex coef check:", row)
