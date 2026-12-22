"""End-to-end validation of the chain
   Elliptic Shifts §2 (two rational shifts from one elliptic point)
   -> Nearby Poles Thm 1 (two-curve placement)
   -> explicit drawing (cubic Bezier base, ellipse offsets as affine-conjugated
      circle offsets, circle guard, isolated crossing, guard readout)
   -> recovery of the original root,
on degree-five inputs (n-3 = 2 forms, so the chain is complete in degree 5).

PLAN-wall §0 rule (b): this checks the chain, not the instance (degree 5 is
already in P by the octic rule). See Wall-Chain-Check.md.

Exact parts use SymPy (quotient-algebra identities, placement of
WALL_nearby_poles.py). Drawing parts are [numerical] (mpmath, 60 digits):
independent 2-D Newton search for crossings on a small slope window,
regularity of every guarded partial arc, the offset identity, and the readout.

The elliptic point is PLANTED: f = X*R1(X)^2 - (X+A)(X+B), so (X, X*R1) is a
K-point of y^2 = X(X+A)(X+B). ES §1 (existence on a given field via rank
parity) is not tested here.
Run: python3 WALL_chain_e2e.py   (Python 3, SymPy >= 1.12, mpmath)
"""
import itertools
import mpmath as mp
from sympy import (Matrix, Poly, QQ, Rational, expand, resultant, symbols,
                   sqrt as ssqrt, N as sN)
from WALL_nearby_poles import placement, column

mp.mp.dps = 60
X, Z = symbols("X Z")
t = symbols("t")          # same Symbol object name as WALL_nearby_poles.t


def px(e):
    return Poly(e, X, domain=QQ)


def elliptic_triple(f, A, B, y):
    """ES §2, formula (4), at U=(X,y): s=w_0, r_A=w_{-A}, r_B=w_{-B}."""
    x = px(X)
    inv = (y*2).invert(f)
    out = []
    for e, l, r in [(0, -A, -B), (-A, 0, -B), (-B, 0, -A)]:
        out.append((((x-e)**2 - px((e-l)*(e-r)))*inv).rem(f))
    s, ra, rb = out
    Y = (s*s).rem(f)
    assert (ra*ra).rem(f) == (Y+A).rem(f) and (rb*rb).rem(f) == (Y+B).rem(f)
    return s, ra, rb


def to_s_basis(f, s, elems):
    """Express X and the given elements as polynomials in s (power basis)."""
    n = f.degree()
    pw = [px(1)]
    for _ in range(n-1):
        pw.append((pw[-1]*s).rem(f))
    M = Matrix(n, n, lambda i, j: pw[j].nth(i))
    assert M.det() != 0, "s not primitive"
    Mi = M.inv()
    def conv(e):
        v = Mi*Matrix([e.nth(i) for i in range(n)])
        return sum(v[i]*t**i for i in range(n))
    fs = Poly(resultant(f.as_expr(), Z - s.as_expr(), X), Z, domain=QQ).monic()
    fs = Poly(fs.as_expr().subs(Z, t), t, domain=QQ)
    return fs, conv(px(X)), [conv(e) for e in elems]


# ---------- numerical drawing primitives ----------
def Zh(hp, h, T):
    """Point of the curve with support function h at slope T: (h', T h' - h)."""
    return mp.matrix([hp, T*hp - h])


class Support:
    """h(T) = sum_j a_j sig_j sqrt((T-p_j)^2+q2_j) + b1/(T-z) + b2/(T-z)^2 + R0 sqrt(1+T^2)."""
    def __init__(self, forms, a, z, b1, b2, R0=0):
        self.forms, self.a, self.z, self.b1, self.b2, self.R0 = forms, a, z, b1, b2, R0

    def derivs(self, T, upto=2):
        h = [mp.mpf(0)]*(upto+1)
        for (p, q2, sig), a in zip(self.forms, self.a):
            g = lambda u: a*sig*mp.sqrt((u-p)**2+q2)
            for k in range(upto+1):
                h[k] += mp.diff(g, T, k)
        z = self.z
        h[0] += self.b1/(T-z) + self.b2/(T-z)**2
        if upto >= 1:
            h[1] += -self.b1/(T-z)**2 - 2*self.b2/(T-z)**3
        if upto >= 2:
            h[2] += 2*self.b1/(T-z)**3 + 6*self.b2/(T-z)**4
        if self.R0:
            g = lambda u: self.R0*mp.sqrt(1+u*u)
            for k in range(upto+1):
                h[k] += mp.diff(g, T, k)
        return h

    def point(self, T):
        h = self.derivs(T, 1)
        return Zh(h[1], h[0], T)


def bezier_check(z, b1, b2, T):
    """NP §3: the pole part is the cubic Bezier X=-A r^2-2B r^3, Y=zX-2Ar-3Br^2, r=1/(T-z)."""
    r = 1/(T-z)
    Xb = -b1*r**2 - 2*b2*r**3
    Yb = z*Xb - 2*b1*r - 3*b2*r**2
    S = Support([], [], z, b1, b2)
    P = S.point(T)
    return max(abs(P[0]-Xb), abs(P[1]-Yb))


def offset_identity(S, form, a, T):
    """Adding a*sig*sqrt((T-p)^2+q^2) = conjugate a circle offset of distance a*sig
    by M=[[1,0],[p,q]] (NP §3).  Returns the discrepancy at slope T."""
    p, q2, sig = form
    q = mp.sqrt(q2)
    P = S.point(T)
    Minv = mp.matrix([[1, 0], [-p/q, 1/q]])
    M = mp.matrix([[1, 0], [p, q]])
    Q = Minv*P
    tau = (T - p)/q                       # slope of M^{-1}(curve) at this point
    Nn = mp.matrix([tau, -1])/mp.sqrt(1+tau*tau)
    off = M*(Q + a*sig*Nn)
    S2 = Support(S.forms+[form], list(S.a)+[a], S.z, S.b1, S.b2, S.R0)
    P2 = S2.point(T)
    return max(abs(off[0]-P2[0]), abs(off[1]-P2[1]))


def run(f, A, B, R1, label):
    print("="*72)
    print(label, " f =", f.as_expr(), " A,B =", A, B)
    assert f.is_irreducible and f.count_roots() == 5
    assert str(f.galois_group(by_name=True)[0]).endswith("S5")
    y = (px(X)*R1).rem(f)
    assert (y*y).rem(f) == (px(X)*px(X+A)*px(X+B)).rem(f)          # planted K-point
    s, ra, rb = elliptic_triple(f, A, B, y)
    fs, Xs, (ras, rbs) = to_s_basis(f, s, [ra, rb])
    assert fs.is_irreducible and fs.degree() == 5
    assert fs.count_roots() == 5                                    # s real at all 5
    print("  min poly of s:", fs.clear_denoms()[1].as_expr())
    forms_exact = [(0, A, ras), (0, B, rbs)]
    res = placement(fs, forms_exact)                                # NP Thm 1, exact
    assert not res["vertical"] and res["rank"] == 2
    lam, c, w, z = res["lam"], res["c"], res["w"], res["z"]
    # The crossing abscissa D_x = h1'(s) has s-coordinates (U d)[1:] = B^{-1} y != 0,
    # so D_x lies outside Q(lambda) and generates K(lambda) over Q(lambda) (K primitive):
    # s, hence x, is a rational function of D_x over Q(lambda); the guard readout is optional.
    assert not all(v == 0 for v in res["first"])
    print("  placement: w =", w, " z =", z, " c =", c, " lambda =", lam)
    d = [mp.mpf(str(sN(v, 80))) for v in res["first"]]
    e = [mp.mpf(str(sN(v, 80))) for v in res["second"]]
    bx, by = [mp.mpf(str(sN(v, 80))) for v in res["translation"]]
    lamn, cn = mp.mpf(str(sN(lam, 80))), mp.mpf(c)
    L = mp.matrix([[1, 0], [-lamn*cn, 1+lamn]])
    roots = sorted(mp.polyroots([mp.mpf(str(sN(cf, 80))) for cf in fs.all_coeffs()],
                                maxsteps=200, extraprec=200))
    fn = lambda xx: mp.polyval([mp.mpf(int(cf)) if cf == int(cf) else mp.mpf(str(sN(cf, 80)))
                                for cf in f.all_coeffs()], xx)
    worst = dict(cross=0, newton=0, bez=0, offset=0, readout=0, recover=0)
    for s0 in roots:
        s0 = mp.re(s0)
        sig = []
        for _, q2, r in forms_exact:
            val = mp.polyval([mp.mpf(str(sN(cf, 80))) for cf in Poly(r, t).all_coeffs()], s0)
            assert abs(abs(val) - mp.sqrt(s0*s0+q2)) < mp.mpf(10)**-50
            sig.append(1 if val > 0 else -1)
        fm = [(0, A, sig[0]), (0, B, sig[1])]
        S1 = Support(fm, d[:2], z, d[2], d[3])
        S2 = Support(fm, e[:2], w, e[2], e[3])
        Bc = lambda T: mp.matrix([bx, by]) + L*S2.point(T)
        # (i) the algebraic prediction: both curves pass through one point at slope s0
        gap = mp.norm(S1.point(s0) - Bc(s0))
        worst["cross"] = max(worst["cross"], gap)
        # (ii) independent search for crossings in a window: 2-D Newton from a grid
        eps = mp.mpf("0.02")*min([abs(s0-r2) for r2 in roots if r2 != s0] + [abs(s0-z), abs(s0-w), 1])
        sols = []
        for a1, a2 in itertools.product(range(-3, 4), repeat=2):
            try:
                sol = mp.findroot(lambda T1, T2: list(S1.point(T1) - Bc(T2)),
                                  (s0 + a1*eps/3, s0 + a2*eps/3))
            except (ZeroDivisionError, ValueError):
                continue
            T1, T2 = mp.re(sol[0]), mp.re(sol[1])
            if abs(T1-s0) <= eps and abs(T2-s0) <= eps:
                if not any(abs(T1-u1) + abs(T2-u2) < mp.mpf(10)**-30 for u1, u2 in sols):
                    sols.append((T1, T2))
        assert len(sols) == 1, sols
        T1, T2 = sols[0]
        worst["newton"] = max(worst["newton"], abs(T1-s0), abs(T2-s0))
        # transversality: tangent slopes s0 and s0+lambda(s0-c)
        h1 = S1.derivs(s0); h2 = S2.derivs(s0)
        v1 = mp.matrix([1, s0])*h1[2]
        v2 = L*mp.matrix([1, s0])*h2[2]
        cross = v1[0]*v2[1]-v1[1]*v2[0]
        assert abs(cross) > mp.mpf(10)**-20, "not transversal"
        # (iii) toolkit legality: Bezier base and offset identity
        for T in (s0-eps, s0, s0+eps):
            worst["bez"] = max(worst["bez"], bezier_check(z, d[2], d[3], T),
                               bezier_check(w, e[2], e[3], T))
        # guard radius making every partial arc regular on the window
        R0 = 1
        while True:
            ok = True
            for Sx, coeffs, pole in ((S1, d, z), (S2, e, w)):
                for k in range(0, 3):
                    part = Support(fm[:k], coeffs[:k], pole, coeffs[2], coeffs[3], R0)
                    for T in mp.linspace(s0-eps, s0+eps, 41):
                        if abs(part.derivs(T)[2]) < mp.mpf(10)**-8:
                            ok = False
            if ok:
                break
            R0 *= 2
        for Sx, coeffs, pole in ((S1, d, z), (S2, e, w)):
            base = Support([], [], pole, coeffs[2], coeffs[3], R0)
            S_a = base
            for k in range(2):
                for T in (s0-eps, s0, s0+eps):
                    worst["offset"] = max(worst["offset"], offset_identity(S_a, fm[k], coeffs[k], T))
                S_a = Support(fm[:k+1], coeffs[:k+1], pole, coeffs[2], coeffs[3], R0)
        # (iv) readout: circle of radius R0 about D meets the guarded predecessor at D+R0 N(s0)
        D = S1.point(s0)
        G = Support(fm, d[:2], z, d[2], d[3], R0)
        phi = lambda T: mp.norm(G.point(T) - D)**2 - R0**2
        # The readout circle is TANGENT to the guarded arc at D+R0 N(s0) (offsets are
        # envelopes of circles of radius R0), so phi has an even-order zero at s0.
        # Defs.inter_x only needs a singleton intersection: check phi(s0)=0, phi
        # nonzero elsewhere on the window, and phi''(s0)/2 = C(s0) != 0 with
        # C = h''(h''(1+s^2) + R0 (1+s^2)^(-1/2)), h the unguarded support.
        assert abs(phi(s0)) < mp.mpf(10)**-40
        grid = [T for T in mp.linspace(s0-eps, s0+eps, 201) if abs(T-s0) > eps/1000]
        assert min(abs(phi(T)) for T in grid) > 0
        hh = S1.derivs(s0)[2]
        Cf = hh*(hh*(1+s0*s0) + R0/mp.sqrt(1+s0*s0))
        C2 = mp.diff(phi, s0, 2)/2
        assert abs(Cf) > mp.mpf(10)**-10 and abs(C2-Cf) < mp.mpf(10)**-20*max(1, abs(Cf))
        assert all(phi(T)*Cf > 0 for T in grid)       # one-sided touching: singleton
        Tr = s0
        P = G.point(Tr) - D
        s_read = -P[0]/P[1]
        worst["readout"] = max(worst["readout"], abs(s_read - s0), abs(Tr - s0))
        # (v) recover the original root x = X(s)
        xr = mp.polyval([mp.mpf(str(sN(cf, 80))) for cf in Poly(Xs, t).all_coeffs()], s_read)
        worst["recover"] = max(worst["recover"], abs(fn(xr)))
        print("  s0 = %s  signs %s  R0 = %d  crossing slopes (%s, %s)  x = %s" % (
            mp.nstr(s0, 12), sig, R0, mp.nstr(s0, 8),
            mp.nstr(s0+lamn*(s0-cn), 8), mp.nstr(xr, 15)))
    for k, v in worst.items():
        print("  max %-8s discrepancy: %s" % (k, mp.nstr(v, 5)))
        assert v < mp.mpf(10)**-25, k
    return res


if __name__ == "__main__":
    # Planted inputs f = X R1^2 - (X+A)(X+B): totally real, group S5 (checked in run).
    inputs = [(1, 3, -X**2+X+3), (2, 7, -X**2+6), (1, 8, -4*X**2+X+6)]
    for i, (A, B, R1) in enumerate(inputs):
        f = px(expand(X*R1**2-(X+A)*(X+B)))
        run(f, A, B, px(R1), "input %d" % (i+1))
    print("All chain checks passed.")
