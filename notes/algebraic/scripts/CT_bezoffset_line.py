# CT_bezoffset_line.py -- line readout of the offset of a general cubic Bezier (not affine-closed,
# so not in CT_row_census2).  The line is the x-axis; the offset passes through the origin at
# s = 0 (a P-point, since |gamma'(0)| is a square root); the known root x = 0 is removed.
# A crossing at Bezier parameter s satisfies  Y^2 W = d^2 X'^2  (W = X'^2 + Y'^2) and has
# x = (X X' + Y Y') / X'.  Also: the decic row (line in general position).
import sympy as sp, random
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from CT_row_census2 import rank_mod, filtered_gens, P, mod
s, xx, h = sp.symbols('s xx h')
random.seed(7)
def crossing(v, nonic=True):
    x1, x2, x3, y1, y2, y3, d, c = v
    # gamma(0) + d n(0) = (c, 0) : n(0) = (-y1, x1)/|g'(0)|; choose |g'(0)| rational: x1, y1 from a Pythagorean pair
    X = x1*s + x2*s**2 + x3*s**3; Y = y1*s + y2*s**2 + y3*s**3
    r0 = sp.sqrt(x1**2 + y1**2)
    X = X + c + d*y1/r0; Y = Y - d*x1/r0          # offset point at s=0 is (c, 0)
    if not nonic: Y = Y + v[-1]                    # move the line off the marked point
    Xp, Yp = sp.diff(X, s), sp.diff(Y, s)
    F = sp.expand(Y**2*(Xp**2 + Yp**2) - d**2*Xp**2)
    G = sp.expand(Xp*(xx + 0) - (X*Xp + Y*Yp))
    R = sp.Poly(sp.resultant(F, G, s), xx)
    return R
def pyth():
    m, n = random.randint(1, 9), random.randint(1, 9)
    return (m*m - n*n or 3) * random.choice([1, -1]), 2*m*n*random.choice([1, -1])
def sample(nonic=True, hpar=None):
    a, b = pyth()
    v = [sp.Integer(a), sp.Integer(random.randint(-9, 9)), sp.Integer(random.randint(-9, 9) or 1),
         sp.Integer(b), sp.Integer(random.randint(-9, 9)), sp.Integer(random.randint(-9, 9) or 1),
         sp.Rational(random.randint(1, 9), random.randint(1, 4)), sp.Integer(0 if nonic else random.randint(-9, 9))]
    return v
for nonic in (True, False):
    v = sample(nonic)
    R = crossing(v, nonic)
    print('nonic' if nonic else 'decic', 'raw degree', R.degree(), 'factor x^m:', min(m[0] for m in R.monoms()))

# ---- dimension and filtered ideal, rational unit normal at s = 0: (x1, y1) = k(1-m^2, 2m)
K, M, X2, X3, Y2, Y3, D, C, Q = sp.symbols('K M X2 X3 Y2 Y3 D C Q')
SY = [K, M, X2, X3, Y2, Y3, D, C, Q]
def cross_sym(vals, nonic):
    k, m = vals[K], vals[M]
    x1, y1, r0 = k*(1 - m**2), 2*k*m, k*(1 + m**2)
    X = x1*s + vals[X2]*s**2 + vals[X3]*s**3 + vals[C] + vals[D]*y1/r0
    Y = y1*s + vals[Y2]*s**2 + vals[Y3]*s**3 - vals[D]*x1/r0 + (0 if nonic else vals[Q])
    Xp, Yp = sp.diff(X, s), sp.diff(Y, s)
    F = sp.expand(Y**2*(Xp**2 + Yp**2) - vals[D]**2*Xp**2)
    G = sp.expand(Xp*xx - (X*Xp + Y*Yp))
    R = sp.numer(sp.together(sp.resultant(F, G, s)))
    return sp.Poly(sp.expand(R), xx, *([h] if R.has(h) else []))
def rv(): return sp.Integer(random.randint(-12, 12) or 5)
for nonic in (True, False):
    n = 9 if nonic else 10
    syms = SY if not nonic else [K, M, X2, X3, Y2, Y3, D]
    v0 = {z: rv() for z in SY}
    if nonic: v0[C] = sp.Integer(0)
    f0 = cross_sym(v0, nonic).all_coeffs()[::-1]
    J = [[mod(c) for c in (f0[1:11] if nonic else f0[:11])]]   # cone direction
    for z in syms:
        vals = dict(v0); vals[z] = v0[z] + h
        f = sp.Poly(cross_sym(vals, nonic).as_expr(), xx, h)
        f1 = [0]*12
        for (e, eh), c in f.terms():
            if eh == 1: f1[e] = c
        if nonic: f1 = f1[1:11]
        J.append([mod(c) for c in f1[:n + 1]])
    dimR = rank_mod(J) - 1
    print('nonic' if nonic else 'decic', 'dim R =', dimR, 'of', n, flush=True)
    if nonic:
        pts = []
        while len(pts) < 200:
            vv = {z: rv() for z in SY}; vv[C] = sp.Integer(0)
            f = cross_sym(vv, nonic)
            c = f.all_coeffs()[::-1]
            if len(c) != 11 or c[0] != 0: continue
            c = [mod(z) for z in c[1:]]
            if c[9] == 0 or c[0] == 0: continue
            for ch in ('t', 'u'):
                pass
            pts.append(c)
        for ch in ('t', 'u'):
            A = []
            for c in pts:
                cc = c[::-1] if ch == 'u' else c
                inv = pow(cc[9], P - 2, P)
                A.append({k: cc[9 - k] * inv % P for k in range(1, 10)})
            print(' chart', ch, 'filtered generators (weight: count):', filtered_gens(A, 9), flush=True)
