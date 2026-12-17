# CT_row_census2.py -- extension of CT_row_census.py (Cubic-type-rows.md §5 reopening test).
#
# Cubic-type-rows.md §5: the P-linear-space mechanism reopens only with a partner family whose
# degree-9 crossing row has dim R >= 6 and low-weight generators (a weight-3 generator, or a
# hypersurface of weight <= 8).  The 373-row census covered power curves, Bezier and P-quartic
# graph readouts against lines, conics, Beziers, quartic/T6 graphs, eggs, piriforms and 12 power
# curves.  This script adds the families it left out:
#   partners  q5, q6  : affine images of a fixed generic Q-quintic / Q-sextic graph  l2 = S(l1)
#             pho     : affine images of the offset of the PH cubic (u^3-3u, 3u^2) at distance d
#                       (implicit quintic, computed in the note)
#             paro    : affine images of the offset of the parabola y = x^2 at distance d
#                       (implicit sextic)
#             pw(p,q) : every power curve y^q = x^p / x^|p| y^q = 1 of implicit degree <= 9
#   readouts  g5, g6  : the Q-quintic / Q-sextic graph (s, S(s))           chart s
#             pho     : the PH-offset parametrisation (rational, degree 5)   charts t, 1/t
#             paro    : the parabola-offset parametrisation (rational)        charts t, 1/t
#             circ    : the circle ((1-t^2)/(1+t^2), 2t/(1+t^2))              chart t
#   variant   thru    : the partner is forced through the readout point at t0 (t0 = 1 on power
#                       curves, t0 = 0 otherwise), and the known root is removed.  This turns
#                       degree-10 crossings into nonic rows.
# Every fixed factor of the crossing (powers of t, of t^2+1, a forced root) is removed by a gcd
# over random members.  dim R is the rank of the exact Jacobian (h-derivative, mod p).  For rows
# with dim R >= 6 the ideal is analysed in the *filtered* sense (polynomials in a_1..a_9 of
# weighted degree <= w, not necessarily homogeneous), because offset charts carry no scaling.
#
# Usage: py -u CT_row_census2.py [prefix ...] > CT_row_census2_out.txt
import sympy as sp, random, sys, os, time
from math import gcd
from multiprocessing import Pool

P = 1000003
WMAX = 10
x, y, t, h, d, w = sp.symbols('x y t h d w')
LAM = sp.Symbol('LAM')

S5 = 2*x**5 - 3*x**4 + x**3 + 4*x**2 - 2*x + 1        # generic rational quintic shape
S6 = x**6 + 2*x**5 - x**4 - 3*x**3 + 2*x**2 + x - 2    # generic rational sextic shape

F_PH = (-d**5 - 4*d**4 - 22*d**3 - 36*d**2 - 81*d + 27*x**4 - x**2*y**3 + x**2*y**2*(3*d + 45)
        + x**2*y*(-3*d**2 - 18*d - 135) + x**2*(d**3 - 27*d**2 - 81*d + 27) - y**5
        + y**4*(3*d + 20) + y**3*(-2*d**2 - 24*d - 118) + y**2*(-2*d**3 - 16*d**2 - 42*d + 180)
        + y*(3*d**4 + 24*d**3 + 54*d**2 + 144*d - 81))
F_PAR = (-16*d**6 - 8*d**4 - d**2 + 16*x**6 + 16*x**4*y**2 - 40*x**4*y + x**4*(1 - 48*d**2)
         - 32*x**2*y**3 + x**2*y**2*(32 - 32*d**2) + x**2*y*(8*d**2 - 2) + x**2*(48*d**4 - 20*d**2)
         + 16*y**4 + y**3*(-32*d**2 - 8) + y**2*(16*d**4 - 8*d**2 + 1) + y*(32*d**4 + 8*d**2))
# rational parametrisations (point at parameter w) of the two offsets
PH_PT = (((w**3 - 3*w)*(w**2 + 1) - 2*d*w) / (w**2 + 1), (3*w**2*(w**2 + 1) + d*(w**2 - 1)) / (w**2 + 1))
_xp = (w**2 - 1) / (4*w)
PAR_PT = (_xp - 4*d*w*_xp / (w**2 + 1), _xp**2 + 2*d*w / (w**2 + 1))

# implicit Bezier: resultant of (X(s)-x, Y(s)-y), once, symbolically
_sv = sp.Symbol('sv')
_b = sp.symbols('b0:8')
BEZ_IMPL = sp.expand(sp.resultant(_b[0]*_sv**3 + _b[1]*_sv**2 + _b[2]*_sv + _b[3] - x,
                                  _b[4]*_sv**3 + _b[5]*_sv**2 + _b[6]*_sv + _b[7] - y, _sv))

# ---------------------------------------------------------------- partners
def affine(var):
    a = list(sp.symbols('A0:6'))
    def form(i, v):
        cx, cy, c0 = a[3*i], a[3*i + 1], a[3*i + 2]
        if v == 'x': return cx*x + c0, [cx, c0]
        if v == 'y': return cy*y + c0, [cy, c0]
        return cx*x + cy*y + c0, [cx, cy, c0]
    l1, k1 = form(0, var[0]); l2, k2 = form(1, var[1])
    return l1, l2, k1, k2, (a[2], a[5])

def partner(name, var, p0):
    """returns (G implicit in x,y, list of free parameter symbols). If p0 is given, the
    partner is forced through the point p0 (constants solved for)."""
    if name == 'line' or name.startswith('conic'):
        mons = [x, y, 1] if name == 'line' else [x**2, x*y, y**2, x, y, 1]
        drop = var if name != 'line' else ()
        c = list(sp.symbols('c0:%d' % len(mons)))
        keep = [(ci, mo) for ci, mo in zip(c, mons) if str(mo) not in drop]
        G = sum(ci*mo for ci, mo in keep); syms = [ci for ci, _ in keep]
        if p0 is not None:
            cc = keep[-1][0]           # constant term
            G = G - G.subs({x: p0[0], y: p0[1]}); syms.remove(cc)
        return G, syms + [LAM]
    if name == 'bez':
        b = list(_b)
        if var == 'X2': b[0] = 0
        if var == 'Y2': b[4] = 0
        if p0 is not None:   # control constants so that the curve passes through p0 at s = w
            b[3] = p0[0] - (b[0]*w**3 + b[1]*w**2 + b[2]*w)
            b[7] = p0[1] - (b[4]*w**3 + b[5]*w**2 + b[6]*w)
        G = BEZ_IMPL.subs(dict(zip(_b, b)), simultaneous=True)
        syms = [z for z in b if isinstance(z, sp.Symbol)] + ([w] if p0 is not None else [])
        syms = sorted(set().union(*[sp.sympify(z).free_symbols for z in b]) | ({w} if p0 is not None else set()), key=str)
        return G, syms + [LAM]
    # affine images of a fixed base curve G0(X, Y) = 0 with a base point pt(w)
    X, Y = sp.symbols('X Y')
    if name == 'pq':
        q = list(sp.symbols('q0:3')); G0 = X**4 + q[2]*X**2 + q[1]*X + q[0] - Y
        pt = (w, w**4 + q[2]*w**2 + q[1]*w + q[0]); extra = q
    elif name == 'qs':
        G0 = sp.chebyshevt(6, X) - Y; pt = (w, sp.chebyshevt(6, w)); extra = []
    elif name == 'q5':
        G0 = S5.subs(x, X) - Y; pt = (w, S5.subs(x, w)); extra = []
    elif name == 'q6':
        G0 = S6.subs(x, X) - Y; pt = (w, S6.subs(x, w)); extra = []
    elif name == 'pho':
        G0 = F_PH.subs({x: X, y: Y}, simultaneous=True); pt = PH_PT; extra = [d]
    elif name == 'paro':
        G0 = F_PAR.subs({x: X, y: Y}, simultaneous=True); pt = PAR_PT; extra = [d]
    elif name.startswith('pw'):
        pp, qq = map(int, name[2:].split(','))
        if pp > 0: G0 = Y**qq - X**pp; pt = (w**qq, w**pp)
        else: G0 = X**(-pp)*Y**qq - 1; pt = (w**qq, w**pp)
        extra = []
    else:
        raise ValueError(name)
    l1, l2, k1, k2, consts = affine(var)
    syms = k1 + k2 + extra
    if p0 is not None:
        # choose the constants so that l(p0) = pt(w)
        c1, c2 = consts
        l1 = l1 - l1.subs({x: p0[0], y: p0[1]}) + pt[0]
        l2 = l2 - l2.subs({x: p0[0], y: p0[1]}) + pt[1]
        syms = [z for z in syms if z not in (c1, c2)] + [w]
    G = G0.subs({X: l1, Y: l2}, simultaneous=True)
    return G, syms + [LAM]

# ---------------------------------------------------------------- readouts
def readout(name):
    """returns (X(t), Y(t), params, t0) as rational functions of t."""
    if name.startswith('pow'):
        a, b = map(int, name[3:].split(','))
        return t**a, t**b, [], 1
    if name == 'g5': return t, S5.subs(x, t), [], 0
    if name == 'g6': return t, S6.subs(x, t), [], 0
    if name == 'bez':
        r = list(sp.symbols('r0:8'))
        return (r[0]*t**3 + r[1]*t**2 + r[2]*t + r[3], r[4]*t**3 + r[5]*t**2 + r[6]*t + r[7], r, 0)
    if name == 'qgr':
        r = list(sp.symbols('r0:5'))
        return t, r[0]*t**4 + r[1]*t**3 + r[2]*t**2 + r[3]*t + r[4], r, 0
    if name == 'pho':
        return PH_PT[0].subs(w, t), PH_PT[1].subs(w, t), [d], 0
    if name == 'paro':
        return PAR_PT[0].subs(w, t), PAR_PT[1].subs(w, t), [d], 1
    if name == 'circ':
        return (1 - t**2) / (1 + t**2), 2*t / (1 + t**2), [], 0
    raise ValueError(name)

# ---------------------------------------------------------------- row machinery
def rnd():
    return sp.Integer(random.randint(-30, 30) or 7)

class Row:
    def __init__(self, rname, pname, var, thru):
        self.tag = '%s|%s:%s%s' % (rname, pname, var, ':thru' if thru else '')
        X, Y, rs, t0 = readout(rname)
        self.X, self.Y = X, Y
        p0 = (X.subs(t, t0), Y.subs(t, t0)) if thru else None
        if thru and rname in ('pho', 'paro'):
            p0 = None   # point depends on d; handled by substituting after values are chosen
            self.thru_param = t0
        else:
            self.thru_param = None
        self.pname, self.var, self.thru = pname, var, thru
        self.rs = rs
        if self.thru_param is None:
            G, ps = partner(pname, var, p0)
            self.G = G
        else:
            self.G = None; ps = None
        self.ps = ps
        self.fixed = None

    def raw(self, vals):
        """crossing numerator (Poly in t, maybe in h) at numeric values."""
        X = self.X.subs(vals); Y = self.Y.subs(vals)
        if self.G is None:
            p0 = (X.subs(t, self.thru_param), Y.subs(t, self.thru_param))
            G, ps = partner(self.pname, self.var, p0)
        else:
            G = self.G
        G = G.subs(vals)
        f = sp.together(G.subs({x: X, y: Y}, simultaneous=True))
        f = sp.numer(f)
        return sp.Poly(sp.expand(f), t, *(sorted(f.free_symbols - {t}, key=str)))

    def params(self):
        if self.ps is None:
            G, ps = partner(self.pname, self.var, (sp.Symbol('p0x'), sp.Symbol('p0y')))
            ps = ps
        else:
            ps = self.ps
        return list(dict.fromkeys(self.rs + ps))

def mod(z):
    z = sp.Rational(z); return int(z.p) * pow(int(z.q), P - 2, P) % P

def analyse(args):
    rname, pname, var, thru, seed = args
    random.seed(seed)
    try:
        R = Row(rname, pname, var, thru)
        syms = R.params()
        if rname.startswith('pow') or rname in ('bez', 'qgr', 'g5', 'g6'):
            # one-sample pre-filter: on a power curve or a polynomial readout the only fixed
            # factors are t^m and, for 'thru', the marked root
            f = sp.Poly(R.raw({z: rnd() for z in syms}).as_expr(), t)
            if f.is_zero: return (R.tag, 'zero')
            m = min(mm[0] for mm in f.monoms())
            if f.degree() - m - (1 if thru else 0) != 9: return (R.tag, 'deg', -1)
        samples = []
        for _ in range(3):
            v = {z: rnd() for z in syms}
            f = R.raw(v)
            if f.is_zero: return (R.tag, 'zero')
            samples.append(sp.Poly(f.as_expr(), t))
        g = samples[0]
        for f in samples[1:]: g = sp.gcd(g, f)
        g = sp.Poly(g, t).monic() if g.degree() > 0 else sp.Poly(1, t)
        degs = [sp.div(f, g)[0].degree() for f in samples]
        n = max(degs)
        if n != 9: return (R.tag, 'deg', n)
        # Jacobian (h-derivative) of the stripped coefficient vector
        v0 = {z: rnd() for z in syms}
        f0 = sp.div(sp.Poly(R.raw(v0).as_expr(), t), g)
        if f0[1] != 0 or f0[0].degree() != 9: return (R.tag, 'degen')
        J = []
        for z in syms:
            vals = dict(v0); vals[z] = v0[z] + h
            fz = R.raw(vals)
            fz = sp.Poly(fz.as_expr(), t, h)
            f1 = sp.Poly(sum(c * t**m[0] for m, c in fz.terms() if m[1] == 1), t)
            q, r = sp.div(f1, g)
            if r != 0: return (R.tag, 'nodiv')
            cs = q.all_coeffs()[::-1] + [0]*10
            J.append([mod(c) for c in cs[:10]])
        dimR = rank_mod(J) - 1
        res = {'dimR': dimR, 'fixed': str(g.as_expr())}
        if dimR < 6: return (R.tag, res)
        # samples for the filtered ideal
        charts = ['t', 'u'] if rname not in ('bez', 'qgr', 'g5', 'g6', 'circ') else ['t']
        pts = []
        need = 260
        tries = 0
        while len(pts) < need and tries < 3 * need:
            tries += 1
            v = {z: rnd() for z in syms}
            q, r = sp.div(sp.Poly(R.raw(v).as_expr(), t), g)
            if r != 0 or q.degree() != 9: continue
            c = [mod(z) for z in q.all_coeffs()[::-1]]
            if c[9] == 0 or c[0] == 0: continue
            pts.append(c)
        for ch in charts:
            A = []
            for c in pts:
                cc = c[::-1] if ch == 'u' else c
                inv = pow(cc[9], P - 2, P)
                A.append({k: cc[9 - k] * inv % P for k in range(1, 10)})
            res[ch] = filtered_gens(A, WMAX)
        return (R.tag, res)
    except Exception as e:
        return (args[0] + '|' + args[1] + ':' + str(args[2]), 'ERROR', repr(e)[:150])

# ---------------------------------------------------------------- mod-p linear algebra
def rank_mod(rows):
    A = [[v % P for v in r] for r in rows]
    r = 0; ncol = len(A[0]) if A else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], P - 2, P)
        A[r] = [v * inv % P for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(vi - f * vr) % P for vi, vr in zip(A[i], A[r])]
        r += 1
    return r

def kernel_mod(rows, ncol):
    A = [[v % P for v in r] for r in rows]
    pivcols = []; r = 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], P - 2, P)
        A[r] = [v * inv % P for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(vi - f * vr) % P for vi, vr in zip(A[i], A[r])]
        pivcols.append(c); r += 1
    free = [c for c in range(ncol) if c not in pivcols]
    basis = []
    for fc in free:
        v = [0] * ncol; v[fc] = 1
        for i, pc in enumerate(pivcols):
            v[pc] = (-A[i][fc]) % P
        basis.append(v)
    return basis

def mons_upto(wmax, ks=range(1, 10)):
    out = []
    ks = list(ks)
    def rec(i, rem, cur):
        if i == len(ks):
            out.append(tuple(cur)); return
        k = ks[i]
        for e in range(rem // k + 1):
            rec(i + 1, rem - k * e, cur + [e])
    rec(0, wmax, [])
    return out

def wt(e): return sum((k + 1) * ek for k, ek in enumerate(e))

def filtered_gens(pts, wmax):
    """weights of minimal generators of the filtered ideal I(R) (polys of weighted degree <= w)."""
    allm = mons_upto(wmax)
    gens = {}; K = {}
    for wv in range(1, wmax + 1):
        M = [e for e in allm if wt(e) <= wv]
        if len(pts) < len(M) + 10: return gens if gens else None
        rows = []
        for pt in pts:
            row = []
            for e in M:
                v = 1
                for k, ek in enumerate(e):
                    if ek: v = v * pow(pt[k + 1], ek, P) % P
                row.append(v)
            rows.append(row)
        Kw = kernel_mod(rows, len(M)); K[wv] = (M, Kw)
        idx = {e: j for j, e in enumerate(M)}
        span = []
        for v in range(1, wv):
            Mv, Kv = K[v]
            if not Kv: continue
            Mc = [e for e in allm if wt(e) <= wv - v]
            for gvec in Kv:
                for mc in Mc:
                    vec = [0] * len(M)
                    for j, e in enumerate(Mv):
                        if gvec[j]:
                            ee = tuple(a + b for a, b in zip(e, mc))
                            vec[idx[ee]] = (vec[idx[ee]] + gvec[j]) % P
                    span.append(vec)
        rk = rank_mod(span) if span else 0
        new = len(Kw) - rk
        if new: gens[wv] = new
    return gens

# ---------------------------------------------------------------- driver
OLD_PARTNERS = ['line', 'conic', 'bez', 'pq', 'qs', 'egg', 'pir']
NEW_PARTNERS = ['q5', 'q6', 'pho', 'paro']
def all_pw():
    out = []
    for q in range(1, 10):
        for p in range(-9, 10):
            if p == 0 or gcd(abs(p), q) != 1 or (p, q) == (1, 1): continue
            deg = max(p, q) if p > 0 else (-p + q)
            if deg > 9: continue
            out.append('pw%d,%d' % (p, q))
    return out
AFF_VARS = ['gg', 'gx', 'gy', 'xg', 'yg', 'xy', 'yx']
CONIC_VARS = [(), ('y**2',), ('x**2',), ('x*y',), ('x**2', 'y**2'), ('x*y', 'y**2'), ('x**2', 'x*y')]

def jobs():
    pows = []
    for a in range(1, 10):
        for b in range(-9, 10):
            if b == 0 or gcd(a, abs(b)) != 1 or (a, b) == (1, 1): continue
            if b > 0 and b < a: continue
            pows.append('pow%d,%d' % (a, b))
    newread = ['g5', 'g6', 'pho', 'paro', 'circ']
    pws = all_pw()
    out = []
    def variants(pn):
        if pn == 'line': return ['-']
        if pn == 'conic': return CONIC_VARS
        if pn == 'bez': return ['g', 'X2', 'Y2']
        if pn in ('egg', 'pir'): return []    # base point not rational in the census form; partner-only rows already done
        return AFF_VARS
    for r in pows + ['bez', 'qgr'] + newread:
        old = r not in newread
        for pn in ['line', 'conic', 'bez', 'pq', 'qs'] + NEW_PARTNERS + pws:
            for var in variants(pn):
                for thru in (False, True):
                    # skip what the first census already covered (non-thru, old readout, old partner)
                    census_pw = ['pw3,1', 'pw-1,1', 'pw-2,1', 'pw-1,2', 'pw3,2', 'pw-3,1', 'pw-1,3',
                                 'pw-3,2', 'pw-2,3', 'pw5,2', 'pw4,3', 'pw5,3']
                    if old and not thru and (pn in OLD_PARTNERS or pn in census_pw):
                        continue
                    out.append((r, pn, var, thru))
    return out

if __name__ == '__main__':
    only = sys.argv[1:]
    J = [j for j in jobs() if not only or any((j[0] + '|' + j[1]).startswith(o) for o in only)]
    print('jobs', len(J), flush=True)
    t0 = time.time()
    with Pool(int(os.environ.get('NPROC', '6'))) as pool:
        for i, out in enumerate(pool.imap_unordered(analyse, [j + (20261216 + k,) for k, j in enumerate(J)], chunksize=4)):
            tag = out[0]
            if len(out) == 2 and isinstance(out[1], dict):
                res = out[1]
                flag = ''
                for ch in ('t', 'u'):
                    gch = res.get(ch)
                    if not gch: continue
                    codim = 9 - res['dimR']
                    low = sum(n for wv, n in gch.items() if wv <= 8)
                    if low >= codim: flag += ' CANDIDATE-' + ch
                print(tag, res, flag, flush=True)
            elif out[1] in ('deg',):
                pass
            else:
                print(*out, flush=True)
    print('done %.0fs' % (time.time() - t0), flush=True)
