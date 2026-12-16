# CT_row_census.py -- cubic-type row census (P8 checkpoint option (b), S123.2).
#
# A crossing row R (family of degree-9 crossing polynomials, read out in a chart that is
# stable under scaling, possibly also translation) closes every nonic target by the
# P-linear-space mechanism iff its coefficient ideal I(R) is of "cubic type":
#   centred chart:     I(R) = (a3, G),  weight G <= 8   (codim 2 in a2..a9)
#   non-centred chart: I(R) = (a1, C3, G) or (C3, G), C3 of weight 3, weight G <= 8
#   or a hypersurface of weight <= 8.
# For each row we compute dim R (rank of the Jacobian of the coefficient map, exact mod p via
# h-derivatives over Q) and the weights of minimal generators of I(R) up to weight WMAX
# (interpolation mod p, as in rank123.py).
#
# Readout curves (WLOG in standard position, partner families are affine-closed):
#   pow(a,b): the power curve (t^a, t^b), charts t and u = 1/t (scaling-graded, not centred)
#   bez:      cubic Bezier (X(s), Y(s)), chart s (centred + graded)
#   qgr:      P-quartic graph (s, Q(s)), chart s (centred + graded)
# Partners (affine-closed families, implicit G(x, y)):
#   line, conic, bez (implicit of a cubic Bezier), pq (P-quartic graph, any affine image),
#   qs (fixed sextic T6, any affine image), egg, pir (piriform), pw(p,q) power curves.
#
# Usage: py -u CT_row_census.py > CT_row_census_out.txt
import sympy as sp, random, sys, itertools
from math import gcd

P = 1000003
WMAX = 10
random.seed(20261216)
x, y, t, h = sp.symbols('x y t h')
sv = sp.symbols('s')

VAR = {'v1': 'g', 'v2': 'g'}   # orientation variant of the affine forms: g, x (no y), y (no x)
def aff(pre):
    a = list(sp.symbols(pre + '0:6'))
    keep = list(a)
    def form(i, v):
        cx, cy, c0 = a[3*i], a[3*i + 1], a[3*i + 2]
        if v == 'x': keep.remove(cy); return cx*x + c0
        if v == 'y': keep.remove(cx); return cy*y + c0
        return cx*x + cy*y + c0
    l1 = form(0, VAR['v1']); l2 = form(1, VAR['v2'])
    return keep, l1, l2

def partner(name):
    lam = sp.Symbol('lam')
    if name == 'line':
        c = list(sp.symbols('c0:3')); return c[0]*x + c[1]*y + c[2], c
    if name == 'conic':
        c = list(sp.symbols('c0:6'))
        mons = [x**2, x*y, y**2, x, y, 1]
        drop = VAR.get('drop', ())
        keep = [ci for ci, mo in zip(c, mons) if str(mo) not in drop]
        return sum(ci*mo for ci, mo in zip(c, mons) if str(mo) not in drop), keep
    if name == 'bez':
        c = list(sp.symbols('b0:8'))
        if VAR.get('bez') == 'X2': c[0] = sp.Integer(0)
        if VAR.get('bez') == 'Y2': c[4] = sp.Integer(0)
        X = c[0]*sv**3 + c[1]*sv**2 + c[2]*sv + c[3]
        Y = c[4]*sv**3 + c[5]*sv**2 + c[6]*sv + c[7]
        return ('bezimp', X, Y), [ci for ci in c if isinstance(ci, sp.Symbol)]
    if name == 'pq':
        a, l1, l2 = aff('A'); q = list(sp.symbols('q0:3'))
        return lam*(l1**4 + q[2]*l1**2 + q[1]*l1 + q[0] - l2), a + q + [lam]
    if name == 'qs':
        a, l1, l2 = aff('A')
        return lam*(sp.chebyshevt(6, l1) - l2), a + [lam]
    if name == 'egg':
        a, X, Y = aff('A'); A, d0, d1 = sp.symbols('Ae d0 d1')
        D = d0 + d1*X
        return lam*(A**2*(D - 2*Y)**2 - D**2*X*(2*A - X)), a + [A, d0, d1, lam]
    if name == 'pir':
        a, X, Y = aff('A'); A = sp.Symbol('Ae')
        return lam*(A**2*Y**2 - X**3*(2*A - X)), a + [A, lam]
    if name.startswith('pw'):
        pp, qq = map(int, name[2:].split(','))   # curve y^qq = x^pp (pp may be negative)
        a, X, Y = aff('A')
        G = Y**qq - X**pp if pp > 0 else X**(-pp)*Y**qq - 1
        return lam*G, a + [lam]
    raise ValueError(name)

def readout(name):
    if name.startswith('pow'):
        a, b = map(int, name[3:].split(','))
        return ('pow', a, b), []
    if name == 'bez':
        c = list(sp.symbols('r0:8'))
        return ('param', c[0]*t**3 + c[1]*t**2 + c[2]*t + c[3],
                c[4]*t**3 + c[5]*t**2 + c[6]*t + c[7]), c
    if name == 'qgr':
        c = list(sp.symbols('r0:5'))
        return ('param', t, c[0]*t**4 + c[1]*t**3 + c[2]*t**2 + c[3]*t + c[4]), c

def crossing(G, rd, vals):
    """numerator of G on the readout curve, as Poly in t (params substituted by vals)."""
    if isinstance(G, tuple):   # implicit of a Bezier partner
        _, X, Y = G
        X = X.subs(vals); Y = Y.subs(vals)
        if rd[0] == 'pow':
            _, a, b = rd
            # Res_s(X(s) - t^a, Y(s) - t^b); for b < 0 clear by t^{-b}
            if b > 0:
                f = sp.resultant(X - t**a, Y - t**b, sv)
            else:
                f = sp.resultant(X - t**a, Y*t**(-b) - 1, sv)
        else:
            _, Xr, Yr = rd
            Gi = sp.resultant(X - x, Y - y, sv)
            f = Gi.subs({x: Xr.subs(vals), y: Yr.subs(vals)}, simultaneous=True)
    else:
        G = G.subs(vals)
        if rd[0] == 'pow':
            _, a, b = rd
            f = sp.together(G.subs({x: t**a, y: t**b}, simultaneous=True))
            f = sp.numer(f)
        else:
            _, Xr, Yr = rd
            f = G.subs({x: Xr.subs(vals), y: Yr.subs(vals)}, simultaneous=True)
    return sp.Poly(sp.expand(f * vals.get(LAM, 1)), t)

LAM = sp.Symbol('LAMf')
def randvals(syms):
    return {z: sp.Integer(random.randint(-40, 40) or 1) for z in syms}

def strip(poly, m):
    """divide by t^m, return coefficient list c[0..n] (low to high)."""
    cs = poly.all_coeffs()[::-1]
    return cs[m:]

# ---------- mod-p linear algebra ----------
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
    """basis of {v : rows . v = 0} mod P."""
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

def wmons(w, ks):
    """exponent dicts {k: e} of weight w in variables a_k, k in ks."""
    out = []
    def rec(i, rem, cur):
        if i == len(ks):
            if rem == 0: out.append(tuple(cur))
            return
        k = ks[i]
        for e in range(rem // k + 1):
            rec(i + 1, rem - k * e, cur + [e])
    rec(0, w, [])
    return out

def ideal_gens(pts, ks, wmax):
    """weights of minimal generators of I(R) up to wmax; pts = list of dict k -> a_k mod P."""
    I = {}; gens = {}
    for w in range(1, wmax + 1):
        M = wmons(w, ks)
        if not M: I[w] = []; continue
        rows = []
        for pt in pts[:len(M) + 30]:
            row = []
            for e in M:
                v = 1
                for k, ek in zip(ks, e):
                    if ek: v = v * pow(pt[k], ek, P) % P
                row.append(v)
            rows.append(row)
        if len(rows) < len(M) + 10: return None
        K = kernel_mod(rows, len(M)); I[w] = K
        # generated part
        idx = {e: j for j, e in enumerate(M)}
        span = []
        for v in range(1, w):
            if not I.get(v): continue
            Mv = wmons(v, ks); Mc = wmons(w - v, ks)
            for g in I[v]:
                for mc in Mc:
                    vec = [0] * len(M)
                    for j, e in enumerate(Mv):
                        if g[j]:
                            ee = tuple(a + b for a, b in zip(e, mc))
                            vec[idx[ee]] = (vec[idx[ee]] + g[j]) % P
                    span.append(vec)
        rk = rank_mod(span) if span else 0
        new = len(K) - rk
        if new: gens[w] = new
    return gens

def analyse(rname, pname, chart_list=None):
    rd, rsyms = readout(rname)
    G, psyms = partner(pname)
    syms = rsyms + psyms + [LAM]
    v0 = randvals(syms)
    f0 = crossing(G, rd, v0)
    if f0.is_zero: return None
    cs = f0.all_coeffs()[::-1]
    m = next(i for i, c in enumerate(cs) if c != 0)
    # confirm m and degree on a second sample
    f1 = crossing(G, rd, randvals(syms))
    cs1 = f1.all_coeffs()[::-1]
    m1 = next(i for i, c in enumerate(cs1) if c != 0)
    m = min(m, m1); n = max(f0.degree(), f1.degree()) - m
    if n != 9: return ('deg', n)
    # dimension: rank of h-derivative Jacobian of the stripped coefficient vector (over Q -> mod P)
    J = []
    for z in syms:
        vals = dict(v0); vals[z] = v0[z] + h
        fz = crossing(G, rd, vals)
        cz = fz.all_coeffs()[::-1]
        cz = cz[m:m + 10] + [0] * (10 - len(cz[m:m + 10]))
        row = []
        for c in cz:
            d = sp.diff(sp.sympify(c), h).subs(h, 0)
            d = sp.Rational(d)
            row.append(int(d.p) * pow(int(d.q), P - 2, P) % P)
        J.append(row)
    dimcone = rank_mod(J)
    dimR = dimcone - 1          # monic nonics (A^9)
    supp = sorted(set(i - m for i, c in enumerate(cs) if c != 0) | set(i - m for i, c in enumerate(cs1) if c != 0))
    # sample points
    charts = ['t', 'u'] if rd[0] == 'pow' else ['s']
    npts = 75
    samples = []
    while len(samples) < npts:
        f = crossing(G, rd, randvals(syms))
        c = f.all_coeffs()[::-1][m:m + 10]
        if len(c) < 10: continue
        c = [int(sp.Rational(z).p) * pow(int(sp.Rational(z).q), P - 2, P) % P for z in c]
        if c[9] == 0 or c[0] == 0: continue
        samples.append(c)
    res = {'supp': supp, 'dimR': dimR}
    for ch in charts:
        pts = []
        for c in samples:
            if ch == 'u': c = c[::-1]
            inv = pow(c[9], P - 2, P)
            a = {k: c[9 - k] * inv % P for k in range(1, 10)}
            if ch == 's':   # centre: substitute T -> T - a1/9
                coeffs = [c[i] * inv % P for i in range(10)]   # monic, low->high
                sh = (-a[1]) * pow(9, P - 2, P) % P
                # g(T) = f(T + sh)
                g = [0] * 10
                for i, ci in enumerate(coeffs):
                    if not ci: continue
                    for j in range(i + 1):
                        g[j] = (g[j] + ci * sp.binomial(i, j) * pow(sh, i - j, P)) % P
                a = {k: int(g[9 - k]) for k in range(1, 10)}
            pts.append(a)
        ks = list(range(2, 10)) if ch == 's' else list(range(1, 10))
        res[ch] = ideal_gens(pts, ks, WMAX)
    return res

if __name__ == '__main__':
    partners = ['line', 'conic', 'bez', 'pq', 'qs', 'egg', 'pir',
                'pw3,1', 'pw-1,1', 'pw-2,1', 'pw-1,2', 'pw3,2', 'pw-3,1', 'pw-1,3', 'pw-3,2', 'pw-2,3', 'pw5,2',
                'pw4,3', 'pw5,3']
    rows = []
    for a in range(1, 10):
        for b in range(-9, 10):
            if b == 0 or gcd(a, abs(b)) != 1 or (a, b) == (1, 1): continue
            if b > 0 and b < a: continue          # (t^a, t^b) with b < a is the swap of (b, a)
            rows.append('pow%d,%d' % (a, b))
    rows += ['bez', 'qgr']
    only = sys.argv[1:]
    def variants(pn):
        if pn in ('line', 'qs_none'): return [{}]
        if pn == 'conic':
            subs = [(), ('y**2',), ('x**2',), ('x*y',), ('x**2', 'y**2'), ('x*y', 'y**2'), ('x**2', 'x*y')]
            return [{'drop': d} for d in subs]
        if pn == 'bez': return [{'bez': 'g'}, {'bez': 'X2'}, {'bez': 'Y2'}]
        return [{'v1': a, 'v2': b} for a in 'gxy' for b in 'gxy']
    def flag(res, centred):
        out = []
        for ch in (['s'] if centred else ['t', 'u']):
            g = res.get(ch)
            if g is None: continue
            codim = 9 - res['dimR']   # centred slice has dim dimR - 1 in A^8
            low = {w: n for w, n in g.items() if w <= 8}
            nlow = sum(low.values())
            lin = low.get(1, 0)
            nonlin = nlow - lin
            ok = (nlow >= codim and 2 not in low and
                  (nonlin == 1 or (nonlin == 2 and low.get(3, 0) >= 1)))
            if ok: out.append(ch)
        return out
    seen = set()
    for r in rows:
        for pn in partners:
            for var in variants(pn):
                VAR.clear(); VAR.update({'v1': 'g', 'v2': 'g'}); VAR.update(var)
                tag = r + '|' + pn + ':' + ','.join('%s=%s' % kv for kv in sorted(var.items()))
                if only and not any(tag.startswith(o) for o in only): continue
                try:
                    out = analyse(r, pn)
                except Exception as e:
                    print(tag, 'ERROR', repr(e)[:120], flush=True); continue
                if out is None or (isinstance(out, tuple) and out[0] == 'deg'):
                    continue
                key = (r, str(out))
                fl = flag(out, r in ('bez', 'qgr'))
                print(tag, out, ('CANDIDATE ' + ','.join(fl)) if fl else '', flush=True)
