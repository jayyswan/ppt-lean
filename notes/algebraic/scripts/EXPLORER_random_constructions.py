#!/usr/bin/env python3
"""Blind random-construction explorer for PowerPoint-constructible numbers (pilot, 2027-01-01).

Directions note §8b (notes/algebraic/Directions-Unconventional-2026-12-31.md, branch claude/project-thread-fppwv5).
Write-up: notes/algebraic/Explorer-Pilot-2027-01-01.md.

What it does
------------
Samples random construction chains from the constructors of Pptc/Defs.lean (ellipse, poly_graph (deg<=3 here),
power_law, exp_two, sine, cubic_bezier, translate/scale/rotate, offset, arc_of_length, arc_length, inter_x/y,
box_xmax/ymax), with small rational settings, and feeds outputs forward as data (depth <= MAXDEPTH).
Every number carries a flag `alg`: True iff it was produced only by algebraic operations from algebraic data
(then it is algebraic by construction and is not a discovery). Numbers with alg=False passed through a
transcendental step (arc length, arc_of_length endpoint, exp/sine curve, or transcendental data).

Screen: each alg=False output x is tested for a polynomial relation of degree <= 8 and height <= 10^4
(mpmath.findpoly at WORKING precision, then verified at CHECK precision). A verified relation is a HIT.
Hits are then classified against the catalogued collapses of Wall-Toolkit-Escape §2 (rectifiable curves:
lines, semicubical parabola, Pythagorean-hodograph cubics; special position) and Part (B) (exp/sine).

Legality is checked approximately (numerically): unique crossings are assumed obtainable by `restrict`
(a crossing is kept only if it is isolated in the sampling window), box readouts of arc_of_length endpoints
require the read coordinate to be monotone on the arc, offsets require nonzero speed, arc endpoints are
constructible points (graph-type curves: any constructible abscissa; Bezier: t in {0,1}; ellipse: angle 0, pi/2,
pi, or acos of a constructible value).

Usage: python3 EXPLORER_random_constructions.py SEED SECONDS OUTFILE
"""
import sys, time, random, json, traceback
import mpmath as mp
import sympy as sp

WORK_DPS = 60
CHECK_DPS = 90
MAXDEG = 8
MAXCOEFF = 10**4
MAXDEPTH = 3
TOLDIG = 45
T = sp.Symbol('t', real=True)

RATS = [sp.Rational(a, b) for a, b in [(1, 1), (2, 1), (3, 1), (1, 2), (1, 3), (3, 2), (2, 3), (5, 2), (1, 4), (3, 4)]]
RATS = RATS + [-r for r in RATS]
EXPS = [sp.Rational(a, b) for a, b in [(3, 2), (2, 3), (1, 2), (1, 3), (5, 2), (4, 3), (5, 3), (3, 1), (-1, 1), (2, 1)]]


class Num:
    __slots__ = ('val', 'alg', 'desc', 'depth', 'sym')

    def __init__(self, val, alg, desc, depth, sym=None):
        self.val, self.alg, self.desc, self.depth, self.sym = val, alg, desc, depth, sym


class Curve:
    """Parametric curve (x(t), y(t)) as sympy expressions in T, with a parameter range and metadata.

    x, y may contain sympy Floats? No: data enter as sympy numbers when exact, otherwise as a Symbol bound to an mpf
    value in `subs` (so high precision is kept)."""

    def __init__(self, x, y, lo, hi, kind, alg, desc, depth, subs, graph=False, anchors=None):
        self.x, self.y, self.lo, self.hi = x, y, lo, hi
        self.kind, self.alg, self.desc, self.depth = kind, alg, desc, depth
        self.subs = subs          # dict Symbol -> mpf value (transcendental or long data)
        self.graph = graph        # True if t is the abscissa of a graph-type curve before transforms
        self.anchors = anchors or []  # list of (t-value as Num-like callable) constructible parameters
        self._f = None

    def funcs(self):
        if self._f is None:
            syms = [T] + list(self.subs.keys())
            dx, dy = sp.diff(self.x, T), sp.diff(self.y, T)
            fx = sp.lambdify(syms, self.x, 'mpmath')
            fy = sp.lambdify(syms, self.y, 'mpmath')
            fdx = sp.lambdify(syms, dx, 'mpmath')
            fdy = sp.lambdify(syms, dy, 'mpmath')
            vals = list(self.subs.values())
            self._f = (lambda t: fx(t, *vals), lambda t: fy(t, *vals), lambda t: fdx(t, *vals), lambda t: fdy(t, *vals))
        return self._f

    def speed(self, t):
        _, _, dx, dy = self.funcs()
        return mp.sqrt(dx(t) ** 2 + dy(t) ** 2)


class Explorer:
    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.pool = []
        self.nsym = 0
        self.records = []
        for r in [sp.Integer(1), sp.Integer(2), sp.Integer(3), sp.Rational(1, 2), sp.Rational(3, 2), sp.Rational(1, 3)]:
            self.pool.append(Num(mp.mpf(r.p) / r.q, True, str(r), 0, sym=r))

    # ---------- data ----------
    def datum(self, allow_pool=True, positive=False):
        """A constructible datum: small rational (exact) or a pool number (symbol)."""
        rng = self.rng
        if allow_pool and self.pool and rng.random() < 0.35:
            cands = [n for n in self.pool if n.depth < MAXDEPTH and (not positive or n.val > 0)
                     and mp.mpf('1e-3') < abs(n.val) < 50]
            if cands:
                n = rng.choice(cands)
                if n.sym is not None:
                    return n.sym, {}, n.alg, n.desc, n.depth
                self.nsym += 1
                s = sp.Symbol('c%d' % self.nsym, real=True)
                return s, {s: n.val}, n.alg, '[' + n.desc + ']', n.depth
        r = rng.choice(RATS)
        if positive:
            r = abs(r)
        return r, {}, True, str(r), 0

    # ---------- base curves ----------
    def base_curve(self):
        rng = self.rng
        k = rng.choices(['ellipse', 'poly', 'power', 'exp2', 'sine', 'bezier', 'ph', 'neile', 'line'],
                        weights=[14, 16, 12, 6, 6, 16, 4, 4, 4])[0]
        subs, alg, depth, parts = {}, True, 0, []

        def take(positive=False):
            nonlocal alg, depth
            v, s, a, d, dp = self.datum(positive=positive)
            subs.update(s); alg = alg and a; depth = max(depth, dp); parts.append(d)
            return v

        if k == 'ellipse':
            cx, cy, w, h = take(), take(), take(True), take(True)
            x, y = cx + w / 2 * sp.cos(T), cy + h / 2 * sp.sin(T)
            c = Curve(x, y, 0, 2 * sp.pi, k, alg, 'ellipse(%s)' % ','.join(parts), depth, subs)
            c.anchors = ['0', 'pi/2', 'pi', 'acos']
            return c
        if k == 'poly':
            deg = rng.choice([2, 2, 3, 3])
            coeffs = []
            for _ in range(deg + 1):
                if rng.random() < 0.7:
                    coeffs.append(take())
                else:
                    coeffs.append(sp.Integer(0)); parts.append('0')
            if coeffs[-1] == 0:
                coeffs[-1] = sp.Integer(1); parts[-1] = '1'
            p = sum(cf * T ** i for i, cf in enumerate(coeffs))
            return Curve(T, p, -3, 3, k, alg, 'poly(%s)' % ','.join(parts), depth, subs, graph=True)
        if k == 'power':
            a = rng.choice(RATS); b = rng.choice(EXPS)
            return Curve(T, a * T ** b, sp.Rational(1, 20), 3, k, True, 'power(%s*x^%s)' % (a, b), 0, {}, graph=True)
        if k == 'neile':   # positive control: rectifiable
            a = rng.choice(RATS)
            return Curve(T, a * T ** sp.Rational(3, 2), sp.Rational(1, 20), 3, 'power', True,
                         'power(%s*x^3/2)' % a, 0, {}, graph=True)
        if k == 'line':    # positive control: trivially rectifiable
            a, b = take(), take()
            return Curve(T, a * T + b, -3, 3, 'line', alg, 'line(%s)' % ','.join(parts), depth, subs, graph=True)
        if k == 'exp2':
            return Curve(T, 2 ** T, -3, 3, k, False, 'exp2', 0, {}, graph=True)
        if k == 'sine':
            return Curve(T, sp.sin(T), -4, 4, k, False, 'sine', 0, {}, graph=True)
        if k == 'bezier':
            P = [(take(), take()) for _ in range(4)]
            B = [(1 - T) ** 3, 3 * T * (1 - T) ** 2, 3 * T ** 2 * (1 - T), T ** 3]
            x = sum(b * p[0] for b, p in zip(B, P)); y = sum(b * p[1] for b, p in zip(B, P))
            c = Curve(sp.expand(x), sp.expand(y), 0, 1, k, alg, 'bezier(%s)' % ','.join(parts), depth, subs)
            c.anchors = ['0', '1']
            return c
        if k == 'ph':      # positive control: Pythagorean-hodograph cubic, hodograph (u^2-v^2, 2uv), u,v linear
            u0, u1, v0, v1 = [rng.choice(RATS) for _ in range(4)]
            u, v = u0 * (1 - T) + u1 * T, v0 * (1 - T) + v1 * T
            x = sp.integrate(sp.expand(u ** 2 - v ** 2), (T, 0, T)); y = sp.integrate(sp.expand(2 * u * v), (T, 0, T))
            c = Curve(x, y, 0, 1, 'bezier', True, 'PHcubic(%s,%s,%s,%s)' % (u0, u1, v0, v1), 0, {})
            c.anchors = ['0', '1']
            return c

    def transform(self, c):
        rng = self.rng
        subs, alg, depth = dict(c.subs), c.alg, c.depth
        op = rng.choice(['tx', 'ty', 'sx', 'sy', 'rot'])
        v, s, a, d, dp = self.datum()
        subs.update(s); alg = alg and a; depth = max(depth, dp)
        x, y = c.x, c.y
        if op == 'tx': x = x + v
        elif op == 'ty': y = y + v
        elif op == 'sx':
            if v == 0: return c
            x = v * x
        elif op == 'sy':
            if v == 0: return c
            y = v * y
        else:
            n = rng.choice([30, 45, 60, 90, 15, 1, 7])
            th = sp.pi * n / 180
            x, y = x * sp.cos(th) - y * sp.sin(th), x * sp.sin(th) + y * sp.cos(th)
            d = '%ddeg' % n
        nc = Curve(x, y, c.lo, c.hi, c.kind, alg, '%s(%s,%s)' % (op, c.desc, d), depth, subs, c.graph, c.anchors)
        return nc

    def offset(self, c):
        v, s, a, d, dp = self.datum()
        if v == 0:
            return c
        dx, dy = sp.diff(c.x, T), sp.diff(c.y, T)
        nrm = sp.sqrt(dx ** 2 + dy ** 2)
        subs = dict(c.subs); subs.update(s)
        nc = Curve(c.x - v * dy / nrm, c.y + v * dx / nrm, c.lo, c.hi, c.kind, c.alg and a,
                   'offset(%s,%s)' % (c.desc, d), max(c.depth, dp), subs, c.graph, c.anchors)
        nc.offset_of = c
        return nc

    def random_curve(self):
        c = self.base_curve()
        for _ in range(self.rng.choice([0, 0, 1, 1, 2])):
            c = self.offset(c) if self.rng.random() < 0.35 else self.transform(c)
        return c

    # ---------- constructible parameter values on a curve ----------
    def anchor_param(self, c):
        """Return (t, alg, desc, depth) for a parameter whose point is constructible."""
        rng = self.rng
        if c.graph:
            lo, hi = float(c.lo), float(c.hi)
            cands = [n for n in self.pool if lo < float(n.val) < hi and n.depth < MAXDEPTH]
            if cands and rng.random() < 0.5:
                n = rng.choice(cands); return n.val, n.alg, n.desc, n.depth
            r = rng.choice([r for r in RATS if lo < float(r) < hi])
            return mp.mpf(r.p) / r.q, True, str(r), 0
        a = rng.choice(c.anchors)
        if a == '0': return mp.mpf(0), True, 't=0', 0
        if a == '1': return mp.mpf(1), True, 't=1', 0
        if a == 'pi/2': return mp.pi / 2, True, 't=pi/2', 0
        if a == 'pi': return mp.pi, True, 't=pi', 0
        cands = [n for n in self.pool if -1 < n.val < 1 and n.depth < MAXDEPTH]
        if cands and rng.random() < 0.5:
            n = rng.choice(cands); return mp.acos(n.val), n.alg, 'acos(%s)' % n.desc, n.depth
        r = rng.choice([sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(-1, 2), sp.Rational(3, 4)])
        return mp.acos(mp.mpf(r.p) / r.q), True, 't=acos(%s)' % r, 0

    # ---------- readouts ----------
    def arclen(self, c, a, b):
        return mp.quad(c.speed, [a, (a + b) / 2, b])

    def op_arc_length(self):
        c = self.random_curve()
        ta, aa, da, pa = self.anchor_param(c)
        tb, ab, db, pb = self.anchor_param(c)
        if ta == tb: return None
        if ta > tb: ta, tb, da, db = tb, ta, db, da
        if not (c.lo <= ta and tb <= c.hi): return None
        val = self.arclen(c, ta, tb)
        if not mp.isfinite(val) or val > 100: return None
        return [('arc_length[%s; %s..%s]' % (c.desc, da, db), val, False, max(c.depth, pa, pb) + 1, c)]

    def op_arc_of_length(self):
        c = self.random_curve()
        ta, aa, da, pa = self.anchor_param(c)
        L, s, aL, dL, pL = self.datum(positive=True)
        Lv = list(s.values())[0] if s else mp.mpf(sp.Rational(L).p) / sp.Rational(L).q
        hi = mp.mpf(float(c.hi))
        if ta >= hi: return None
        total = self.arclen(c, ta, hi)
        if Lv >= total: return None
        F = lambda t: self.arclen(c, ta, t) - Lv
        # bracket by bisection on coarse floats, then Newton
        lo_, hi_ = ta, hi
        mp.mp.dps = 20
        for _ in range(40):
            mid = (lo_ + hi_) / 2
            if F(mid) > 0: hi_ = mid
            else: lo_ = mid
        mp.mp.dps = WORK_DPS
        tb = self._newton(c, ta, Lv, (lo_ + hi_) / 2)
        if tb is None: return None
        fx, fy, fdx, fdy = c.funcs()
        out = []
        # box readout legal if coordinate monotone on [ta, tb]
        ts = [ta + (tb - ta) * k / 24 for k in range(25)]
        for name, f, df in (('x', fx, fdx), ('y', fy, fdy)):
            ds = [df(t) for t in ts]
            if all(d > 0 for d in ds) or all(d < 0 for d in ds):
                out.append(('box_%s[arc_of_length(%s; from %s, len %s)]' % (name, c.desc, da, dL),
                            f(tb), False, max(c.depth, pa, pL) + 1, c))
        return out

    def _newton(self, c, ta, L, t0):
        t = mp.mpf(t0)
        for _ in range(30):
            f = self.arclen(c, ta, t) - L
            t_new = t - f / c.speed(t)
            if abs(t_new - t) < mp.mpf(10) ** (-WORK_DPS + 5):
                return t_new
            t = t_new
        return t if abs(self.arclen(c, ta, t) - L) < mp.mpf(10) ** (-WORK_DPS + 8) else None

    def op_inter(self):
        c1, c2 = self.random_curve(), self.random_curve()
        f1 = c1.funcs(); f2 = c2.funcs()
        N = 80
        mp.mp.dps = 15
        def pts(c, f):
            lo, hi = float(c.lo), float(c.hi)
            return [(lo + (hi - lo) * k / N) for k in range(N + 1)]
        T1, T2 = pts(c1, f1), pts(c2, f2)
        P1 = [(float(f1[0](t)), float(f1[1](t))) for t in T1]
        P2 = [(float(f2[0](t)), float(f2[1](t))) for t in T2]
        starts = []
        for i in range(N):
            ax, ay = P1[i]; bx, by = P1[i + 1]
            for j in range(N):
                cx, cy = P2[j]; dx, dy = P2[j + 1]
                den = (bx - ax) * (dy - cy) - (by - ay) * (dx - cx)
                if den == 0: continue
                s = ((cx - ax) * (dy - cy) - (cy - ay) * (dx - cx)) / den
                u = ((cx - ax) * (by - ay) - (cy - ay) * (bx - ax)) / den
                if 0 <= s <= 1 and 0 <= u <= 1:
                    starts.append((T1[i] + s * (T1[i + 1] - T1[i]), T2[j] + u * (T2[j + 1] - T2[j])))
        mp.mp.dps = WORK_DPS
        if not starts or len(starts) > 12: return None
        s0, u0 = self.rng.choice(starts)
        try:
            sol = mp.findroot([lambda s, u: f1[0](s) - f2[0](u), lambda s, u: f1[1](s) - f2[1](u)],
                              (mp.mpf(s0), mp.mpf(u0)))
        except Exception:
            return None
        s, u = sol[0], sol[1]
        if abs(f1[0](s) - f2[0](u)) > mp.mpf(10) ** (-WORK_DPS + 10): return None
        if not (c1.lo <= s <= c1.hi and c2.lo <= u <= c2.hi): return None
        alg = c1.alg and c2.alg and c1.kind not in ('exp2', 'sine') and c2.kind not in ('exp2', 'sine')
        dep = max(c1.depth, c2.depth) + 1
        d = 'inter[%s ; %s]' % (c1.desc, c2.desc)
        return [('x_' + d, f1[0](s), alg, dep, c1), ('y_' + d, f1[1](s), alg, dep, c1)]

    def op_box_offset_arc(self):
        """box_xmax of the offset of a restricted arc [ta,tb] of an algebraic/transcendental curve."""
        c = self.random_curve()
        ta, aa, da, pa = self.anchor_param(c)
        tb, ab, db, pb = self.anchor_param(c)
        if ta == tb: return None
        if ta > tb: ta, tb = tb, ta
        oc = self.offset(c)
        fx, fy, fdx, fdy = oc.funcs()
        mp.mp.dps = 15
        ts = [ta + (tb - ta) * k / 60 for k in range(61)]
        xs = [fx(t) for t in ts]
        k = max(range(61), key=lambda i: xs[i])
        mp.mp.dps = WORK_DPS
        if 0 < k < 60:
            try:
                tm = mp.findroot(fdx, ts[k])
            except Exception:
                return None
            val = fx(tm)
        else:
            val = fx(ta if k == 0 else tb)
        alg = oc.alg and c.kind not in ('exp2', 'sine') and (aa and ab or 0 < k < 60)
        return [('box_x[offset arc of %s by %s; %s..%s; at %s]' % (c.desc, oc.desc.split(',')[-1], da, db,
                  'interior' if 0 < k < 60 else 'endpoint'), val, alg,
                 max(oc.depth, pa, pb) + 1, oc)]

    def op_field(self):
        a, b = self.rng.sample(self.pool, 2)
        op = self.rng.choice('+-*/')
        if op == '/' and b.val == 0: return None
        v = {'+': a.val + b.val, '-': a.val - b.val, '*': a.val * b.val, '/': a.val / (b.val if b.val else 1)}[op]
        return [('(%s %s %s)' % (a.desc, op, b.desc), v, a.alg and b.alg, max(a.depth, b.depth), None, True)]

    # ---------- screen ----------
    def screen(self, val):
        # integer relation among 1, x, ..., x^d with tolerance 10^-TOLDIG (WORK_DPS = 60), then residual check.
        # A random relation of height <= 10^4 among <= 9 terms is accidentally this small with negligible
        # probability (expected accidental residual ~ 10^-(4*(d+1)) >= 10^-36).
        tol = mp.mpf(10) ** (-TOLDIG)
        for d in range(1, MAXDEG + 1):
            vec = [val ** k for k in range(d + 1)]
            try:
                p = mp.pslq(vec, tol=tol, maxcoeff=MAXCOEFF, maxsteps=6000)
            except Exception:
                p = None
            if p and p[-1] != 0:
                res = abs(sum(c * v for c, v in zip(p, vec)))
                if res < tol * max(1, max(abs(v) for v in vec)):
                    return p[::-1]
        return None

    def step(self):
        op = self.rng.choices([self.op_inter, self.op_arc_length, self.op_arc_of_length, self.op_box_offset_arc,
                               self.op_field], weights=[30, 25, 25, 12, 8])[0]
        mp.mp.dps = WORK_DPS
        try:
            res = op()
        except (ZeroDivisionError, ValueError, OverflowError, TypeError, mp.libmp.libhyper.NoConvergence):
            return
        except Exception:
            return
        if not res: return
        for item in res:
            desc, val, alg, dep, c = item[:5]
            is_field = len(item) > 5
            if not (mp.isfinite(val) and mp.mpf('1e-8') < abs(val) < 1e4): continue
            rec = {'desc': desc, 'val': mp.nstr(val, 30), 'alg': bool(alg), 'depth': dep, 'op': op.__name__,
                   'kind': c.kind if c is not None else None}
            if not is_field:
                p = self.screen(val)
                rec['poly'] = p
                if p and not alg:
                    rec['HIT'] = True
                    alg = True   # detected algebraic: downstream numbers inherit it, so hits are not re-counted
                self.records.append(rec)
            if dep < MAXDEPTH:
                self.pool.append(Num(val, bool(alg), desc if len(desc) < 300 else desc[:300] + '...', dep))


def main():
    seed, secs, out = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
    ex = Explorer(seed)
    t0 = time.time()
    n = 0
    while time.time() - t0 < secs:
        ex.step(); n += 1
        if n % 25 == 0:
            with open(out, 'w') as f:
                json.dump({'seed': seed, 'steps': n, 'elapsed': time.time() - t0, 'records': ex.records}, f)
    with open(out, 'w') as f:
        json.dump({'seed': seed, 'steps': n, 'elapsed': time.time() - t0, 'records': ex.records}, f)


if __name__ == '__main__':
    main()
