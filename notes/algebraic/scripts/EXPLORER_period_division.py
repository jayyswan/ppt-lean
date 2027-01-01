#!/usr/bin/env python3
"""Targeted explorer: remainder-cancelling period division on iterated offset/affine words of an ellipse.

Write-up: notes/algebraic/Explorer-Pilot-2027-01-01.md §6 (targeted runs).

Special-structure hypothesis tested
-----------------------------------
Wall-Toolkit-Escape §6 leaves open the (BP) l-descent problem: is there a drawable curve whose arc-length
differential descends along [l] on an elliptic quotient (Lemma D)? If so, walking a rational fraction k/l of a
perimeter ("division of periods", mechanisms M1/M3 of Toolkit Escape §0) would land on a torsion translate of the
start point, i.e. on an ALGEBRAIC point, creating l-torsion data. Theorem B excludes this for base curves, their
affine images and one offset (deg f bounded); iterated offset-then-affine words (L o O o ... o E) are not excluded.

Construction (all legal in Pptc/Defs.lean): base ellipse (a cos t, b sin t), a word of linear maps L (rational
2x2 matrices, realised by rotate/scale_x/scale_y) and offsets O_d (rational d, kept regular: 1 - d*kappa > 0.2).
The word is a closed convex-or-not regular curve; its perimeter and the perimeters of the words obtained by
setting some offsets to zero are arc_length values of drawable closed curves (constructible). From a constructible
start point (base parameter with rational cos/sin), lay the length

    lambda = sum_j (k_j / l) * Per_j   (+ m * pi / l for offset words, since offsets change perimeters by 2*pi*d)

with arc_of_length, and test whether the endpoint is algebraic: its base parameter t1 has cos t1 algebraic iff the
endpoint is algebraic (the word map is algebraic with rational data). Test: LLL on 1, c, ..., c^DEG at DPS digits.

Speed formula (no symbolic algebra needed). With base velocity e'(t) and det(e', e'') = a*b, after a word the
velocity is phi(t) * M e'(t), where M is the product of the linear maps and phi the product of the offset factors.
An offset by d multiplies phi by (1 - d*kappa), kappa = det(M) * a*b / (phi * |M e'|^3) (left normal convention;
the sign of d chooses the side). Speed = phi * |M e'|.

Controls: circles (a = b, no offsets) land on rotations (positive); l = 2 on centrally symmetric words lands on the
antipode (positive); base ellipses and words covered by Theorem B (negative: no landing expected).

Usage: python3 EXPLORER_period_division.py SEED SECONDS OUTFILE [mixed|long]
(mode 'long': words of 3-4 offset-then-linear pairs, l = 3 only, plus circle controls)
"""
import sys, time, random, json, itertools
import mpmath as mp
import flint

import os
# Run A (2027-01-01 01:56-02:50 UTC): DPS 330, lattices (24, 10^11) and (12, 10^22), no translate test.
# Run B: PD_PRESET=B -> DPS 100, lattices (6, 10^8) and (3, 10^16), plus the exact translate test.
PRESET = os.environ.get('PD_PRESET', 'A')
DPS = 330 if PRESET == 'A' else 100
LATTICES = ((24, 11), (12, 22)) if PRESET == 'A' else ((6, 8), (3, 16))
# A lattice (d, h) is meaningful only if (d + 1) * h < PREC_DIGITS: an accidental short vector has entries about
# 10^(PREC_DIGITS / (d + 1)), which must exceed the height bound 10^h. Run A: 25*11 = 275, 13*22 = 286 < 300.
# Run B: 7*8 = 56, 4*16 = 64 < 70.
DEG = 24
MAXLOG10 = 11          # accept relations with coefficients < 10^MAXLOG10
PREC_DIGITS = DPS - 30 # scaling used in the lattice
RES_DIGITS = DPS - 80  # residual must be < 10^-RES_DIGITS
TRANSLATE_DIGITS = 40  # translate test: |U/per - j/m| < 10^-40
MODE = 'mixed'

RATS = [mp.mpf(p) / q for p, q in [(1, 1), (2, 1), (3, 1), (1, 2), (3, 2), (2, 3), (1, 3), (5, 2), (3, 4), (4, 3)]]
STARTS = [(1, 0), (0, 1), (3, 5), (5, 13), (-3, 5), (8, 17), (-7, 25)]   # (p,q): cos t0 = p/q (sin > 0); (1,0),(0,1) exact


def lll_relation(x):
    """Two lattice tests (see LATTICES)."""
    global DEG, MAXLOG10
    for DEG, MAXLOG10 in LATTICES:
        r = _lll_relation(x)
        if r:
            return r
    return None


def _lll_relation(x):
    """Smallest integer polynomial (deg <= DEG) with small coefficients vanishing at x, or None."""
    S = mp.mpf(10) ** PREC_DIGITS
    rows = []
    pw = mp.mpf(1)
    for i in range(DEG + 1):
        row = [0] * (DEG + 1)
        row[i] = 1
        row.append(int(mp.nint(pw * S)))
        rows.append(row)
        pw *= x
    M = flint.fmpz_mat(rows).lll()
    best = None
    for r in range(M.nrows()):
        coeffs = [int(M[r, j]) for j in range(DEG + 1)]
        if not any(coeffs):
            continue
        if max(abs(c) for c in coeffs) >= 10 ** MAXLOG10:
            continue
        val = mp.fsum(c * x ** i for i, c in enumerate(coeffs))
        if abs(val) < mp.mpf(10) ** (-RES_DIGITS):
            best = coeffs
            break
    if best is None:
        return None
    # reduce to the irreducible factor vanishing at x
    P = flint.fmpz_poly(best)
    fac = P.factor()[1]
    for f, _ in fac:
        cs = [int(c) for c in f.coeffs()]
        if abs(mp.fsum(c * x ** i for i, c in enumerate(cs))) < mp.mpf(10) ** (-RES_DIGITS + 20):
            return cs
    return best


class Word:
    def __init__(self, a, b, ops):
        self.a, self.b, self.ops = a, b, ops

    def desc(self):
        parts = []
        for op in self.ops:
            if op[0] == 'L':
                parts.append('L[%s]' % ','.join(mp.nstr(v, 4) for v in op[1]))
            else:
                parts.append('O(%s)' % mp.nstr(op[1], 4))
        return 'E(%s,%s) then %s' % (mp.nstr(self.a, 4), mp.nstr(self.b, 4), ' '.join(parts) or 'nothing')

    def speed_and_min_factor(self, t):
        a, b = self.a, self.b
        ex, ey = -a * mp.sin(t), b * mp.cos(t)
        m11, m12, m21, m22 = 1, 0, 0, 1
        phi = mp.mpf(1)
        minf = mp.mpf(10)
        for op in self.ops:
            if op[0] == 'L':
                p, q, r, s = op[1]
                m11, m12, m21, m22 = p * m11 + q * m21, p * m12 + q * m22, r * m11 + s * m21, r * m12 + s * m22
            else:
                d = op[1]
                vx, vy = m11 * ex + m12 * ey, m21 * ex + m22 * ey
                nv = mp.sqrt(vx * vx + vy * vy)
                det = m11 * m22 - m12 * m21
                kappa = det * a * b / (phi * nv ** 3)
                f = 1 - d * kappa
                minf = min(minf, f)
                phi = phi * f
        vx, vy = m11 * ex + m12 * ey, m21 * ex + m22 * ey
        return phi * mp.sqrt(vx * vx + vy * vy), minf

    def speed(self, t):
        return self.speed_and_min_factor(t)[0]

    def matrices(self):
        """Distinct linear parts M occurring in the word (identity, every prefix product): each gives an elliptic
        curve E_M: w^2 = |M e'(t)|^2, a quotient of the speed cover's function field tower."""
        Ms = [(mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(1))]
        m11, m12, m21, m22 = Ms[0]
        for op in self.ops:
            if op[0] == 'L':
                p, q, r, s_ = op[1]
                m11, m12, m21, m22 = p * m11 + q * m21, p * m12 + q * m22, r * m11 + s_ * m21, r * m12 + s_ * m22
                key = (m11, m12, m21, m22)
                if not any(all(abs(u - v) < 1e-20 for u, v in zip(key, M)) for M in Ms):
                    Ms.append(key)
        return Ms

    def regular(self):
        mp.mp.dps = 15
        ok = all(self.speed_and_min_factor(2 * mp.pi * k / 400)[1] > 0.2 for k in range(400))
        return ok

    def perimeter(self):
        """Trapezoid rule on the period (spectrally accurate); doubled until stable."""
        N = 256
        prev = None
        while True:
            h = 2 * mp.pi / N
            val = h * mp.fsum(self.speed(h * k) for k in range(N))
            if prev is not None and abs(val - prev) < mp.mpf(10) ** (-mp.mp.dps + 15):
                return val
            prev = val
            N *= 2
            if N > 2 ** 15:
                return None


def translate_test(word, t0, t1):
    """For each E_M: is U = int_{t0}^{t1} dt/|M e'| a rational multiple j/m (m <= 60) of the real period of dt/|M e'|?
    If so the endpoint is the torsion translate R + t_{j/m} on E_M: an algebraic point (height-free test)."""
    a, b = word.a, word.b
    hits = []
    for idx, (m11, m12, m21, m22) in enumerate(word.matrices()):
        def hol(t):
            ex, ey = -a * mp.sin(t), b * mp.cos(t)
            return 1 / mp.sqrt((m11 * ex + m12 * ey) ** 2 + (m21 * ex + m22 * ey) ** 2)
        N = 256; prev = None
        while True:
            h = 2 * mp.pi / N
            per = h * mp.fsum(hol(h * k) for k in range(N))
            if prev is not None and abs(per - prev) < mp.mpf(10) ** (-mp.mp.dps + 15):
                break
            prev = per; N *= 2
            if N > 2 ** 15:
                break
        U = mp.quad(hol, mp.linspace(t0, t1, 9))
        x = (U / per) % 1
        best = None
        for m in range(1, 61):
            j = int(mp.nint(x * m))
            if abs(x - mp.mpf(j) / m) < mp.mpf(10) ** (-TRANSLATE_DIGITS):
                best = (j % m, m); break
        if best:
            hits.append({'E_M': idx, 'M': [mp.nstr(v, 5) for v in (m11, m12, m21, m22)], 'frac': '%d/%d' % best})
    return hits


def walk(word, t0, lam):
    """Solve int_{t0}^{t1} speed = lam for t1 by Newton with increasing precision."""
    # coarse bracket at low precision
    mp.mp.dps = 20
    lo, hi = t0, t0 + 2 * mp.pi
    F = lambda t: mp.quad(word.speed, [t0, t]) - lam
    for _ in range(50):
        mid = (lo + hi) / 2
        if F(mid) > 0:
            hi = mid
        else:
            lo = mid
    t = (lo + hi) / 2
    for dps in [d for d in (40, 80, 160) if d < DPS] + [DPS]:
        mp.mp.dps = dps
        t = mp.mpf(t)
        for _ in range(3):
            f = mp.quad(word.speed, mp.linspace(t0, t, 5)) - lam
            t = t - f / word.speed(t)
    mp.mp.dps = DPS
    f = mp.quad(word.speed, mp.linspace(t0, t, 9)) - lam
    if abs(f) > mp.mpf(10) ** (-DPS + 40):
        return None
    return t


def random_word(rng, kind):
    a = rng.choice(RATS); b = rng.choice(RATS)
    if kind == 'circle':
        return Word(a, a, [])
    if kind == 'ellipse':
        return Word(a, b, [])
    def L():
        while True:
            m = [mp.mpf(rng.choice([-2, -1, 0, 1, 1, 2, 3])) / rng.choice([1, 1, 2, 3]) for _ in range(4)]
            if m[0] * m[3] - m[1] * m[2] != 0:
                return ('L', tuple(m))
    def O():
        return ('O', mp.mpf(rng.choice([1, -1, 1, 2, -2, 3])) / rng.choice([2, 3, 4, 5, 6, 8]))
    if kind == 'thmB':     # affine image then one offset: covered by Theorem B
        return Word(a, b, [L(), O()])
    if kind == 'long':     # 3-4 offset-then-linear pairs: larger deg f, aimed at l = 3 descent
        ops = []
        for _ in range(rng.choice([3, 3, 4])):
            ops += [('O', mp.mpf(rng.choice([1, -1])) / rng.choice([6, 8, 10, 12])), L()]
        return Word(a, b, ops)
    # new words: at least one linear map after an offset
    n = rng.choice([2, 3, 3, 4])
    while True:
        ops = [rng.choice([L, O])() for _ in range(n)]
        s = ''.join(o[0] for o in ops)
        if 'OL' in s:
            return Word(a, b, ops)


def sub_words(word):
    """Words obtained by deleting a nonempty proper subset of the offsets (all drawable closed curves)."""
    idx = [i for i, op in enumerate(word.ops) if op[0] == 'O']
    out = []
    for r in range(1, len(idx) + 1):
        for drop in itertools.combinations(idx, r):
            out.append(Word(word.a, word.b, [op for i, op in enumerate(word.ops) if i not in drop]))
    return out


def experiment(rng, kind):
    w = random_word(rng, kind)
    if not w.regular():
        return []
    mp.mp.dps = DPS
    per = w.perimeter()
    if per is None:
        return []
    pers = [('Per', per)]
    for j, sw in enumerate(sub_words(w)):
        if sw.regular():
            mp.mp.dps = DPS
            p = sw.perimeter()
            if p is not None:
                pers.append(('Per_sub%d' % j, p))
    has_off = any(op[0] == 'O' for op in w.ops)
    if has_off:
        pers.append(('pi', +mp.pi))
    out = []
    ell = rng.choice([2, 3, 3, 3, 4, 5, 5]) if kind != 'circle' else rng.choice([3, 5, 7, 9, 11, 17])
    if kind == 'long':
        ell = 3
    for trial in range(3):
        ks = [rng.randint(-(ell - 1), ell - 1) for _ in pers]
        if trial == 0 or len(pers) == 1:
            ks = [rng.randint(1, ell - 1)] + [0] * (len(pers) - 1)
        lam = mp.fsum(k * p for k, (_, p) in zip(ks, pers)) / ell
        if not (mp.mpf(10) ** -20 < lam < per):   # runs of 2027-01-01 used 0 < lam (one lam = 0 case, class Z)
            continue
        sp, sq = rng.choice(STARTS)
        if (sp, sq) == (1, 0):
            t0 = mp.mpf(0)
        elif (sp, sq) == (0, 1):
            t0 = mp.pi / 2
        else:
            t0 = mp.acos(mp.mpf(sp) / sq)
        mp.mp.dps = DPS
        t1 = walk(w, t0, lam)
        if t1 is None:
            continue
        c = mp.cos(t1)
        rel = lll_relation(c)
        trans = translate_test(w, t0, t1) if PRESET == 'B' else None
        out.append({'kind': kind, 'word': w.desc(), 'ell': ell,
                    'lambda': ' + '.join('%d/%d*%s' % (k, ell, n) for k, (n, _) in zip(ks, pers) if k),
                    'start_cos': {(1, 0): '1', (0, 1): '0'}.get((sp, sq), '%d/%d' % (sp, sq)), 'cos_t1': mp.nstr(c, 25),
                    'poly': rel, 'translate': trans})
    return out


def main():
    global MODE
    seed, secs, outf = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
    MODE = sys.argv[4] if len(sys.argv) > 4 else 'mixed'
    rng = random.Random(seed)
    t0 = time.time()
    recs = []
    while time.time() - t0 < secs:
        kind = rng.choices(['circle', 'ellipse', 'thmB', 'new'], weights=[1, 1, 1, 7])[0] if MODE == 'mixed' \
            else rng.choices(['circle', 'long'], weights=[1, 9])[0]
        try:
            recs += experiment(rng, kind)
        except (ZeroDivisionError, ValueError, mp.libmp.libhyper.NoConvergence):
            pass
        with open(outf, 'w') as f:
            json.dump({'seed': seed, 'elapsed': time.time() - t0, 'records': recs}, f)


if __name__ == '__main__':
    main()
