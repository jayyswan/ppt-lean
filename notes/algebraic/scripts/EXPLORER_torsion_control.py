#!/usr/bin/env python3
"""Positive control for EXPLORER_period_division.py: genuine elliptic torsion landings.

On the ellipse (a cos t, b sin t) the speed cover is E: w^2 = a^2 sin^2 t + b^2 cos^2 t (genus 1), and dt/w is its
holomorphic differential. Walking the fraction k/l of the period of dt/w (instead of ds = w dt) from a point R lands
exactly on the torsion translate R + t_k, an algebraic point. This checks that the lattice test of
EXPLORER_period_division.py detects such landings at the heights that actually occur (same walk and test code).
Not a construction: dt/w is not an arc-length element of a drawable curve here.

Usage: python3 EXPLORER_torsion_control.py > EXPLORER_torsion_control.out
"""
import sys, random
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import mpmath as mp
import EXPLORER_period_division as PD


class Holo(PD.Word):
    def speed(self, t):
        a, b = self.a, self.b
        return 1 / mp.sqrt(a * a * mp.sin(t) ** 2 + b * b * mp.cos(t) ** 2)


rng = random.Random(5)
found = tot = 0
for trial in range(12):
    a, b = rng.choice(PD.RATS), rng.choice(PD.RATS)
    if a == b:
        continue
    w = Holo(a, b, [])
    ell = rng.choice([3, 3, 5])
    k = rng.randint(1, ell - 1)
    sp, sq = rng.choice(PD.STARTS[2:])
    mp.mp.dps = PD.DPS
    per = w.perimeter()
    t1 = PD.walk(w, mp.acos(mp.mpf(sp) / sq), k * per / ell)
    rel = PD.lll_relation(mp.cos(t1))
    tot += 1; found += bool(rel)
    print('a=%s b=%s l=%d k=%d start cos=%d/%d -> %s' % (mp.nstr(a, 4), mp.nstr(b, 4), ell, k, sp, sq,
          'degree %d, max coeff 10^%.1f' % (len(rel) - 1, mp.log10(max(abs(c) for c in rel))) if rel else 'NOT DETECTED'))
print('detected %d of %d torsion landings' % (found, tot))
