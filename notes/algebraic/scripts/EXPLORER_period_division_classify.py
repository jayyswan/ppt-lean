#!/usr/bin/env python3
"""Summarise EXPLORER_period_division.py runs and classify the algebraic landings.

Usage: python3 EXPLORER_period_division_classify.py pd_*.json > EXPLORER_period_division_2027-01-01.out
"""
import sys, json, re
from fractions import Fraction
from collections import Counter, defaultdict


def parse_word(w):
    m = re.match(r'E\(([-\d.]+),([-\d.]+)\) then (.*)$', w)
    a, b, rest = float(m.group(1)), float(m.group(2)), m.group(3)
    Ls = [tuple(map(float, x.split(','))) for x in re.findall(r'L\[([^\]]*)\]', rest)]
    Os = re.findall(r'O\(([-\d.]+)\)', rest)
    return a, b, Ls, Os


def similarity(L):
    p, q, r, s = L
    return (abs(p - s) < 1e-9 and abs(q + r) < 1e-9) or (abs(p + s) < 1e-9 and abs(q - r) < 1e-9)


def classify(x):
    a, b, Ls, Os = parse_word(x['word'])
    lam = x['lambda']
    single = re.fullmatch(r'(-?\d+)/(\d+)\*Per', lam)
    frac = Fraction(int(single.group(1)), int(single.group(2))) if single else None
    sc = x['start_cos']
    scv = float(Fraction(sc)) if sc not in ('1', '0') else float(sc)
    if '+' in x['lambda'] and (abs(float(x['cos_t1']) - scv) < 1e-20 or abs(float(x['cos_t1']) + scv) < 1e-20):
        return ('Z  the combination equals 0, a full or a half perimeter through the offset identity '
                'Per_d = Per_0 + 2*pi*|d| (start, or its antipode)')
    if abs(a - b) < 1e-9 and all(similarity(L) for L in Ls):
        return 'C  circle (offsets and similarities of a circle are circles): rotation by 2*pi*k/l'
    if frac is not None and frac == Fraction(1, 2):
        return 'S2 half perimeter: every word is centrally symmetric, so the walk ends at the antipode'
    if frac is not None and frac in (Fraction(1, 4), Fraction(3, 4)) and all(L[1] == 0 and L[2] == 0 for L in Ls) \
            and x['start_cos'] in ('1', '0'):
        return 'S4 quarter perimeter from a vertex of an axis-symmetric word (no rotation or shear): ends at the next vertex'
    return 'OTHER'


def main():
    R = []
    for f in sys.argv[1:]:
        R += json.load(open(f))['records']
    print('walks: %d' % len(R))
    print('by kind and l (kind, l, algebraic?):')
    for k, v in sorted(Counter((x['kind'], x['ell'], bool(x['poly'])) for x in R).items()):
        print('   ', k, v)
    nontriv = [x for x in R if x['kind'] != 'circle']
    print('non-circle-kind walks: %d; of them with l = 3 or 5 and a non-half fraction: %d'
          % (len(nontriv), sum(1 for x in nontriv if x['ell'] in (3, 5))))
    tr = [x for x in R if x.get('translate') is not None]
    if tr:
        print('walks with the exact translate test (run B): %d; translate landings: %d; lattice landings: %d; '
              'translate-only: %d; lattice-only: %d' % (
                  len(tr), sum(bool(x['translate']) for x in tr), sum(bool(x['poly']) for x in tr),
                  sum(bool(x['translate']) and not x['poly'] for x in tr),
                  sum(bool(x['poly']) and not x['translate'] for x in tr)))
    groups = defaultdict(list)
    for x in R:
        if x['poly'] or x.get('translate'):
            groups[classify(x)].append(x)
    for k in sorted(groups):
        print('\n== %s : %d' % (k, len(groups[k])))
        for x in groups[k]:
            deg = ('deg %d' % (len(x['poly']) - 1)) if x['poly'] else 'deg ?'
            t = ','.join('E%d:%s' % (h['E_M'], h['frac']) for h in (x.get('translate') or []))
            print('   %s | translate %s | l=%d | %s | start cos %s | %s' % (deg, t or '-', x['ell'], x['lambda'],
                                                                      x['start_cos'], x['word']))


if __name__ == '__main__':
    main()
