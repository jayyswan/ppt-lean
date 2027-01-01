#!/usr/bin/env python3
"""Summarise and classify the hits of EXPLORER_random_constructions.py runs.

Usage: python3 EXPLORER_classify.py run_*.json > EXPLORER_pilot_2027-01-01.out

A HIT is an output that passed through a transcendental step (alg=False) and satisfies a verified integer
polynomial of degree <= 8, height <= 10^4. Each hit is put in the first matching catalogued class; the rules
look only at the outermost operation and its curve, so every class assignment was also checked by hand
(see Explorer-Pilot-2027-01-01.md §3). Anything unmatched is printed in full under OTHER.
"""
import sys, json, re
from collections import Counter, defaultdict


def outer_curve(desc):
    # curve description inside the outermost readout bracket
    m = re.match(r'^(arc_length|box_[xy]\[arc_of_length|box_x\[offset arc of|[xy]_inter)\[?\(?(.*)$', desc)
    return m.group(2) if m else desc


def classify(r):
    d = r['desc']
    body = outer_curve(d)
    head = body[:60]
    if r['op'] in ('op_arc_length', 'op_arc_of_length'):
        if re.match(r'^(\w+\()*line\(', body) or re.match(r'^(\w+\()*offset\((\w+\()*line\(', body):
            return 'L  line or offset of a line (length = distance; rectifiable, trivially)'
        if 'PHcubic' in head:
            return 'PH Pythagorean-hodograph cubic (rectifiable, Toolkit Escape §2 (a))'
        if re.search(r'x\^3/2|x\^2/3', head) and 'offset' not in head.split('power')[0]:
            return 'N  semicubical parabola (rectifiable, Toolkit Escape §2 (a))'
    if r['op'] == 'op_inter' and 'exp2' in d and len(r['poly']) == 2:
        return 'X  2^x meets an algebraic curve at a rational point (Part (B); Gelfond-Schneider forces x rational)'
    if r['op'] == 'op_arc_of_length':
        m = re.search(r'len \[?arc_length\[(?:rot\()?(\w+)', d)
        if m and body.split('(')[0] in ('tx', 'ty', 'rot') and m.group(1) in body[:40]:
            return 'R  length measured on an isometric copy of the same curve, laid from the same parameter (R6 §2.1)'
    if r['op'] == 'op_box_offset_arc':
        if d.endswith('at endpoint]'):
            return 'E  box extreme attained at an arc endpoint (value algebraic if that endpoint is; flag was conservative)'
        return 'B  box extreme at an interior critical point'
    return 'OTHER'


def main():
    recs, steps = [], 0
    for f in sys.argv[1:]:
        d = json.load(open(f))
        steps += d['steps']
        recs += d['records']
    nonalg = [r for r in recs if not r['alg']]
    hits = [r for r in recs if r.get('HIT')]
    print('runs: %d  steps: %d  screened outputs: %d  transcendental-step outputs: %d  hits: %d'
          % (len(sys.argv) - 1, steps, len(recs), len(nonalg), len(hits)))
    print('transcendental-step outputs by readout:', dict(Counter(r['op'] for r in nonalg)))
    print('transcendental-step outputs by outer curve kind:', dict(Counter(r['kind'] for r in nonalg)))
    alg_found = [r for r in recs if r['alg'] and r.get('poly')]
    print('algebraic-by-construction outputs: %d, of which degree<=8/height<=1e4 detected: %d'
          % (sum(r['alg'] for r in recs), len(alg_found)))
    print('  degrees detected:', dict(Counter(len(r['poly']) - 1 for r in alg_found)))
    groups = defaultdict(list)
    for r in hits:
        groups[classify(r)].append(r)
    for k in sorted(groups):
        print('\n== %s : %d' % (k, len(groups[k])))
        for r in groups[k]:
            print('  ', r['poly'], '|', r['desc'][:400])


if __name__ == '__main__':
    main()
