#!/usr/bin/env python3
"""Compare, declaration by declaration, the statement-only challenge for Sha finiteness with the
definitions the solution module actually uses (audit of Elliptic Shifts, 2026-12-23).

Usage:  python3 -I AUDIT_es_lean_statement.py <lean_root>

Reads (no execution):
  challenge : ComparatorChallenges/ShaAV.lean
  solution  : OAI/NumberTheory/ShaCohomology.lean, OAI/NumberTheory/ShaAV/Statement/AbVar.lean,
              OAI/NumberTheory/ShaAV/Comparator.lean
For each declaration that the theorem statement `SAV.AbVar.finite_tateShafarevich` depends on, the
block of source text is extracted (from its header line to the next top-level command) and compared
after whitespace normalisation.  The proof body of the theorem itself is excluded (the challenge
has `sorry`).  This is a text comparison; the Comparator tool does the real check on elaborated terms.
"""
import os
import re
import sys

HEADS = [
    ('ContinuousCohomology.tateShafarevich', r'noncomputable def tateShafarevich \{K'),
    ('SAV.AbVar (structure)', r'structure AbVar '),
    ('attribute line', r'attribute \[instance\] AbVar\.proper'),
    ('SAV.spec', r'abbrev spec '),
    ('SAV.specMap', r'def specMap '),
    ('IsCommMonObj instance', r'instance : IsCommMonObj A\.sch'),
    ('SAV.AbVar.Point', r'def Point '),
    ('AddCommGroup instance', r'instance : AddCommGroup \(A\.Point R\)'),
    ('SAV.AbVar.map', r'def map \(f : R'),
    ('local TopologicalSpace instance', r'local instance : TopologicalSpace'),
    ('local DiscreteTopology instance', r'local instance : DiscreteTopology \(A\.Point'),
    ('SAV.AbVar.galoisRepresentation', r'def galoisRepresentation '),
    ('SAV.AbVar.tateShafarevich', r'def tateShafarevich \[NumberField k\]'),
    ('finite_tateShafarevich (statement only)', r'theorem finite_tateShafarevich '),
]
STOP = re.compile(r'\n(?=(?:/--|@\[|attribute |abbrev |def |noncomputable def |structure |instance |local instance |'
                  r'theorem |lemma |private |variable |namespace |end |open |section|noncomputable section|$))')


def block(src, head):
    m = re.search(head, src)
    if not m:
        return None
    rest = src[m.start():]
    s = STOP.search(rest, 1)
    text = rest if s is None else rest[:s.start()]
    if head.startswith('theorem'):
        text = text.split(':= by')[0]
    return ' '.join(text.split())


def main():
    root = sys.argv[1]
    rd = lambda p: open(os.path.join(root, p), encoding='utf8').read()
    chal = rd('ComparatorChallenges/ShaAV.lean')
    sol = '\n'.join(rd(p) for p in ['OAI/NumberTheory/ShaCohomology.lean',
                                     'OAI/NumberTheory/ShaAV/Statement/AbVar.lean',
                                     'OAI/NumberTheory/ShaAV/Comparator.lean'])
    ok = True
    for name, head in HEADS:
        a, b = block(chal, head), block(sol, head)
        same = a is not None and a == b
        ok &= same
        print(f'{"SAME " if same else "DIFF "} {name}')
        if not same:
            print('   challenge:', a)
            print('   solution :', b)
    # section variables in force (they can change a statement if used)
    for lab, src in [('challenge', chal), ('solution AbVar.lean', rd('OAI/NumberTheory/ShaAV/Statement/AbVar.lean')),
                     ('solution Comparator.lean', rd('OAI/NumberTheory/ShaAV/Comparator.lean'))]:
        print(f'variables in {lab}:', [' '.join(v.split()) for v in re.findall(r'^variable[^\n]*(?:\n  [^\n]*)*', src, re.M)])
    print('permitted axioms (ShaAV.json):', re.findall(r'"permitted_axioms":\s*\[([^\]]*)\]', rd('ComparatorChallenges/ShaAV.json'), re.S)[0].split())
    print('ALL LISTED DECLARATIONS TEXTUALLY IDENTICAL:', ok)


if __name__ == '__main__':
    main()
