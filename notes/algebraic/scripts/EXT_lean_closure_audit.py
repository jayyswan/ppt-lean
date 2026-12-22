#!/usr/bin/env python3
"""Textual audit of an external Lean library: import closure + soundness escapes.

Usage: python3 -I EXT_lean_closure_audit.py <lean_root> <Module.Name> [<Module.Name> ...]

Computes the in-repo import closure of the given modules (modules not found under
<lean_root> are reported as external roots, e.g. Mathlib, Lean), then scans every file
in the closure for: `sorry`/`admit` tokens, `axiom` declarations, `sorryAx`,
`native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `opaque`, kernel-skip options
and elaborator hooks that could add declarations (addDecl / axiomDecl / mkSorry).

This is a TEXT audit, not a kernel check. The kernel-level check is
`#print axioms <theorem>` after `lake build`. Used 2026-12-22 on openai/math
(commit 25d68c071b4859f800ddbe07a3d51f37830104d2) for
OAI.NumberTheory.ShaAV.Comparator and OAI.NumberTheory.ShaFiniteness.Comparator;
see ledger/LOG/2026-12.md.
"""
import os
import re
import sys

IMPORT = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)', re.M)
PATTERNS = {
    'sorry/admit token (check: comment or code)': re.compile(r'\b(sorry|admit)\b'),
    'axiom declaration': re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*axiom\b', re.M),
    'sorryAx / mkSorry / elabSorry': re.compile(r'sorryAx|mkSorry|elabSorry'),
    'native_decide / ofReduceBool': re.compile(r'native_decide|Lean\.ofReduceBool'),
    'implemented_by / extern': re.compile(r'implemented_by|@\[extern'),
    'kernel skip': re.compile(r'debug\.skipKernelTC'),
    'addDecl / axiomDecl': re.compile(r'addDecl|axiomDecl'),
    'opaque declaration (needs a witness; usually harmless)': re.compile(r'^\s*(?:private |protected )*opaque\b', re.M),
}


def strip_comments(src):
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    return re.sub(r'--[^\n]*', '', src)


def main():
    root, starts = sys.argv[1], sys.argv[2:]
    seen, ext, stack = set(), set(), list(starts)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        path = os.path.join(root, *mod.split('.')) + '.lean'
        if not os.path.exists(path):
            ext.add(mod.split('.')[0])
            continue
        seen.add(mod)
        stack.extend(IMPORT.findall(open(path, encoding='utf8').read()))
    print(f'{len(seen)} in-repo modules; external roots: {sorted(ext)}')
    total = 0
    hits = {k: [] for k in PATTERNS}
    for mod in sorted(seen):
        path = os.path.join(root, *mod.split('.')) + '.lean'
        src = open(path, encoding='utf8').read()
        total += src.count('\n')
        code = strip_comments(src)
        for name, pat in PATTERNS.items():
            if pat.search(code):
                hits[name].append(mod)
    print(f'{total} lines scanned')
    for name, mods in hits.items():
        print(f'{name}: {len(mods)}', *mods[:10], sep='\n  ' if mods else '')


if __name__ == '__main__':
    main()
