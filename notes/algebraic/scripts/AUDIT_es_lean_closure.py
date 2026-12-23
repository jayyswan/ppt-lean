#!/usr/bin/env python3
"""Independent text audit of an external Lean library's import closure (audit of Elliptic Shifts, 2026-12-23).

Usage:  python3 -I AUDIT_es_lean_closure.py <lean_root> <Module.Name> [<Module.Name> ...]

Written for notes/algebraic/Audit-Elliptic-Shifts.md §3, as a second, stricter pass after
notes/algebraic/scripts/EXT_lean_closure_audit.py.  Differences from that script:
  * a small lexer strips NESTED block comments (Lean 4 block comments nest), line comments,
    string literals, raw strings and char literals before scanning, so that `sorry` inside a
    docstring is not counted and `sorry` after a nested comment is not missed;
  * more escape hatches are scanned for (decide +native, ofReduceNat, trustCompiler, unsafe,
    partial, macro/elab/syntax definers, run_cmd/#eval/initialize, environment mutation);
  * every `set_option` name used in the closure is listed;
  * every non-OAI import root is listed with the number of importing files, so that a dependency on
    a patched package (lean/patches/*) would be visible.

This is a TEXT audit.  It cannot replace `lake build` + `#print axioms` or the Comparator run that the
external repository prescribes (lean/ComparatorChallenges/README.md).  It reads files only.
"""
import os
import re
import sys
from collections import defaultdict

IMPORT = re.compile(
    r'^[ \t]*(?:public[ \t]+|private[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?([\w.«»\']+)',
    re.M)


def strip(src):
    """Remove comments (nested /- -/ and --), string literals, raw strings and char literals."""
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith('/-', i):
                    depth, i = depth + 1, i + 2
                elif src.startswith('-/', i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(' ')
            continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            continue
        m = re.match(r'r(#*)"', src[i:i + 40])
        if m and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in '_.\'')):
            close = '"' + m.group(1)
            j = src.find(close, i + len(m.group(0)))
            i = n if j < 0 else j + len(close)
            out.append(' "" ')
            continue
        if c == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == '\\' else 1
            i += 1
            out.append(' "" ')
            continue
        if c == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in '_.\'!?')):
            m = re.match(r"'(\\.[^']*|[^'\\])'", src[i:i + 12])
            if m:
                i += len(m.group(0))
                out.append(" 'c' ")
                continue
        out.append(c)
        i += 1
    return ''.join(out)


MODS = r'(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public|meta)\s+)*'
PATTERNS = {
    'sorry / admit token': r'(?<![\w.])(?:sorry|admit)(?![\w\'])',
    'axiom declaration': r'(?:^|\n)[ \t]*' + MODS + r'axiom\b',
    'opaque declaration': r'(?:^|\n)[ \t]*' + MODS + r'opaque\b',
    'unsafe keyword': r'(?<![\w.])unsafe(?![\w\'])',
    'partial def': r'(?<![\w.])partial\s+def\b',
    'implemented_by / extern': r'implemented_by|@\[\s*extern',
    'native evaluation (native_decide, decide +native, ofReduceBool/Nat, trustCompiler)':
        r'native_decide|\+native|ofReduceBool|ofReduceNat|reduceBool|reduceNat|trustCompiler',
    'kernel skip / debug options': r'debug\.skipKernelTC|skipKernelTC|Kernel\.(?:enableDiag|set)',
    'environment mutation / axiom or sorry constructors':
        r'addDecl|addAndCompile|axiomDecl|mkSorry|sorryAx|elabSorry|addDeclCore|modifyEnv|setEnv|unsafeCast',
    'metaprogram definers (elab/macro/syntax/*_rules)':
        r'(?:^|\n)[ \t]*' + MODS + r'(?:elab|macro|syntax|macro_rules|elab_rules|declare_syntax_cat)\b',
    'command-time code (run_cmd/run_elab/run_meta/#eval/initialize)':
        r'(?<![\w.])(?:run_cmd|run_elab|run_meta|#eval|initialize|builtin_initialize)(?![\w\'])',
}
PATTERNS = {k: re.compile(v) for k, v in PATTERNS.items()}
SETOPT = re.compile(r'set_option\s+([\w.]+)')


def main():
    root, starts = sys.argv[1], sys.argv[2:]
    seen, ext, stack = set(), defaultdict(set), list(starts)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        path = os.path.join(root, *mod.split('.')) + '.lean'
        if not os.path.exists(path):
            ext[mod.split('.')[0]].add(mod)
            continue
        seen.add(mod)
        src = open(path, encoding='utf8').read()
        # imports must precede the first command; scanning the stripped header is enough
        stack.extend(IMPORT.findall(strip(src)))
    print(f'in-repo modules in closure: {len(seen)}')
    print('external import roots (root: number of distinct modules imported):')
    for r in sorted(ext):
        print(f'  {r}: {len(ext[r])}')
    lines = 0
    hits = defaultdict(list)
    opts = defaultdict(int)
    for mod in sorted(seen):
        path = os.path.join(root, *mod.split('.')) + '.lean'
        src = open(path, encoding='utf8').read()
        lines += src.count('\n')
        code = strip(src)
        for name, pat in PATTERNS.items():
            for m in pat.finditer(code):
                ln = code.count('\n', 0, m.start()) + 1
                snippet = code[m.start():m.start() + 90].strip().splitlines()[0] if code[m.start():].strip() else ''
                hits[name].append(f'{mod}:{ln}: {snippet}')
        for m in SETOPT.finditer(code):
            opts[m.group(1)] += 1
    print(f'lines scanned: {lines}')
    for name in PATTERNS:
        hs = hits[name]
        print(f'\n[{name}] {len(hs)} hit(s)')
        for h in hs[:40]:
            print('   ', h)
        if len(hs) > 40:
            print(f'    ... {len(hs) - 40} more')
    print('\nset_option names used (count):')
    for o in sorted(opts):
        print(f'  {o}: {opts[o]}')


if __name__ == '__main__':
    main()
