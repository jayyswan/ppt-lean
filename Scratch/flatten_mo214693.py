#!/usr/bin/env python3
"""Flatten (and optionally golf) the Mo214693Skel module chain into ONE lefttosolve submission file.

Usage (from C:\\dev\\Powerpoint\\lean\\pptc, plain python is fine, no third-party packages):

    python -I Scratch/flatten_mo214693.py --tier 1          # safe: LF, strip comments/blank lines
    python -I Scratch/flatten_mo214693.py --tier 2          # + rename declared global names
    python -I Scratch/flatten_mo214693.py --tier 3          # + rename h* local hypothesis names

Writes into Scratch/Mo214693-flat/ :
    mo-214693.lean            the SUBMISSION file (first line: import OMAStatements.S_mo_214693)
    mo-214693.localtest.lean  same body, but with a local stub of the upstream statement instead of the
                              OMAStatements import, so it compiles here:
                                  lake env lean Scratch/Mo214693-flat/mo-214693.localtest.lean
    report.json               byte counts per stage

The readable modules in Scratch/Mo214693Skel stay the source of truth; never edit the flat files.
Golfing is purely mechanical and re-checked by compiling the local test file. Every tier is a
consistent identifier renaming or whitespace/comment removal; if the compile breaks at a tier,
lower the tier and look at the first error.
"""
import argparse
import collections
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # .../pptc
SRC = os.path.join(ROOT, "Scratch", "Mo214693Skel")
OUT = os.path.join(ROOT, "Scratch", "Mo214693-flat")
MATHLIB = os.path.join(ROOT, ".lake", "packages", "mathlib", "Mathlib")
CACHE = os.path.join(OUT, "mathlib_names.json")

# Import order of the chain (each file imports the previous one).
ORDER = ["Witness", "Local", "Bridge", "LocalClaim", "WGroup", "DArith", "VMoves", "FrobLift",
         "Commutator", "RadicalCriterion", "Mod9", "Final"]

STUB = """import Mathlib

namespace OMA.S_mo_214693

def trinomialRoots : Set ℂ :=
  {z : ℂ | ∃ (A B C : ℚ) (n m : ℕ), m ≤ n ∧
    (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B * Polynomial.X ^ m + Polynomial.C C
      : Polynomial ℚ) ≠ 0 ∧
    Polynomial.aeval z
      (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B * Polynomial.X ^ m + Polynomial.C C
        : Polynomial ℚ) = 0}

theorem main : IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots) := by
  sorry

end OMA.S_mo_214693
"""

FINAL_THEOREM = "theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214693.main) := Mo214693Skel.disproof\n"

SUBST = "OMAStatements.S_mo_214693"


def strip_comments(s):
    """Remove block comments (nested, incl. doc comments) and line comments, but keep full-line
    `-- Source:` credit comments (the wiki asks for them). No double quotes exist in the sources,
    so no string-literal handling is needed (checked below)."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            i += 1
            continue
        if s.startswith("--", i):
            j = s.find("\n", i)
            j = n if j < 0 else j
            ls = s.rfind("\n", 0, i) + 1
            if s[ls:i].strip() == "" and re.match(r"--\s*Source:", s[i:j]):
                out.append(s[i:j])
            i = j
            continue
        out.append(s[i])
        i += 1
    return "".join(out)


def clean_lines(s):
    lines = [ln.rstrip() for ln in s.split("\n")]
    return "\n".join(ln for ln in lines if ln.strip()) + "\n"


ID = r"[^\W\d][\w'!?₀-₉ₐ-ₜ]*"
ID_RE = re.compile(ID + r"(?:\." + ID + r")*", re.UNICODE)
DECL_RE = re.compile(r"\b(?:theorem|lemma|def|abbrev)\s+(" + ID + r"(?:\." + ID + r")*)", re.UNICODE)

LEAN_KW = set("""theorem lemma def abbrev instance structure inductive class namespace section end open variable
universe by fun have show from at with using intro intros exact apply refine rcases obtain rintro cases
induction simp simpa rw rewrite field_simp ring nlinarith linarith positivity omega norm_num push_cast
exact_mod_cast calc let set match if then else do in Type Prop Sort private noncomputable protected scoped
import only this True False where deriving extends mutual termination_by decreasing_by nomatch nofun fun
at to of is as for ext use specialize contrapose by_contra by_cases rename_i subst unfold change
constructor left right exfalso trivial rfl sorry decide aesop ring_nf abel group gcongr bound lift
generalize clear revert split nth_rewrite congr funext symm trans first try repeat all_goals any_goals
focus case next skip done sub_assoc haveI letI exactI hint have? exact? apply? rw? simp? hole""".split())


def mathlib_names():
    if os.path.exists(CACHE):
        return set(json.load(open(CACHE, encoding="utf-8")))
    names = set()
    pat = (r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|axiom|opaque)\s+"
           r"(?:@\[[^\]]*\]\s*)?(?:protected\s+|private\s+|nonrec\s+|noncomputable\s+)*([\w'.!?]+)")
    out = subprocess.run(["rg", "-o", "-N", "--no-filename", "-g", "*.lean", pat, "-r", "$1", MATHLIB],
                         capture_output=True, text=True, encoding="utf-8", timeout=900).stdout
    for ln in out.splitlines():
        names.update(ln.split("."))
    # also structure fields / binder-ish words: every identifier that appears in a `theorem` signature is
    # too much; the compile check catches the rest.
    os.makedirs(OUT, exist_ok=True)
    json.dump(sorted(names), open(CACHE, "w", encoding="utf-8"))
    return names


def fresh_names(forbidden):
    """Short fresh identifiers that contain a digit (so they can never be keywords/tactics)."""
    letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
    digits = "0123456789"
    for a in letters:
        for d in digits:
            n = a + d
            if n not in forbidden:
                yield n
    for a in letters:
        for b in letters + digits:
            for d in digits:
                n = a + b + d
                if n not in forbidden:
                    yield n
    for a in letters:
        for b in letters:
            for c in letters + digits:
                for d in digits:
                    n = a + b + c + d
                    if n not in forbidden:
                        yield n


def rename_tokens(text, mapping, head_only=False):
    """Replace identifier components according to `mapping`. If head_only, only the first component of an
    identifier is renamed and identifiers preceded by '.' are skipped (local variables)."""
    def sub(m):
        s = m.group(0)
        start = m.start()
        if head_only:
            if start > 0 and text[start - 1] == ".":
                return s
            parts = s.split(".")
            parts[0] = mapping.get(parts[0], parts[0])
            return ".".join(parts)
        return ".".join(mapping.get(p, p) for p in s.split("."))
    return ID_RE.sub(sub, text)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tier", type=int, default=1)
    args = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    report = {"tier": args.tier}

    mods = {}
    raw_total = 0
    for m in ORDER:
        b = open(os.path.join(SRC, m + ".lean"), "rb").read()
        raw_total += len(b)
        t = b.decode("utf-8").replace("\r\n", "\n")
        assert '"' not in strip_comments(t), "double quote in code of " + m
        mods[m] = t
    report["raw_bytes_chain"] = raw_total

    # ---- tier 1: comments, imports, blank lines
    bodies = {}
    for m, t in mods.items():
        t = "\n".join(ln for ln in t.split("\n") if not re.match(r"\s*import\s", ln))
        bodies[m] = clean_lines(strip_comments(t))
    report["tier1_body_bytes"] = sum(len(b.encode()) for b in bodies.values())

    # ---- tier 2: rename declared globals (theorem/lemma/def/abbrev), per consistent token mapping
    if args.tier >= 2:
        allbody = "".join(bodies.values())
        declared = set()
        for m in DECL_RE.finditer(allbody):
            declared.add(m.group(1).split(".")[-1])
        declared -= {"disproof", "trinomialRoots", "TrinomialRoots", "main"}
        mnames = mathlib_names()
        words = collections.Counter(w for w in re.findall(ID, allbody, re.UNICODE))
        todo = {w: words[w] for w in declared if w not in mnames and w not in LEAN_KW and len(w) > 3}
        # Mathlib names that the scan misses (generated by to_additive etc.) show up as a use BEFORE our own
        # declaration of the same last component: such a name refers to Mathlib there, so do not rename it.
        first_decl = {}
        for dm in DECL_RE.finditer(allbody):
            first_decl.setdefault(dm.group(1).split(".")[-1], dm.start(1))
        first_use = {}
        for um in ID_RE.finditer(allbody):
            for part in um.group(0).split("."):
                first_use.setdefault(part, um.start())
        early = sorted(w for w in todo if first_use.get(w, 10**12) < first_decl.get(w, 0))
        report["tier2_skipped_used_before_decl"] = early
        for w in early:
            del todo[w]
        forbidden = set(words) | mnames | LEAN_KW
        gen = fresh_names(forbidden)
        mapping = {}
        for w, c in sorted(todo.items(), key=lambda kv: -kv[1] * len(kv[0])):
            mapping[w] = next(gen)
        for m in bodies:
            bodies[m] = rename_tokens(bodies[m], mapping)
        json.dump(mapping, open(os.path.join(OUT, "mapping_globals.json"), "w", encoding="utf-8"),
                  ensure_ascii=False, indent=0)
        report["tier2_renamed_globals"] = len(mapping)
        report["tier2_skipped_clash_with_mathlib"] = sorted(w for w in declared if w in mnames)[:60]
        report["tier2_body_bytes"] = sum(len(b.encode()) for b in bodies.values())

    # ---- tier 3: rename h* local hypothesis names (head component only)
    if args.tier >= 3:
        allbody = "".join(bodies.values())
        words = collections.Counter(re.findall(ID, allbody, re.UNICODE))
        mnames = mathlib_names()
        bad = set()
        # named arguments / structure-instance fields: `(hx := ..)`, `{ hx := ..}`, `, hx := `
        for mm in re.finditer(r"[({,]\s*(" + ID + r")\s*:=", allbody, re.UNICODE):
            bad.add(mm.group(1))
        # used as a non-head component somewhere: `x.hfoo`
        for mm in ID_RE.finditer(allbody):
            parts = mm.group(0).split(".")
            bad.update(parts[1:])
        # leading-dot uses `.hfoo`
        for mm in re.finditer(r"(?<![\w)\]⟩.])\.(" + ID + ")", allbody, re.UNICODE):
            bad.add(mm.group(1))
        cands = {w: c for w, c in words.items()
                 if re.fullmatch(r"h[\w'₀-₉ₐ-ₜ]*", w) and len(w) >= 3 and w not in bad
                 and w not in mnames and w not in LEAN_KW}
        forbidden = set(words) | mnames | LEAN_KW
        gen = fresh_names(forbidden)
        mapping = {}
        for w, c in sorted(cands.items(), key=lambda kv: -kv[1] * len(kv[0])):
            mapping[w] = next(gen)
        for m in bodies:
            bodies[m] = rename_tokens(bodies[m], mapping, head_only=True)
        report["tier3_renamed_locals"] = len(mapping)
        report["tier3_body_bytes"] = sum(len(b.encode()) for b in bodies.values())

    # ---- assemble: one `section ... end` per module so that `open`/`variable` do not leak
    parts = []
    for m in ORDER:
        parts.append("section\n" + bodies[m] + "end\n")
    body = "".join(parts)
    # A private declaration is only visible inside its own module, but in ONE file a private name that equals
    # another declaration's name in the same namespace is an error. Rename the private one inside its module.
    decl_mods = collections.defaultdict(set)
    priv_mods = collections.defaultdict(set)
    for m in ORDER:
        for mm in re.finditer(r"((?:\bprivate\s+)?)(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+("
                              + ID + r"(?:\." + ID + r")*)", bodies[m], re.UNICODE):
            last = mm.group(2).split(".")[-1]
            decl_mods[last].add(m)
            if mm.group(1):
                priv_mods[last].add(m)
    # the regex above also catches `private noncomputable def` only when `private` is adjacent; handle that too
    for m in ORDER:
        for mm in re.finditer(r"\bprivate\s+noncomputable\s+(?:theorem|lemma|def|abbrev)\s+(" + ID
                              + r"(?:\." + ID + r")*)", bodies[m], re.UNICODE):
            last = mm.group(1).split(".")[-1]
            decl_mods[last].add(m)
            priv_mods[last].add(m)
    dups = {}
    for n, pm in priv_mods.items():
        if len(decl_mods[n]) > 1 or any(True for _ in [0] if False):
            dups[n] = sorted(pm, key=ORDER.index)
    report["private_renamed_for_clash"] = {k: v for k, v in dups.items()}
    for k, v in dups.items():
        for m in v:
            bodies[m] = rename_tokens(bodies[m], {k: k + "_" + str(ORDER.index(m)) + "p"})
    parts = ["section\n" + bodies[m] + "end\n" for m in ORDER]
    body = "".join(parts)

    header_comment = ("-- MO 214693: disproof that the field generated by all roots of rational trinomials is\n"
                      "-- algebraically closed. Flattened from the Mo214693Skel module chain.\n")
    sub = "import " + SUBST + "\nimport Mathlib\n" + header_comment + body + FINAL_THEOREM
    loc = STUB + header_comment + body + FINAL_THEOREM
    open(os.path.join(OUT, "mo-214693.lean"), "w", encoding="utf-8", newline="\n").write(sub)
    open(os.path.join(OUT, "mo-214693.localtest.lean"), "w", encoding="utf-8", newline="\n").write(loc)
    report["submission_bytes"] = len(sub.encode())
    report["limit_bytes_512KiB"] = 524288
    report["margin_bytes"] = 524288 - len(sub.encode())
    json.dump(report, open(os.path.join(OUT, "report.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=True)
    print(json.dumps(report, indent=1, ensure_ascii=True))


if __name__ == "__main__":
    main()
