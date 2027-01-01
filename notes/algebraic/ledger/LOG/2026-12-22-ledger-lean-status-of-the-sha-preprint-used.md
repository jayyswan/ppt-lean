# 2026-12-22 · Claude Code · Ledger: Lean status of the Sha preprint used by Elliptic Shifts §§1–2

- Jason's rule: an external result may be used if it has a Lean proof.
- Checked the openai/math pages cited in Wall-Elliptic-Shifts.md §1 (web fetch). `lean/ComparatorChallenges/ShaAV.lean` states `finite_tateShafarevich` for every abelian variety over a number field, with proof `sorry`. `lean/ComparatorChallenges/ShaFiniteness.lean` states it for elliptic curves over ℚ only, also `sorry`. `lean/docs/386.md` claims no Lean proof of the number-field result. No proof file was found.
- Outcome: Elliptic Shifts Theorem 1 retagged [conditional] (Sha finiteness over ℚ and K; 2-primary suffices) in CLAIMS. Theorem 2, Lemma 3 and the preprint-free version are unaffected. PLAN-wall and IDEAS updated.
- **Correction (same day, after Jason pointed out that openai/math keeps proofs outside the challenge files).** The proofs exist:
  - `lean/OAI/NumberTheory/ShaAV/Comparator.lean`: `finite_tateShafarevich`, every abelian variety over every number field;
  - `lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean`: elliptic curves over ℚ.
  Both have the same names and signatures as the `sorry` challenge files. The AbVar, Point and Galois-representation definitions and `tateShafarevich` (full group) are textually identical to the challenge.
- [exact, text audit] `notes/algebraic/scripts/EXT_lean_closure_audit.py` on openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. Import closure: 5,640 in-repo modules, 709k lines; outside it only Lean and upstream Mathlib (d13f23b, unpatched). Results: 0 `sorry`/`admit` in code; 0 `axiom` declarations; 0 sorryAx/mkSorry, native_decide, implemented_by/extern, kernel-skip or addDecl; 11 `opaque` definitions, all with witnesses. Not kernel-checked here: no build, no `#print axioms` (4 cores; estimated many hours).
- Outcome: Elliptic Shifts Theorem 1 retagged from [conditional] to [external Lean] (text-audited) in CLAIMS. PLAN-wall, Ampleness Ladder §4, front 4 and IDEAS corrected.

<!-- migrated from LOG/2026-12.md line 748 -->
