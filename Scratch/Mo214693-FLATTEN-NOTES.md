# Flatten notes for `Mo214693Skel` -> `proofs/mo-214693.lean`

Date: 2026-12-27. All three sorries are gone (`local_claim`, `V_moves_noncube_radical`,
`exists_frobLift`). This note only describes flattening; no submission has been made.

## Current chain and order

Keep the module order (each imports the previous):

1. `Witness` (30 KB original; now ~19 KB)
2. `Local`
3. `Bridge`
4. `LocalClaim` -- `local_claim`
5. `WGroup`
6. `DArith`
7. `VMoves` -- `V_moves_noncube_radical`
8. `FrobLift` -- `exists_frobLift` (keep its `-- Source:` credit line)
9. `Commutator`
10. `RadicalCriterion`
11. `Mod9`
12. `Final` -- `disproof`

Total source size is 490,782 bytes (under 491,520 soft target and 524,288 hard cap),
all lines <= 100 chars, no double quotes, linter-clean except the local module imports.

## Header and imports

Replace all module headers and local imports with:

```
import OMAStatements.S_mo_214693
import Mathlib
```

(`Mathlib` is the only import used by `Witness`; the other modules import only the
previous module in the chain. If desired, `#min_imports` can replace `import Mathlib`
with targeted `Mathlib.*` imports, but the submission linter allows `import Mathlib`.)

Keep the module docstring header at the top (no double-quote characters inside it).
Place `instance instFactPrimeThree : Fact (Nat.Prime 3) := ...` once at file scope
before the namespace. Then paste the bodies in the order above. Repeated
`namespace Mo214693Skel` ... `end Mo214693Skel` blocks are legal; either keep them or
merge them, preserving every `open`/`open scoped` line needed by each section.

## Upstream `trinomialRoots`

Drop the local copy in `Witness.lean`:

- Delete `def trinomialRoots : Set ℂ := ...`.
- Replace every use of the local `trinomialRoots` with
  `OMA.S_mo_214693.trinomialRoots` (or open `OMA.S_mo_214693` and keep the short name
  only if it does not clash with `TrinomialRoots`).
- `trinomialRoots_def : trinomialRoots = TrinomialRoots ℂ` should be replaced by a
  proof against the upstream definition if any downstream lemma needs it
  (`transfer` only needs the set equality for `IntermediateField.adjoin ℚ`; check
  that the upstream definition is syntactically the same set of complex roots).
- Keep `TrinomialRoots (K)` (the generic version over `K`) unchanged; it is used for
  `K3` and in `Bridge`.

## Required theorem

The final theorem is currently:

```
theorem disproof : ¬ IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots)
```

Inside `namespace OMA`, state the checker target exactly as in the plan:

```
theorem disproof : ¬ (type_of% @OMA.S_mo_214693.main) := by
  ...
```

After replacing the local `trinomialRoots` with `OMA.S_mo_214693.trinomialRoots`,
the statement should be definitionally the same as
`Mo214693Skel.disproof`; use `simpa` (or unfold `OMA.S_mo_214693.main` and the
upstream `trinomialRoots` if the statement file uses a wrapper) to transfer the proof.
Keep `namespace OMA` / `end OMA` at the end; the required declaration is
`OMA.disproof`, not `Mo214693Skel.disproof`.

## Final local checks before submitting (after flattening)

- `lean_diagnostic_messages` on the flattened file (or `lake env lean` in the
  lefttosolve clone) gives no errors and no sorry warnings.
- `lean_verify` on `OMA.disproof` outputs only `propext`, `Classical.choice`,
  `Quot.sound` (already verified for `Mo214693Skel.disproof` before flattening).
- `py -I Scratch/lts_lint.py --code proofs/mo-214693.lean` reports `ok: true`
  (no local imports, no forbidden tokens, no double quotes).
- Check size is still <= 512 KiB (currently ~490 KB before removing the duplicate
  local definition and module headers; flattening will only shrink it).
- Submission still requires the user's explicit approval; do not push or open a PR
  without asking.
