# VMoves state file (Mo214693 V_moves_noncube_radical)

Started 2026-12-25. Plan: Scratch/Mo214693-VMOVES-PLAN.md (P0-P10). Brief: Scratch/Mo214693-VMOVES-BRIEF.md.

## Environment note

lean-lsp works on existing VMoves.lean (new module files fail with a Basic.olean read error).
All lemmas are in Scratch/Mo214693Skel/VMoves.lean. No lake builds used.
Added targeted import Mathlib.FieldTheory.KummerPolynomial in VMoves.lean.

## Done in VMoves.lean (lean_diagnostic_messages: no items)

- P0 `exists_pow_nrm_eq_zpow`; P1 `nrm_sigma` from Local.lean.
- P2 `pow3_step`, `pow3k_step`; P3 `exists_teich`.
- P4 `isWild_of_fixes_Ebase`, `mem_Vsub_of_fixes_E` (+ `Ebase`, `E`).
- P5 `omega_not_mem_Qur` via `no_primitive_cube_root_in_cyclo`.
- Key automorphism lemma `exists_aut_fixing_of_not_mem`.
- P6 `comm_on_rootOfUnity`, `comm_on_cyclo`.
- P7 `finrank_adjoin_primitiveRoot3`, `finrank_adjoin_cube_root`, `noncomm_pair`.
- P8 `no_cube_root_in_Qur`.
- P9 `comm_on_radical`, `comm_on_E`.
- P10 `V_moves_noncube_radical` proved; `grep sorry` in VMoves.lean finds none.
- lts_lint reports only the expected `import Mo214693Skel.DArith not allowed` complaint.

## Next

- None for the target theorem.
