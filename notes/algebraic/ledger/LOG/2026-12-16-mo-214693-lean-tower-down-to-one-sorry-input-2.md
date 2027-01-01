# 2026-12-16 - OpenCode (DeepSeek V4.1 Flash Free) - MO-214693: Lean tower down to one sorry (Input 2 proved)

- **Front:** `FRONTS/trinomial-and-PRC.md` (MO 214693)
- **Outcome `[Lean]` (Scratch):** `Pptc/Scratch/Mo214693.lean` compiles (`lake build Pptc.Scratch.Mo214693` OK) with ONE `sorry` (was five).
  - `four_not_cube : ∀ q : ℚ, q^3 ≠ 4` (integer cube impossible by `natAbs` + `interval_cases`, then `irrational_nrt_of_notint_nrt`).
  - `f_eq_comp : f = g.comp (X^9)`, `fb_eq_comp : fb = f.comp (X^3 - 1)`, `f_monic`.
  - Hard inputs restated in the exact `Polynomial.irreducible_comp` shape (`∀ E x, minpoly ℚ x = ... → Irreducible (...)`); `f_irreducible` and `fb_irreducible` proved from them.
  - `adjoin_add_one_eq : ℚ⟮x+1⟯ = ℚ⟮x⟯`; Input 2 `x3sub1_sub_gen_irreducible` (1+α not a cube) proved: norm `N(1+x) = 4` via `minpoly.add_algebraMap` (shift `f(X-1)`), `adjoin.powerBasis`, `PowerBasis.norm_gen_eq_coeff_zero_minpoly`, `coeff 0 = f(-1) = -4`, degree 27; transport along `IntermediateField.equivOfEq` with `Algebra.norm_eq_of_algEquiv`; contradiction with `four_not_cube` via `map_pow`. Two local `let _ : Algebra ℚ ↥ℚ⟮x⟯ := IntermediateField.algebra' ...` pins avoid the `DivisionRing.toRatAlgebra` vs `algebra'` instance diamond.
- **Remaining `sorry` (1):** `x9_sub_gen_irreducible` — θ not a cube in ℚ(θ). Paper route: mod-2 residue argument (needs `O_K = ℤ[θ]` from `disc g = -59` squarefree, not in Mathlib). Algebraic fallback (lead for Input 1): if `u^3 = θ` with cubic minpoly `X^3+aX^2+bX+c` then `N(u)^3 = N(θ) = 1` forces `c = -1`; `Tr(u^3) = Tr(θ) = 0` and `Tr(u^6) = Tr(θ^2) = -4` give `a^3-3ab = 3`, `b^3+3ab = -1`; homogenised `A^3-3ABC-3C^3 = 0`, `B^3+3ABC+C^3 = 0`. Checked 2026-12-16: modulo 2 this homogeneous system has only the trivial solution (A,B,C) = (0,0,0) (8-residue check), so any rational solution clears denominators to a mod-2 contradiction. Still to formalize: trace/Newton identities for the cubic and the mod-2 descent.
- **Artifacts:** `Pptc/Scratch/Mo214693.lean`.

<!-- migrated from LOG/2026-12.md line 151 -->
