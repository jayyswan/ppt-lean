/- Copyright (c) 2024 Lean Community. All rights reserved.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file is part of the Pptc (PowerPoint Constructibility) project.
-/

-- Targeted imports rather than `import Mathlib`; see the note in `Pptc.Defs`.
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Pptc.Algebraic.Decic.WittCount

A counting lemma (the heart of Lemma 4 of `notes/beyond-octics/D9-D10-quintic-graphs.md`):
if a diagonal quadratic form `Σ δᵢ cᵢ²` on `ℝᵐ`, embedded injectively into `ℝⁿ` with codimension
at most `2`, is positive on a subspace of dimension `≥ 4` of `ℝⁿ`, then at least two of the
`δᵢ` are positive.
-/

open Module

namespace Pconstructible

/-- **Counting lemma.** -/
theorem two_le_card_pos {n m : ℕ} (Y : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hY : Function.Injective Y) (hm : n ≤ m + 2) (D : Submodule ℝ (Fin n → ℝ))
    (hD : 4 ≤ finrank ℝ D) (δ : Fin m → ℝ) (Q : (Fin n → ℝ) → ℝ)
    (hQ : ∀ c, Q (Y c) = ∑ i, c i ^ 2 * δ i) (hpos : ∀ v ∈ D, v ≠ 0 → 0 < Q v) :
    2 ≤ (Finset.univ.filter (fun i => 0 < δ i)).card := by
  classical
  by_contra hlt
  push Not at hlt
  set P : Finset (Fin m) := Finset.univ.filter (fun i => 0 < δ i) with hP
  -- the real image of `Y`, and the part of it inside `D`
  set E : Submodule ℝ (Fin n → ℝ) := LinearMap.range Y with hE
  have hEdim : finrank ℝ E = m := by
    rw [hE, LinearMap.finrank_range_of_inj hY]; simp
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq D E
  have hsupn : finrank ℝ ↥(D ⊔ E) ≤ n := by
    have := Submodule.finrank_le (D ⊔ E); simpa using this
  -- `K = D ⊓ E` has dimension `≥ 2`
  have hK : 2 ≤ finrank ℝ ↥(D ⊓ E) := by omega
  -- the coordinates vanishing on `P`, pushed into `E`
  set π : (Fin m → ℝ) →ₗ[ℝ] (P → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : P → Fin m) with hπ
  set M : Submodule ℝ (Fin m → ℝ) := LinearMap.ker π with hM
  have hMdim : m ≤ finrank ℝ M + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    have h2 : finrank ℝ (LinearMap.range π) ≤ finrank ℝ (P → ℝ) := Submodule.finrank_le _
    have h3 : finrank ℝ (P → ℝ) = P.card := by simp
    simp only [finrank_fin_fun] at h1
    change m ≤ finrank ℝ (LinearMap.ker π) + 1
    omega
  set M' : Submodule ℝ (Fin n → ℝ) := M.map Y with hM'
  have hM'dim : finrank ℝ M = finrank ℝ M' := by
    have : M' = LinearMap.range (Y ∘ₗ M.subtype) := by
      rw [hM', LinearMap.range_comp, Submodule.range_subtype]
    have hinj : Function.Injective (Y ∘ₗ M.subtype) := hY.comp M.injective_subtype
    rw [this, LinearMap.finrank_range_of_inj hinj]
  have hM'E : M' ≤ E := by
    rintro _ ⟨c, -, rfl⟩; exact ⟨c, rfl⟩
  have hsup2 := Submodule.finrank_sup_add_finrank_inf_eq (D ⊓ E) M'
  have hsupE : (D ⊓ E) ⊔ M' ≤ E := sup_le inf_le_right hM'E
  have hsupdim : finrank ℝ ↥((D ⊓ E) ⊔ M') ≤ m := by
    rw [← hEdim]; exact Submodule.finrank_mono hsupE
  have hint : 1 ≤ finrank ℝ ↥((D ⊓ E) ⊓ M') := by omega
  have hne : (D ⊓ E) ⊓ M' ≠ ⊥ := by
    intro hb
    rw [hb] at hint
    simp at hint
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨hvD, -⟩, c, hcM, rfl⟩ := hv
  have hc0 : ∀ i ∈ P, c i = 0 := by
    intro i hi
    have := congrFun hcM ⟨i, hi⟩
    simpa [hπ, LinearMap.funLeft] using this
  have hQle : Q (Y c) ≤ 0 := by
    rw [hQ]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : i ∈ P
    · rw [hc0 i hi]; simp
    · have : ¬ 0 < δ i := fun h => hi (by simp [hP, h])
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp this)
  exact absurd (hpos _ hvD hv0) (not_lt.mpr hQle)

end Pconstructible
