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
import Pptc.Algebraic.Decic.WittCount
import Pptc.Algebraic.Trinomial.Field
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Pptc.Algebraic.Decic.IsotropicPlane

Lemma 4 of `notes/beyond-octics/D9-D10-quintic-graphs.md`: a symmetric form over the field
`PReal` of P-constructible reals, restricted to a subspace `S` of codimension at most 2 and
positive (resp. negative) definite over `ℝ` on a subspace of dimension `≥ 4`, has a totally
isotropic plane `⟨w₁, w₂⟩ ⊆ S` that avoids the radical vector `u`.

The proof diagonalises the form on `S` over `PReal` (Mathlib's `exists_orthogonal_basis`),
counts positive and negative entries with `two_le_card_pos`, and builds `w_a` from two positive
and two negative basis vectors, using that `PReal` is closed under square roots.
-/

open Module Matrix

namespace Pconstructible

noncomputable section

/-- The square root in `PReal`. -/
def sqrtF (d : PReal) : PReal := ⟨Real.sqrt d, sqrt_Pconstructible d.2⟩

theorem sqrtF_sq {d : PReal} (hd : 0 < (d : ℝ)) : sqrtF d ^ 2 = d := by
  apply Subtype.ext
  simpa [sqrtF] using Real.sq_sqrt hd.le

theorem sqrtF_ne_zero {d : PReal} (hd : 0 < (d : ℝ)) : sqrtF d ≠ 0 := by
  intro h
  have := congrArg (fun x : PReal => (x : ℝ)) h
  simp only [sqrtF] at this
  exact (Real.sqrt_pos.mpr hd).ne' this

/-- **Isotropic plane.** -/
theorem exists_isotropic_pair {n : ℕ} (G : Matrix (Fin n) (Fin n) PReal) (hG : G.IsSymm)
    (S : Submodule PReal (Fin n → PReal)) (hS : n ≤ finrank PReal S + 2)
    (u : Fin n → PReal) (hurad : ∀ s ∈ S, u ⬝ᵥ (G *ᵥ s) = 0)
    (Dp Dm : Submodule ℝ (Fin n → ℝ)) (hDp : 4 ≤ finrank ℝ Dp) (hDm : 4 ≤ finrank ℝ Dm)
    (hp : ∀ v ∈ Dp, v ≠ 0 → 0 < v ⬝ᵥ ((G.map (algebraMap PReal ℝ)) *ᵥ v))
    (hm : ∀ v ∈ Dm, v ≠ 0 → v ⬝ᵥ ((G.map (algebraMap PReal ℝ)) *ᵥ v) < 0) :
    ∃ w₁ ∈ S, ∃ w₂ ∈ S, w₁ ⬝ᵥ (G *ᵥ w₁) = 0 ∧ w₁ ⬝ᵥ (G *ᵥ w₂) = 0 ∧
      w₂ ⬝ᵥ (G *ᵥ w₂) = 0 ∧ ∀ a b c : PReal, (a ≠ 0 ∨ b ≠ 0) → a • w₁ + b • w₂ ≠ c • u := by
  classical
  set B : LinearMap.BilinForm PReal (Fin n → PReal) := Matrix.toBilin' G with hB
  have hBapp : ∀ x y, B x y = x ⬝ᵥ (G *ᵥ y) := fun x y => by
    rw [hB, Matrix.toBilin'_apply']
  have hBsymm : B.IsSymm := by
    refine LinearMap.BilinForm.isSymm_def.mpr fun x y => ?_
    have h1 : x ᵥ* G = G *ᵥ x := by rw [← Matrix.mulVec_transpose, hG.eq]
    rw [hBapp, hBapp, Matrix.dotProduct_mulVec, h1, dotProduct_comm]
  have : Invertible (2 : PReal) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (hBsymm.restrict S))
  set f : Fin (finrank PReal S) → (Fin n → PReal) := fun i => (v i : Fin n → PReal) with hf
  have hfS : ∀ i, f i ∈ S := fun i => (v i).2
  have horth : ∀ i j, i ≠ j → B (f i) (f j) = 0 := fun i j hij => by
    have := hv hij
    exact this
  set d : Fin (finrank PReal S) → PReal := fun i => B (f i) (f i) with hd
  have hBf : ∀ i j, B (f i) (f j) = if i = j then d i else 0 := fun i j => by
    by_cases h : i = j
    · subst h; simp [hd]
    · rw [if_neg h]; exact horth i j h
  -- the real embedding of the basis
  have hLIF : LinearIndependent PReal f :=
    v.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hLIR : LinearIndependent ℝ (fun i => (algebraMap PReal ℝ) ∘ f i) :=
    linearIndependent_algebraMap_comp_iff.mpr hLIF
  set Y : (Fin (finrank PReal S) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Fintype.linearCombination ℝ (fun i => (algebraMap PReal ℝ) ∘ f i) with hY
  have hYinj : Function.Injective Y :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hLIR
  set Gr : Matrix (Fin n) (Fin n) ℝ := G.map (algebraMap PReal ℝ) with hGr
  have hBr : ∀ i j, ((algebraMap PReal ℝ) ∘ f i) ⬝ᵥ (Gr *ᵥ ((algebraMap PReal ℝ) ∘ f j))
      = algebraMap PReal ℝ (B (f i) (f j)) := by
    intro i j
    rw [hBapp, RingHom.map_dotProduct]
    congr 1
    funext k
    exact (RingHom.map_mulVec (algebraMap PReal ℝ) G (f j) k).symm
  have hQ : ∀ c : Fin (finrank PReal S) → ℝ, (Y c) ⬝ᵥ (Gr *ᵥ Y c) = ∑ i, c i ^ 2 * (d i : ℝ) := by
    intro c
    simp only [hY, Fintype.linearCombination_apply, Matrix.mulVec_sum, Matrix.mulVec_smul,
      sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, hBr, hBf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [hd]; ring
    · intro j _ hji
      rw [if_neg hji]
      simp
    · simp
  have hPc : 2 ≤ (Finset.univ.filter (fun i => 0 < (d i : ℝ))).card :=
    two_le_card_pos Y hYinj hS Dp hDp (fun i => (d i : ℝ)) (fun y => y ⬝ᵥ (Gr *ᵥ y)) hQ hp
  have hNc : 2 ≤ (Finset.univ.filter (fun i => 0 < -(d i : ℝ))).card :=
    two_le_card_pos Y hYinj hS Dm hDm (fun i => -(d i : ℝ)) (fun y => -(y ⬝ᵥ (Gr *ᵥ y)))
      (fun c => by
        rw [hQ c, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring)
      (fun v hv hv0 => by have := hm v hv hv0; linarith)
  obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.mp hPc
  obtain ⟨n1, hn1, n2, hn2, hn12⟩ := Finset.one_lt_card.mp hNc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2 hn1 hn2
  -- positivity in `PReal`
  have hn1' : (d n1 : ℝ) < 0 := by linarith
  have hn2' : (d n2 : ℝ) < 0 := by linarith
  have hp1n1 : p1 ≠ n1 := fun h => by rw [h] at hp1; linarith
  have hp1n2 : p1 ≠ n2 := fun h => by rw [h] at hp1; linarith
  have hp2n1 : p2 ≠ n1 := fun h => by rw [h] at hp2; linarith
  have hp2n2 : p2 ≠ n2 := fun h => by rw [h] at hp2; linarith
  have hnegpos : ∀ x : PReal, (x : ℝ) < 0 → 0 < ((-x : PReal) : ℝ) := fun x hx => by
    simpa using hx
  set sp1 := sqrtF (d p1) with hsp1
  set sp2 := sqrtF (d p2) with hsp2
  set sn1 := sqrtF (-(d n1)) with hsn1
  set sn2 := sqrtF (-(d n2)) with hsn2
  have hsp1sq : sp1 ^ 2 = d p1 := sqrtF_sq hp1
  have hsp2sq : sp2 ^ 2 = d p2 := sqrtF_sq hp2
  have hsn1sq : sn1 ^ 2 = -(d n1) := sqrtF_sq (hnegpos _ hn1')
  have hsn2sq : sn2 ^ 2 = -(d n2) := sqrtF_sq (hnegpos _ hn2')
  have hsp1ne : sp1 ≠ 0 := sqrtF_ne_zero hp1
  have hsp2ne : sp2 ≠ 0 := sqrtF_ne_zero hp2
  have hsn1ne : sn1 ≠ 0 := sqrtF_ne_zero (hnegpos _ hn1')
  have hsn2ne : sn2 ≠ 0 := sqrtF_ne_zero (hnegpos _ hn2')
  have hdp1 : d p1 ≠ 0 := fun h => by rw [h] at hp1; simp at hp1
  have hdp2 : d p2 ≠ 0 := fun h => by rw [h] at hp2; simp at hp2
  have hdn1 : d n1 ≠ 0 := fun h => by rw [h] at hn1'; simp at hn1'
  have hdn2 : d n2 ≠ 0 := fun h => by rw [h] at hn2'; simp at hn2'
  -- the two vectors
  set w₁ : Fin n → PReal := sp1⁻¹ • f p1 + sn1⁻¹ • f n1 with hw₁
  set w₂ : Fin n → PReal := sp2⁻¹ • f p2 + sn2⁻¹ • f n2 with hw₂
  have e1 : sp1⁻¹ * (sp1⁻¹ * d p1) = 1 := by rw [← hsp1sq]; field_simp
  have e2 : sp2⁻¹ * (sp2⁻¹ * d p2) = 1 := by rw [← hsp2sq]; field_simp
  have e3 : sn1⁻¹ * (sn1⁻¹ * d n1) = -1 := by
    rw [show d n1 = -(sn1 ^ 2) by rw [hsn1sq]; ring]; field_simp
  have e4 : sn2⁻¹ * (sn2⁻¹ * d n2) = -1 := by
    rw [show d n2 = -(sn2 ^ 2) by rw [hsn2sq]; ring]; field_simp
  have hdiag : ∀ i, B (f i) (f i) = d i := fun i => rfl
  refine ⟨w₁, S.add_mem (S.smul_mem _ (hfS _)) (S.smul_mem _ (hfS _)),
    w₂, S.add_mem (S.smul_mem _ (hfS _)) (S.smul_mem _ (hfS _)), ?_, ?_, ?_, ?_⟩
  · rw [← hBapp]
    simp only [hw₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBf, if_neg hp1n1, if_neg hp1n1.symm, if_pos rfl, if_true]
    linear_combination e1 + e3
  · rw [← hBapp]
    simp only [hw₁, hw₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hBf, if_neg hp12, if_neg hp12.symm, if_neg hp1n1, if_neg hp1n2,
      if_neg hp2n1, if_neg hp2n2, if_neg hn12, if_neg hn12.symm, if_neg hp1n1.symm,
      if_neg hp1n2.symm, if_neg hp2n1.symm, if_neg hp2n2.symm]
    ring
  · rw [← hBapp]
    simp only [hw₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBf, if_neg hp2n2, if_neg hp2n2.symm, if_pos rfl, if_true]
    linear_combination e2 + e4
  · intro a b c hab hcon
    -- pair with `f p1` and `f p2`: `u` is orthogonal to all of `S`
    have hu1 : B u (f p1) = 0 := by rw [hBapp]; exact hurad _ (hfS p1)
    have hu2 : B u (f p2) = 0 := by rw [hBapp]; exact hurad _ (hfS p2)
    have h1 := congrArg (fun x => B x (f p1)) hcon
    have h2 := congrArg (fun x => B x (f p2)) hcon
    simp only [hw₁, hw₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hBf, hu1, hu2, if_neg hp12, if_neg hp12.symm, if_neg hp1n1, if_neg hp1n2,
      if_neg hp2n1, if_neg hp2n2, if_neg hp1n1.symm, if_neg hp1n2.symm, if_neg hp2n1.symm,
      if_neg hp2n2.symm, if_pos rfl, if_true, mul_zero, add_zero, zero_add] at h1 h2
    have ha : a = 0 := by
      have : a * (sp1⁻¹ * d p1) = 0 := h1
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (mul_ne_zero (inv_ne_zero hsp1ne) hdp1)
    have hb : b = 0 := by
      have : b * (sp2⁻¹ * d p2) = 0 := h2
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (mul_ne_zero (inv_ne_zero hsp2ne) hdp2)
    rcases hab with h | h
    · exact h ha
    · exact h hb

end

end Pconstructible
