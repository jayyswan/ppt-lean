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
import Pptc.Algebraic.Decic.QuinticEngine
import Pptc.Algebraic.DegreeSeven.PowerSums
import Pptc.Algebraic.TotallyReal.Newton
import Pptc.Algebraic.TotallyReal.YSpace

/-! # Pptc.Algebraic.Decic.Resolvent

If `φ(C_q)` has `p₁ = p₃ = p₅ = 0` for a monic separable `q` of degree 9 or 10 with
P-constructible coefficients, then `y = φ(β)` at a real root `β` of `q` is P-constructible
(`resolvent_value_Pconstructible`), by the quintic engine of
`Pptc.Algebraic.Decic.QuinticEngine`.

Steps 5 and 6 of `notes/beyond-octics/D9-D10-quintic-graphs.md`: the odd power sums of the
eigenvalues `φ(z)` vanish, so (Newton, over `ℂ`) `e₁ = e₃ = e₅ = 0`, which kills the
characteristic-polynomial coefficients `n-1, n-3, n-5`. What is left is
`E(t²) = a t³ + b t` for a monic quintic `E`: directly for `n = 10`, and after multiplying
by `t` for `n = 9`.
-/

open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-! ### Spectral identities for general `n` -/

theorem companionN_trace_pow_aeval (n : ℕ) (hn : 0 < n) (q φ : ℝ[X]) (hmon : q.Monic)
    (hnat : q.natDegree = n) (hsep : q.Separable) (k : ℕ) :
    algebraMap ℝ ℂ (Matrix.trace ((aeval (companionN (n := n) q) φ) ^ k))
      = ((q.map (algebraMap ℝ ℂ)).roots.map
          (fun z => ((φ.map (algebraMap ℝ ℂ)).eval z) ^ k)).sum := by
  have hmon' : (q.map (algebraMap ℝ ℂ)).Monic := hmon.map (algebraMap ℝ ℂ)
  have hnat' : (q.map (algebraMap ℝ ℂ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact hnat
  have hsep' : (q.map (algebraMap ℝ ℂ)).Separable := hsep.map
  have hmap : ((aeval (companionN (n := n) q) φ) ^ k).map (algebraMap ℝ ℂ)
      = (aeval (companionN' (n := n) (q.map (algebraMap ℝ ℂ)))
          (φ.map (algebraMap ℝ ℂ))) ^ k := by
    rw [← RingHom.mapMatrix_apply (algebraMap ℝ ℂ) ((aeval (companionN (n := n) q) φ) ^ k),
      map_pow, RingHom.mapMatrix_apply, companionN_aeval_map_eq]
  rw [AddMonoidHom.map_trace (algebraMap ℝ ℂ), hmap,
    companionN'_trace_pow n (q.map (algebraMap ℝ ℂ)) (φ.map (algebraMap ℝ ℂ))
      hmon' hn hnat' hsep' k]

theorem companionN'_charpoly_aeval_eq_prod (n : ℕ) (hn : 0 < n) {K : Type*} [Field K]
    [IsAlgClosed K] (q φ : K[X]) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) :
    (aeval (companionN' (n := n) q) φ).charpoly
      = (q.roots.map (fun z => Polynomial.X - Polynomial.C (φ.eval z))).prod := by
  classical
  set M : Matrix (Fin n) (Fin n) K := companionN' (n := n) q with hM
  have hn' : q.coeff n = 1 := by rw [← hnat]; exact hmon.coeff_natDegree
  have hdeg : q.natDegree ≤ n := le_of_eq hnat
  have hnodup : q.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : q.roots.card = n := by
    rw [← hnat]; exact (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  let idx := q.roots.toFinset
  have : Nonempty idx := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
      rw [Multiset.toFinset_card_of_nodup hnodup, hcard]; exact hn)
    exact ⟨⟨x, hx⟩⟩
  let v : idx → (Fin n → K) := fun z => companionVecN (n := n) (z : K)
  have hv : ∀ z : idx, M *ᵥ v z = (z : K) • v z := by
    intro z
    have hz : q.eval (z : K) = 0 :=
      (Polynomial.mem_roots hmon.ne_zero).mp (Multiset.mem_toFinset.mp z.2)
    exact companionN'_mulVec_companionVecN hn hn' hdeg hz
  have hvne : ∀ z : idx, v z ≠ 0 := by
    intro z h0
    have h1 := congrFun h0 ⟨0, hn⟩
    simp [v, companionVecN] at h1
  have hli : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' M.toLin' (fun z : idx => (z : K))
      Subtype.coe_injective v (fun z =>
        ⟨(Module.End.mem_eigenspace_iff).mpr (by rw [Matrix.toLin'_apply]; exact hv z), hvne z⟩)
  have hcardfin : Fintype.card idx = Module.finrank K (Fin n → K) := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard]
    simp
  let b : Module.Basis idx K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcardfin
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have heig : ∀ z : idx, (aeval M φ).mulVecLin (b z) = (φ.eval (z : K)) • b z := by
    intro z
    rw [Matrix.mulVecLin_apply, hb]
    exact aeval_mulVec_eigenvector_gen M (hv z) φ
  have hchar := charpoly_eq_prod_of_eigenbasis ((aeval M φ).mulVecLin) b
    (fun z : idx => φ.eval (z : K)) heig
  rw [Matrix.charpoly_mulVecLin] at hchar
  rw [hM] at hchar
  rw [hchar]
  rw [Finset.prod_coe_sort idx (fun z : K => Polynomial.X - Polynomial.C (φ.eval z))]
  have hval : idx.val = q.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  rw [show (∏ i ∈ idx, (Polynomial.X - Polynomial.C (φ.eval i)))
      = (idx.val.map (fun z => Polynomial.X - Polynomial.C (φ.eval z))).prod from rfl, hval]

/-! ### The coefficients `n-1`, `n-3`, `n-5` of the resolvent vanish -/

theorem charpoly_aeval_coeff_odd_eq_zero (n : ℕ) (hn : 5 ≤ n) {q φ : ℝ[X]} (hmon : q.Monic)
    (hnat : q.natDegree = n) (hsep : q.Separable)
    (hp1 : Matrix.trace (aeval (companionN (n := n) q) φ) = 0)
    (hp3 : Matrix.trace ((aeval (companionN (n := n) q) φ) ^ 3) = 0)
    (hp5 : Matrix.trace ((aeval (companionN (n := n) q) φ) ^ 5) = 0) :
    (aeval (companionN (n := n) q) φ).charpoly.coeff (n - 1) = 0 ∧
    (aeval (companionN (n := n) q) φ).charpoly.coeff (n - 3) = 0 ∧
    (aeval (companionN (n := n) q) φ).charpoly.coeff (n - 5) = 0 := by
  classical
  have hn0 : 0 < n := by omega
  set qC : ℂ[X] := q.map (algebraMap ℝ ℂ) with hqC
  set φC : ℂ[X] := φ.map (algebraMap ℝ ℂ) with hφC
  set y : Multiset ℂ := qC.roots.map (fun z => φC.eval z) with hy
  set N : Matrix (Fin n) (Fin n) ℝ := aeval (companionN (n := n) q) φ with hN
  set R : ℝ[X] := N.charpoly with hR
  have hmon' : qC.Monic := by rw [hqC]; exact hmon.map _
  have hnat' : qC.natDegree = n := by
    rw [hqC, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact hnat
  have hsep' : qC.Separable := by rw [hqC]; exact hsep.map
  have hchar : R.map (algebraMap ℝ ℂ)
      = (y.map (fun w => Polynomial.X - Polynomial.C w)).prod := by
    have h1 : R.map (algebraMap ℝ ℂ) = (N.map (algebraMap ℝ ℂ)).charpoly := by
      rw [hR]
      exact (Matrix.charpoly_map N (algebraMap ℝ ℂ)).symm
    have h2 : N.map (algebraMap ℝ ℂ) = aeval (companionN' (n := n) qC) φC := by
      rw [hN, hqC, hφC]
      exact companionN_aeval_map_eq n q φ
    rw [h1, h2]
    simpa only [hy, Multiset.map_map, Function.comp_apply] using
      companionN'_charpoly_aeval_eq_prod n hn0 qC φC hmon' hnat' hsep'
  have hycard : y.card = n := by
    rw [hy, Multiset.card_map]
    rw [show qC.roots.card = qC.natDegree from
      (IsAlgClosed.splits qC).natDegree_eq_card_roots.symm, hnat']
  have hsum_pow (k : ℕ) (hk : Matrix.trace (N ^ k) = 0) :
      (y.map (fun w => w ^ k)).sum = 0 := by
    have h := companionN_trace_pow_aeval n hn0 q φ hmon hnat hsep k
    rw [hk, map_zero] at h
    rw [h]
    congr 1
    rw [hy, Multiset.map_map]
    rfl
  have h1y : y.sum = 0 := by
    have h := hsum_pow 1 (by rw [pow_one]; exact hp1)
    simpa using h
  have h3y : (y.map (fun w => w ^ 3)).sum = 0 := hsum_pow 3 hp3
  have h5y : (y.map (fun w => w ^ 5)).sum = 0 := hsum_pow 5 hp5
  have he := esymm_odd_eq_zero_of_psum_odd_zero' y h1y h3y h5y
  have coeff_eq (k : ℕ) (hk : k ≤ y.card) :
      algebraMap ℝ ℂ (R.coeff k) = (-1) ^ (y.card - k) * y.esymm (y.card - k) := by
    rw [← Polynomial.coeff_map, hchar, Multiset.prod_X_sub_C_coeff y hk]
  have hcoeff (j : ℕ) (hj : j ≤ y.card) (hjesymm : y.esymm j = 0) :
      R.coeff (y.card - j) = 0 := by
    have h := coeff_eq (y.card - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj, hjesymm, mul_zero] at h
    exact (algebraMap ℝ ℂ).injective (by simpa using h)
  refine ⟨?_, ?_, ?_⟩
  · have h := hcoeff 1 (by rw [hycard]; omega) he.1
    rwa [hycard] at h
  · have h := hcoeff 3 (by rw [hycard]; omega) he.2.1
    rwa [hycard] at h
  · have h := hcoeff 5 (by rw [hycard]; omega) he.2.2
    rwa [hycard] at h

/-! ### The value `φ(β)` is P-constructible -/

/-- If `q` is monic separable of degree 9 or 10 with P-constructible coefficients and `φ` has
`p₁ = p₃ = p₅ = 0` at `companionN q`, then `φ(β)` is P-constructible at every real root `β`
of `q`. -/
theorem resolvent_value_Pconstructible (n : ℕ) (hn : n = 9 ∨ n = 10) {q φ : ℝ[X]}
    (hmon : q.Monic) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hq : ∀ k, PConstructible (q.coeff k)) (hφ : ∀ k, PConstructible (φ.coeff k))
    (hp1 : Matrix.trace (aeval (companionN (n := n) q) φ) = 0)
    (hp3 : Matrix.trace ((aeval (companionN (n := n) q) φ) ^ 3) = 0)
    (hp5 : Matrix.trace ((aeval (companionN (n := n) q) φ) ^ 5) = 0)
    {β : ℝ} (hβ : q.eval β = 0) : PConstructible (φ.eval β) := by
  have hn5 : 5 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hqn : q.coeff n = 1 := by rw [← hnat]; exact hmon.coeff_natDegree
  have hkill := charpoly_aeval_coeff_odd_eq_zero n hn5 hmon hnat hsep hp1 hp3 hp5
  set N : Matrix (Fin n) (Fin n) ℝ := aeval (companionN (n := n) q) φ with hN
  set R : ℝ[X] := N.charpoly with hR
  have hRc : ∀ k, PConstructible (R.coeff k) := fun k =>
    charpoly_aeval_companionN_coeff_Pconstructible n q φ hq hφ k
  have hRnat : R.natDegree = n := by
    rw [hR, Matrix.charpoly_natDegree_eq_dim]; simp
  have hRmon : R.Monic := by rw [hR]; exact Matrix.charpoly_monic N
  have hRn : R.coeff n = 1 := by rw [← hRnat]; exact hRmon.coeff_natDegree
  have hroot : R.eval (φ.eval β) = 0 := by
    rw [hR, hN]
    exact companionN_charpoly_aeval_isRoot n hβ hn0 hqn (le_of_eq hnat)
  set y : ℝ := φ.eval β with hy
  rcases hn with rfl | rfl
  · -- degree 9: multiply by `y`
    have k8 : R.coeff 8 = 0 := hkill.1
    have k6 : R.coeff 6 = 0 := hkill.2.1
    have k4 : R.coeff 4 = 0 := hkill.2.2
    have h0 : y ^ 9 + R.coeff 7 * y ^ 7 + R.coeff 5 * y ^ 5 + R.coeff 3 * y ^ 3
        + R.coeff 2 * y ^ 2 + R.coeff 1 * y + R.coeff 0 = 0 := by
      rw [← hroot, Polynomial.eval_eq_sum_range' (p := R) (n := 10) (by rw [hRnat]; norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, k8, k6, k4, hRn]
      ring
    refine quintic_cubic_root_Pconstructible (c₀ := 0) (c₁ := R.coeff 1) (c₂ := R.coeff 3)
      (c₃ := R.coeff 5) (c₄ := R.coeff 7) (a := -R.coeff 2) (b := -R.coeff 0) (t := y)
      zero_Pconstructible (hRc 1) (hRc 3) (hRc 5) (hRc 7) (neg_Pconstructible (hRc 2))
      (neg_Pconstructible (hRc 0)) ?_
    unfold quinticVal
    linear_combination y * h0
  · -- degree 10: the equation is already of the form `E(y²) = a y³ + b y`
    have k9 : R.coeff 9 = 0 := hkill.1
    have k7 : R.coeff 7 = 0 := hkill.2.1
    have k5 : R.coeff 5 = 0 := hkill.2.2
    have h0 : y ^ 10 + R.coeff 8 * y ^ 8 + R.coeff 6 * y ^ 6 + R.coeff 4 * y ^ 4
        + R.coeff 3 * y ^ 3 + R.coeff 2 * y ^ 2 + R.coeff 1 * y + R.coeff 0 = 0 := by
      rw [← hroot, Polynomial.eval_eq_sum_range' (p := R) (n := 11) (by rw [hRnat]; norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, k9, k7, k5, hRn]
      ring
    refine quintic_cubic_root_Pconstructible (c₀ := R.coeff 0) (c₁ := R.coeff 2)
      (c₂ := R.coeff 4) (c₃ := R.coeff 6) (c₄ := R.coeff 8) (a := -R.coeff 3)
      (b := -R.coeff 1) (t := y)
      (hRc 0) (hRc 2) (hRc 4) (hRc 6) (hRc 8) (neg_Pconstructible (hRc 3))
      (neg_Pconstructible (hRc 1)) ?_
    unfold quinticVal
    linear_combination h0

end

end Pconstructible
