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
import Pptc.Algebraic.Decic.ConePoint
import Pptc.Algebraic.Decic.IsotropicPlane
import Pptc.Algebraic.Decic.BinaryQuintic
import Pptc.Algebraic.Decic.DegreeAtMost10

/-! # Pptc.Algebraic.Decic.TschirnhausDatum

The odd Tschirnhaus datum (`OddTschirnhaus`): Steps 1–4 of
`notes/beyond-octics/D9-D10-quintic-graphs.md`. Given the cone point `u` (`ConePoint`), the
subspace `S = {v : T(v) = T(u²v) = 0}` (codimension `≤ 2`), the totally isotropic plane in `S`
avoiding `u` (`IsotropicPlane`), a binary cubic zero on it, and a binary quintic zero on the
line `⟨u, v⟩`, we get a nonzero P-constructible `φ` with `p₁ = p₃ = p₅ = 0`.
-/

open Polynomial Matrix Module

namespace Pconstructible

noncomputable section

variable {n : ℕ} {q : ℝ[X]}

/-- Real coefficient vector of a `PReal` vector. -/
def toR (x : Fin n → PReal) : Fin n → ℝ := fun i => (x i : ℝ)

/-- A `PReal` vector from a real vector with P-constructible entries. -/
def ofR (x : Fin n → ℝ) (hx : ∀ i, PConstructible (x i)) : Fin n → PReal := fun i => ⟨x i, hx i⟩

theorem toR_ofR (x : Fin n → ℝ) (hx : ∀ i, PConstructible (x i)) : toR (ofR x hx) = x := rfl

theorem PCoef_pol_toR (x : Fin n → PReal) : PCoef (pol (toR x)) :=
  PCoef_pol fun i => (x i).2

theorem form_eq (hq : ∀ k, PConstructible (q.coeff k)) (U : ℝ[X]) (hU : PCoef U)
    (x y : Fin n → PReal) :
    trF n q (U * pol (toR x) * pol (toR y)) =
      ((x ⬝ᵥ (gramF n q U hq hU *ᵥ y) : PReal) : ℝ) := by
  rw [← gramF_real_form n hq U hU (toR x) (toR y)]
  have h1 := RingHom.map_dotProduct (algebraMap PReal ℝ) x (gramF n q U hq hU *ᵥ y)
  have h2 : (algebraMap PReal ℝ) ∘ (gramF n q U hq hU *ᵥ y) =
      (gramF n q U hq hU).map (algebraMap PReal ℝ) *ᵥ toR y := by
    funext i
    exact (RingHom.map_mulVec (algebraMap PReal ℝ) (gramF n q U hq hU) y i)
  rw [h2] at h1
  exact h1.symm

theorem dot_cast (x y : Fin n → PReal) :
    ((x ⬝ᵥ y : PReal) : ℝ) = ∑ i, (x i : ℝ) * (y i : ℝ) := by
  simp [dotProduct]

theorem trF_pol_dot (w : ℝ[X]) (t : Fin n → PReal)
    (ht : ∀ i, (t i : ℝ) = trF n q (w * X ^ (i : ℕ))) (v : Fin n → PReal) :
    trF n q (w * pol (toR v)) = ((v ⬝ᵥ t : PReal) : ℝ) := by
  rw [trF_pol_real, dot_cast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ht]; rfl

/-- The subspace `S` of codimension `≤ 2`. -/
theorem exists_S (hq : ∀ k, PConstructible (q.coeff k)) (U : ℝ[X]) (hU : PCoef U) :
    ∃ S : Submodule PReal (Fin n → PReal), n ≤ finrank PReal S + 2 ∧
      ∀ v ∈ S, trF n q (pol (toR v)) = 0 ∧ trF n q (U ^ 2 * pol (toR v)) = 0 := by
  set t0 : Fin n → PReal := fun i =>
    ⟨trF n q (1 * X ^ (i : ℕ)), trF_Pconstructible n hq ((PCoef.X_pow 0).mul (PCoef.X_pow _))⟩
    with ht0
  set t1 : Fin n → PReal := fun i =>
    ⟨trF n q (U ^ 2 * X ^ (i : ℕ)),
      trF_Pconstructible n hq ((hU.pow 2).mul (PCoef.X_pow _))⟩ with ht1
  set M : Matrix (Fin 2) (Fin n) PReal := Matrix.of ![t0, t1] with hM
  refine ⟨LinearMap.ker M.mulVecLin, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h2 : finrank PReal (LinearMap.range M.mulVecLin) ≤ finrank PReal (Fin 2 → PReal) :=
      Submodule.finrank_le _
    simp only [finrank_fin_fun] at h1 h2
    omega
  · intro v hv
    have hv' : M *ᵥ v = 0 := hv
    have e0 : (M *ᵥ v) 0 = 0 := by rw [hv']; rfl
    have e1 : (M *ᵥ v) 1 = 0 := by rw [hv']; rfl
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e0 e1
    have d0 : v ⬝ᵥ t0 = 0 := by rw [dotProduct_comm]; exact e0
    have d1 : v ⬝ᵥ t1 = 0 := by rw [dotProduct_comm]; exact e1
    constructor
    · have := trF_pol_dot (q := q) 1 t0 (fun i => rfl) v
      rw [one_mul, d0] at this
      simpa using this
    · have := trF_pol_dot (q := q) (U ^ 2) t1 (fun i => rfl) v
      rw [d1] at this
      simpa using this

/-- The definite subspaces `D±` of dimension at least 4. -/
theorem exists_Dpm (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (Ap Am : Finset ℂ) (hAp : Ap ⊆ realRoots q) (hAm : Am ⊆ realRoots q)
    (h4p : Ap.card + (upperRoots q).card = 4) (h4m : Am.card + (upperRoots q).card = 4)
    (u : Fin n → ℝ) (hu : u ∈ Omega n Ap Am (upperRoots q)) :
    ∃ Dp Dm : Submodule ℝ (Fin n → ℝ), 4 ≤ finrank ℝ Dp ∧ 4 ≤ finrank ℝ Dm ∧
      (∀ v ∈ Dp, v ≠ 0 → 0 < trF n q (pol u * pol v * pol v)) ∧
      (∀ v ∈ Dm, v ≠ 0 → trF n q (pol u * pol v * pol v) < 0) := by
  have hq : q ≠ 0 := hmon.ne_zero
  have hZ : ∀ z ∈ rootSet q, starRingEnd ℂ z ∈ rootSet q := fun z hz => conj_mem_rootSet hq hz
  have hsplit : n = (realRoots q).card + 2 * (upperRoots q).card := by
    have := card_split (rootSet q) hZ
    rw [card_rootSet n hmon hnat hsep] at this
    exact this
  have hcp : (realRoots q \ Ap).card = (realRoots q).card - Ap.card :=
    Finset.card_sdiff_of_subset hAp
  have hcm : (realRoots q \ Am).card = (realRoots q).card - Am.card :=
    Finset.card_sdiff_of_subset hAm
  have hApc : Ap.card ≤ (realRoots q).card := Finset.card_le_card hAp
  have hAmc : Am.card ≤ (realRoots q).card := Finset.card_le_card hAm
  refine ⟨LinearMap.ker (kerMap (n := n) 1 (realRoots q \ Ap) (upperRoots q)),
    LinearMap.ker (kerMap (n := n) (-1) (realRoots q \ Am) (upperRoots q)), ?_, ?_, ?_, ?_⟩
  · have := finrank_ker_kerMap (n := n) 1 (realRoots q \ Ap) (upperRoots q)
    omega
  · have := finrank_ker_kerMap (n := n) (-1) (realRoots q \ Am) (upperRoots q)
    omega
  · intro v hv hv0
    have hk : kerMap (n := n) 1 (realRoots q \ Ap) (upperRoots q) v = 0 := hv
    have := eps_Q_pos hn hmon hnat hsep 1 (by norm_num) Ap (realRoots q \ Ap) rfl u v
      (fun z hz => by simpa using hu.1 z hz) hu.2.2
      (fun z hz => by
        have := congrFun hk (Sum.inl ⟨z, hz⟩); simpa [kerMap] using this)
      (fun w hw => by
        have := congrFun hk (Sum.inr ⟨w, hw⟩); simpa [kerMap] using this) hv0
    simpa using this
  · intro v hv hv0
    have hk : kerMap (n := n) (-1) (realRoots q \ Am) (upperRoots q) v = 0 := hv
    have := eps_Q_pos hn hmon hnat hsep (-1) (by norm_num) Am (realRoots q \ Am) rfl u v
      (fun z hz => by simpa using hu.2.1 z hz) hu.2.2
      (fun z hz => by
        have := congrFun hk (Sum.inl ⟨z, hz⟩); simpa [kerMap] using this)
      (fun w hw => by
        have := congrFun hk (Sum.inr ⟨w, hw⟩); simpa [kerMap] using this) hv0
    linarith

/-! ### Expansions of the trace form along a plane -/

theorem trF_lin1 (A B : ℝ[X]) (s t : ℝ) :
    trF n q (C s * A + C t * B) = s * trF n q A + t * trF n q B := by
  rw [trF_add, trF_smul, trF_smul]

theorem trF_lin_quad (U A B : ℝ[X]) (s t : ℝ) :
    trF n q (U * (C s * A + C t * B) * (C s * A + C t * B)) =
      s ^ 2 * trF n q (U * A * A) + 2 * s * t * trF n q (U * A * B) +
        t ^ 2 * trF n q (U * B * B) := by
  have h : U * (C s * A + C t * B) * (C s * A + C t * B) =
      C (s ^ 2) * (U * A * A) + C (2 * s * t) * (U * A * B) + C (t ^ 2) * (U * B * B) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [h, trF_add, trF_add, trF_smul, trF_smul, trF_smul]

theorem trF_lin_cube (A B : ℝ[X]) (s t : ℝ) :
    trF n q ((C s * A + C t * B) ^ 3) =
      s ^ 3 * trF n q (A ^ 3) + 3 * s ^ 2 * t * trF n q (A ^ 2 * B) +
        3 * s * t ^ 2 * trF n q (A * B ^ 2) + t ^ 3 * trF n q (B ^ 3) := by
  have h : (C s * A + C t * B) ^ 3 = C (s ^ 3) * A ^ 3 + C (3 * s ^ 2 * t) * (A ^ 2 * B) +
      C (3 * s * t ^ 2) * (A * B ^ 2) + C (t ^ 3) * B ^ 3 := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [h, trF_add, trF_add, trF_add, trF_smul, trF_smul, trF_smul, trF_smul]

theorem trF_lin_quint (A B : ℝ[X]) (s t : ℝ) :
    trF n q ((C s * A + C t * B) ^ 5) =
      trF n q (A ^ 5) * s ^ 5 + 5 * trF n q (A ^ 4 * B) * s ^ 4 * t +
        10 * trF n q (A ^ 3 * B ^ 2) * s ^ 3 * t ^ 2 +
        10 * trF n q (A ^ 2 * B ^ 3) * s ^ 2 * t ^ 3 +
        5 * trF n q (A * B ^ 4) * s * t ^ 4 + trF n q (B ^ 5) * t ^ 5 := by
  have h : (C s * A + C t * B) ^ 5 = C (s ^ 5) * A ^ 5 + C (5 * s ^ 4 * t) * (A ^ 4 * B) +
      C (10 * s ^ 3 * t ^ 2) * (A ^ 3 * B ^ 2) + C (10 * s ^ 2 * t ^ 3) * (A ^ 2 * B ^ 3) +
      C (5 * s * t ^ 4) * (A * B ^ 4) + C (t ^ 5) * B ^ 5 := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [h, trF_add, trF_add, trF_add, trF_add, trF_add, trF_smul, trF_smul, trF_smul, trF_smul,
    trF_smul, trF_smul]
  ring

/-- **The odd Tschirnhaus datum.** -/
theorem oddTschirnhaus : OddTschirnhaus := by
  intro n hn q hmon hnat hsep hq α hα
  have hn0 : 0 < n := by omega
  obtain ⟨Ap, Am, u, hAp, hAm, h4p, h4m, huP, huΩ, huτ, huF⟩ :=
    exists_cone_point hn hmon hnat hsep hq hα
  have hUc : PCoef (pol u) := PCoef_pol huP
  set uF : Fin n → PReal := ofR u huP with huF'
  set G := gramF n q (pol u) hq hUc with hGdef
  have hG : G.IsSymm := gramF_symm n hq (pol u) hUc
  obtain ⟨S, hS, hSv⟩ := exists_S (n := n) (q := q) hq (pol u) hUc
  have hurad : ∀ s ∈ S, uF ⬝ᵥ (G *ᵥ s) = 0 := by
    intro s hs
    have h := form_eq hq (pol u) hUc uF s
    rw [toR_ofR] at h
    have h2 := (hSv s hs).2
    rw [sq] at h2
    rw [h2] at h
    exact Subtype.ext h.symm
  obtain ⟨Dp, Dm, hDp, hDm, hpos, hneg⟩ :=
    exists_Dpm hn0 hmon hnat hsep Ap Am hAp hAm h4p h4m u huΩ
  have hp' : ∀ v ∈ Dp, v ≠ 0 → 0 < v ⬝ᵥ ((G.map (algebraMap PReal ℝ)) *ᵥ v) := by
    intro v hv hv0
    rw [hGdef, gramF_real_form]; exact hpos v hv hv0
  have hm' : ∀ v ∈ Dm, v ≠ 0 → v ⬝ᵥ ((G.map (algebraMap PReal ℝ)) *ᵥ v) < 0 := by
    intro v hv hv0
    rw [hGdef, gramF_real_form]; exact hneg v hv hv0
  obtain ⟨w₁, hw₁, w₂, hw₂, i11, i12, i22, hind⟩ :=
    exists_isotropic_pair G hG S hS uF hurad Dp Dm hDp hDm hp' hm'
  -- the plane `⟨w₁, w₂⟩` in polynomial form
  have hW1c : PCoef (pol (toR w₁)) := PCoef_pol_toR w₁
  have hW2c : PCoef (pol (toR w₂)) := PCoef_pol_toR w₂
  set W1 := pol (toR w₁) with hW1
  set W2 := pol (toR w₂) with hW2
  have hT1 := hSv w₁ hw₁
  have hT2 := hSv w₂ hw₂
  have hI11 : trF n q (pol u * W1 * W1) = 0 := by
    rw [form_eq hq (pol u) hUc w₁ w₁, i11]; rfl
  have hI12 : trF n q (pol u * W1 * W2) = 0 := by
    rw [form_eq hq (pol u) hUc w₁ w₂, i12]; rfl
  have hI22 : trF n q (pol u * W2 * W2) = 0 := by
    rw [form_eq hq (pol u) hUc w₂ w₂, i22]; rfl
  -- binary cubic zero
  have h3 : PConstructible (3 : ℝ) := by simpa using nat_Pconstructible 3
  obtain ⟨s, t, hsP, htP, hst, hcub⟩ := binary_cubic_zero
    (a := trF n q (W1 ^ 3)) (b := 3 * trF n q (W1 ^ 2 * W2))
    (c := 3 * trF n q (W1 * W2 ^ 2)) (d := trF n q (W2 ^ 3))
    (trF_Pconstructible n hq (hW1c.pow 3))
    (PConstructible.mul h3 (trF_Pconstructible n hq ((hW1c.pow 2).mul hW2c)))
    (PConstructible.mul h3 (trF_Pconstructible n hq (hW1c.mul (hW2c.pow 2))))
    (trF_Pconstructible n hq (hW2c.pow 3))
  set vvec : Fin n → ℝ := s • toR w₁ + t • toR w₂ with hvvec
  have hvP : ∀ i, PConstructible (vvec i) := fun i => by
    simp only [hvvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toR]
    exact PConstructible.add (PConstructible.mul hsP (w₁ i).2) (PConstructible.mul htP (w₂ i).2)
  set V := pol vvec with hV
  have hVeq : V = C s * W1 + C t * W2 := by rw [hV, hvvec, pol_add, pol_smul, pol_smul]
  have hVc : PCoef V := PCoef_pol hvP
  have hTV : trF n q V = 0 := by
    rw [hVeq, trF_lin1, hT1.1, hT2.1]; ring
  have hU2V : trF n q (pol u ^ 2 * V) = 0 := by
    have : pol u ^ 2 * V = C s * (pol u ^ 2 * W1) + C t * (pol u ^ 2 * W2) := by
      rw [hVeq]; ring
    rw [this, trF_lin1, hT1.2, hT2.2]; ring
  have hUVV : trF n q (pol u * V * V) = 0 := by
    rw [hVeq, trF_lin_quad, hI11, hI12, hI22]; ring
  have hV3 : trF n q (V ^ 3) = 0 := by
    rw [hVeq, trF_lin_cube]; linear_combination hcub
  -- binary quintic zero on the line `⟨u, v⟩`
  have hUc' : PCoef (pol u) := hUc
  have h5 : PConstructible (5 : ℝ) := by simpa using nat_Pconstructible 5
  have h10 : PConstructible (10 : ℝ) := by simpa using nat_Pconstructible 10
  obtain ⟨σ, τ, hσP, hτP, hστ, hquint⟩ := binary_quintic_zero
    (a := trF n q (pol u ^ 5)) (b := 5 * trF n q (pol u ^ 4 * V))
    (c := 10 * trF n q (pol u ^ 3 * V ^ 2)) (d := 10 * trF n q (pol u ^ 2 * V ^ 3))
    (e := 5 * trF n q (pol u * V ^ 4)) (f := trF n q (V ^ 5))
    (trF_Pconstructible n hq (hUc.pow 5))
    (PConstructible.mul h5 (trF_Pconstructible n hq ((hUc.pow 4).mul hVc)))
    (PConstructible.mul h10 (trF_Pconstructible n hq ((hUc.pow 3).mul (hVc.pow 2))))
    (PConstructible.mul h10 (trF_Pconstructible n hq ((hUc.pow 2).mul (hVc.pow 3))))
    (PConstructible.mul h5 (trF_Pconstructible n hq (hUc.mul (hVc.pow 4))))
    (trF_Pconstructible n hq (hVc.pow 5))
  set φvec : Fin n → ℝ := σ • u + τ • vvec with hφvec
  have hφeq : pol φvec = C σ * pol u + C τ * V := by
    rw [hφvec, pol_add, pol_smul, pol_smul]
  have hφP : ∀ i, PConstructible (φvec i) := fun i => by
    simp only [hφvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.add (PConstructible.mul hσP (huP i)) (PConstructible.mul hτP (hvP i))
  refine ⟨pol φvec, PCoef_pol hφP, pol_natDegree_lt hn0 φvec, ?_, ?_, ?_, ?_⟩
  · -- nonzero
    intro h0
    have hv0 : φvec = 0 := by
      funext i
      have := coeff_pol φvec i
      rw [h0] at this
      simpa using this.symm
    have hcomb : ∀ i, σ * u i + τ * (s * (w₁ i : ℝ) + t * (w₂ i : ℝ)) = 0 := fun i => by
      have := congrFun hv0 i
      simp only [hφvec, hvvec, toR, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at this
      linarith
    -- `u ≠ 0`
    have hu0 : ∃ i, u i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hu00 : u = 0 := funext hcon
      have hz : ∀ z : ℂ, val z u = 0 := fun z => by
        rw [hu00]; simp [val, pol]
      rcases Nat.eq_zero_or_pos Ap.card with h | h
      · have hU' : 0 < (upperRoots q).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hU'
        have := huΩ.2.2 w hw
        rw [hz w] at this; simp at this
      · obtain ⟨z, hzA⟩ := Finset.card_pos.mp h
        have := huΩ.1 z hzA
        rw [hz z] at this; simp at this
    by_cases hτ0 : τ = 0
    · have hσ0 : σ ≠ 0 := by
        rcases hστ with h | h
        · exact h
        · exact absurd hτ0 h
      obtain ⟨i, hi⟩ := hu0
      have := hcomb i
      rw [hτ0] at this
      have : σ * u i = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact hσ0 h
      · exact hi h
    · have hne : (⟨τ, hτP⟩ * ⟨s, hsP⟩ : PReal) ≠ 0 ∨ (⟨τ, hτP⟩ * ⟨t, htP⟩ : PReal) ≠ 0 := by
        rcases hst with h | h
        · left
          intro h'
          have := congrArg (fun x : PReal => (x : ℝ)) h'
          simp only [Subfield.coe_mul] at this
          exact mul_ne_zero hτ0 h this
        · right
          intro h'
          have := congrArg (fun x : PReal => (x : ℝ)) h'
          simp only [Subfield.coe_mul] at this
          exact mul_ne_zero hτ0 h this
      refine hind (⟨τ, hτP⟩ * ⟨s, hsP⟩) (⟨τ, hτP⟩ * ⟨t, htP⟩) (-⟨σ, hσP⟩) hne ?_
      funext i
      apply Subtype.ext
      have := hcomb i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Subfield.coe_add, Subfield.coe_mul,
        Subfield.coe_neg, huF', ofR]
      linarith
  · change trF n q (pol φvec) = 0
    rw [hφeq, trF_lin1, huτ, hTV]; ring
  · have : Matrix.trace ((aeval (companionN (n := n) q) (pol φvec)) ^ 3) =
        trF n q (pol φvec ^ 3) := by rw [trF, map_pow]
    rw [this, hφeq, trF_lin_cube, huF]
    have e1 : trF n q (pol u ^ 2 * V) = 0 := hU2V
    have e2 : trF n q (pol u * V ^ 2) = 0 := by rw [← hUVV]; congr 1; ring
    rw [e1, e2, hV3]; ring
  · have : Matrix.trace ((aeval (companionN (n := n) q) (pol φvec)) ^ 5) =
        trF n q (pol φvec ^ 5) := by rw [trF, map_pow]
    rw [this, hφeq, trF_lin_quint]
    linear_combination hquint

end

end Pconstructible
