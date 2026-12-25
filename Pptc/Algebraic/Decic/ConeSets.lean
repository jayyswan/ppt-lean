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
import Pptc.Algebraic.Decic.RootClasses
import Pptc.Algebraic.Decic.WittCount
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! # Pptc.Algebraic.Decic.ConeSets

Coefficient vectors `b : Fin n → ℝ`, their values `val z b` at the complex roots, the open
convex sign-pattern set `Ω` (Lemma 3 of the note), the real subspaces `D±` on which the form
`(v, w) ↦ T(x v w)` is definite for `x ∈ Ω`, and continuity of the trace functionals.
-/

open Polynomial Matrix Module

namespace Pconstructible

noncomputable section

variable {n : ℕ} {q : ℝ[X]}

/-- The value at the complex point `z` of the polynomial with coefficient vector `b`. -/
def val (z : ℂ) (b : Fin n → ℝ) : ℂ := ev z (pol b)

theorem val_eq_sum (z : ℂ) (b : Fin n → ℝ) : val z b = ∑ i : Fin n, (b i : ℂ) * z ^ (i : ℕ) := by
  simp [val, pol, ev_apply]

theorem val_add (z : ℂ) (b c : Fin n → ℝ) : val z (b + c) = val z b + val z c := by
  simp [val, pol_add]

theorem val_smul (z : ℂ) (a : ℝ) (b : Fin n → ℝ) : val z (a • b) = a * val z b := by
  simp [val, pol_smul, ev_C]

theorem val_sub (z : ℂ) (b c : Fin n → ℝ) : val z (b - c) = val z b - val z c := by
  have h := val_add z (b - c) c
  rw [sub_add_cancel] at h
  linear_combination (-1 : ℂ) * h

theorem continuous_val (z : ℂ) : Continuous (fun b : Fin n → ℝ => val z b) := by
  simp only [val_eq_sum]
  fun_prop

/-- The sign-pattern set. -/
def Omega (n : ℕ) (Ap Am Up : Finset ℂ) : Set (Fin n → ℝ) :=
  {b | (∀ z ∈ Ap, 0 < (val z b).re) ∧ (∀ z ∈ Am, (val z b).re < 0) ∧
    ∀ w ∈ Up, 0 < (val w b).im}

theorem isOpen_Omega (Ap Am Up : Finset ℂ) : IsOpen (Omega n Ap Am Up) := by
  have h1 : IsOpen {b : Fin n → ℝ | ∀ z ∈ Ap, 0 < (val z b).re} := by
    have : {b : Fin n → ℝ | ∀ z ∈ Ap, 0 < (val z b).re} = ⋂ z ∈ Ap, {b | 0 < (val z b).re} := by
      ext b; simp
    rw [this]
    exact isOpen_biInter_finset fun z _ =>
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_val z))
  have h2 : IsOpen {b : Fin n → ℝ | ∀ z ∈ Am, (val z b).re < 0} := by
    have : {b : Fin n → ℝ | ∀ z ∈ Am, (val z b).re < 0} = ⋂ z ∈ Am, {b | (val z b).re < 0} := by
      ext b; simp
    rw [this]
    exact isOpen_biInter_finset fun z _ =>
      isOpen_lt (Complex.continuous_re.comp (continuous_val z)) continuous_const
  have h3 : IsOpen {b : Fin n → ℝ | ∀ w ∈ Up, 0 < (val w b).im} := by
    have : {b : Fin n → ℝ | ∀ w ∈ Up, 0 < (val w b).im} = ⋂ w ∈ Up, {b | 0 < (val w b).im} := by
      ext b; simp
    rw [this]
    exact isOpen_biInter_finset fun z _ =>
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_val z))
  exact h1.inter (h2.inter h3)

theorem convex_comb_pos {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * a + t * c := by
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left a c) (sub_nonneg.2 ht1),
    mul_le_mul_of_nonneg_left (min_le_right a c) ht0, lt_min ha hc]

theorem Omega_segment {Ap Am Up : Finset ℂ} {b c : Fin n → ℝ} (hb : b ∈ Omega n Ap Am Up)
    (hc : c ∈ Omega n Ap Am Up) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b + t • (c - b) ∈ Omega n Ap Am Up := by
  have key : ∀ z, val z (b + t • (c - b)) = ((1 - t : ℝ) : ℂ) * val z b + (t : ℂ) * val z c := by
    intro z
    rw [val_add, val_smul, val_sub]; push_cast; ring
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun w hw => ?_⟩
  · rw [key]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    exact convex_comb_pos (hb.1 z hz) (hc.1 z hz) ht0 ht1
  · rw [key]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    have := convex_comb_pos (neg_pos.mpr (hb.2.1 z hz)) (neg_pos.mpr (hc.2.1 z hz)) ht0 ht1
    linarith
  · rw [key]
    simp only [Complex.add_im, Complex.im_ofReal_mul]
    exact convex_comb_pos (hb.2.2 w hw) (hc.2.2 w hw) ht0 ht1

/-- The trace functional `b ↦ T(pol b ^ k)` is continuous. -/
theorem continuous_trF_pow (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (k : ℕ) :
    Continuous (fun b : Fin n → ℝ => trF n q (pol b ^ k)) := by
  have : (fun b : Fin n → ℝ => trF n q (pol b ^ k)) =
      fun b => (∑ z ∈ rootSet q, (val z b) ^ k).re := by
    funext b
    rw [trF_eq_re_sum n hn hmon hnat hsep]
    simp [val]
  rw [this]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun z _ =>
    (continuous_val z).pow k)

/-! ### The definite subspaces -/

/-- The linear conditions cutting out `D_ε`: the values at `Rk` vanish (real roots outside the
sign set), and `Im v = -ε Re v` at the roots in `Up`. -/
def kerMap (ε : ℝ) (Rk Up : Finset ℂ) : (Fin n → ℝ) →ₗ[ℝ] ((↥Rk ⊕ ↥Up) → ℝ) where
  toFun b := Sum.elim (fun z => (val (z : ℂ) b).re)
    (fun w => (val (w : ℂ) b).im + ε * (val (w : ℂ) b).re)
  map_add' b c := by
    funext x; rcases x with z | w
    · simp [val_add]
    · simp [val_add]; ring
  map_smul' a b := by
    funext x; rcases x with z | w
    · simp [val_smul]
    · simp [val_smul]; ring

theorem finrank_ker_kerMap (ε : ℝ) (Rk Up : Finset ℂ) :
    n ≤ finrank ℝ (LinearMap.ker (kerMap (n := n) ε Rk Up)) + (Rk.card + Up.card) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (kerMap (n := n) ε Rk Up)
  have h2 : finrank ℝ (LinearMap.range (kerMap (n := n) ε Rk Up)) ≤
      finrank ℝ ((↥Rk ⊕ ↥Up) → ℝ) := Submodule.finrank_le _
  have h3 : finrank ℝ ((↥Rk ⊕ ↥Up) → ℝ) = Rk.card + Up.card := by
    simp [Module.finrank_fintype_fun_eq_card]
  simp only [finrank_fin_fun] at h1
  omega

theorem val_eq_zero_imp (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n) (hsep : q.Separable)
    (b : Fin n → ℝ) (h : ∀ z ∈ rootSet q, val z b = 0) : b = 0 := by
  have hcard := card_rootSet n hmon hnat hsep
  have hdeg : (pol b).natDegree < n := pol_natDegree_lt hn b
  have hz : (pol b).map (algebraMap ℝ ℂ) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (rootSet q) h ?_
    rw [hcard, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact hdeg
  have hp : pol b = 0 := (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp hz
  funext i
  have := coeff_pol b i
  rw [hp] at this
  simpa using this.symm

/-- The quadratic form `T(x v²)` as a sum over real roots and upper-half-plane roots. -/
theorem Qform (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n) (hsep : q.Separable)
    (x b : Fin n → ℝ) :
    trF n q (pol x * pol b * pol b) =
      ∑ z ∈ (rootSet q).filter (fun z => z.im = 0), (val z x * val z b ^ 2).re +
      ∑ w ∈ (rootSet q).filter (fun z => 0 < z.im), 2 * (val w x * val w b ^ 2).re := by
  have hq : q ≠ 0 := hmon.ne_zero
  have hZ : ∀ z ∈ rootSet q, starRingEnd ℂ z ∈ rootSet q := fun z hz => conj_mem_rootSet hq hz
  rw [trF_eq_re_sum n hn hmon hnat hsep]
  have : ∀ z, ev z (pol x * pol b * pol b) = val z x * val z b ^ 2 := fun z => by
    simp [val]; ring
  simp only [this]
  rw [sum_split _ hZ, Complex.add_re, Complex.re_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have hcv : ∀ y : Fin n → ℝ, val (starRingEnd ℂ w) y = starRingEnd ℂ (val w y) := fun y =>
    ev_conj w (pol y)
  rw [hcv x, hcv b, ← map_pow, ← map_mul, Complex.add_re, Complex.conj_re]
  ring

/-- **Definiteness.** For `x` in the sign pattern and `b` in `D_ε`, `ε · T(x b²) > 0`. -/
theorem eps_Q_pos (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n) (hsep : q.Separable)
    (ε : ℝ) (hε : ε ^ 2 = 1) (Ap Rk : Finset ℂ)
    (hRk : Rk = (rootSet q).filter (fun z => z.im = 0) \ Ap)
    (x b : Fin n → ℝ) (hx1 : ∀ z ∈ Ap, 0 < ε * (val z x).re)
    (hx2 : ∀ w ∈ (rootSet q).filter (fun z => 0 < z.im), 0 < (val w x).im)
    (hb1 : ∀ z ∈ Rk, (val z b).re = 0)
    (hb2 : ∀ w ∈ (rootSet q).filter (fun z => 0 < z.im),
      (val w b).im + ε * (val w b).re = 0)
    (hb0 : b ≠ 0) : 0 < ε * trF n q (pol x * pol b * pol b) := by
  have hq : q ≠ 0 := hmon.ne_zero
  have hZ : ∀ z ∈ rootSet q, starRingEnd ℂ z ∈ rootSet q := fun z hz => conj_mem_rootSet hq hz
  rw [Qform hn hmon hnat hsep, mul_add, Finset.mul_sum, Finset.mul_sum]
  set R := (rootSet q).filter (fun z => z.im = 0) with hR
  set U := (rootSet q).filter (fun z => 0 < z.im) with hU
  -- pointwise facts
  have hRterm : ∀ z ∈ R, 0 ≤ ε * (val z x * val z b ^ 2).re ∧
      (val z b ≠ 0 → z ∈ Ap → 0 < ε * (val z x * val z b ^ 2).re) := by
    intro z hz
    have hzim : z.im = 0 := (Finset.mem_filter.mp hz).2
    have hvim : (val z b).im = 0 := ev_real z hzim (pol b)
    have hsq : (val z b ^ 2).im = 0 := by simp [pow_two, Complex.mul_im, hvim]
    have hsq' : (val z b ^ 2).re = (val z b).re ^ 2 := by simp [pow_two, Complex.mul_re, hvim]
    have hexp : (val z x * val z b ^ 2).re = (val z x).re * (val z b).re ^ 2 := by
      rw [Complex.mul_re, hsq, hsq']; ring
    by_cases hA : z ∈ Ap
    · have := hx1 z hA
      rw [hexp]
      refine ⟨by nlinarith [sq_nonneg (val z b).re], fun hv _ => ?_⟩
      have hre : (val z b).re ≠ 0 := fun h => hv (Complex.ext h hvim)
      have : 0 < (val z b).re ^ 2 := by positivity
      nlinarith
    · have hzR : z ∈ Rk := by rw [hRk]; exact Finset.mem_sdiff.mpr ⟨hz, hA⟩
      have hre := hb1 z hzR
      have : val z b = 0 := Complex.ext hre hvim
      rw [this]; simp
  have hUterm : ∀ w ∈ U, 0 ≤ ε * (2 * (val w x * val w b ^ 2).re) ∧
      (val w b ≠ 0 → 0 < ε * (2 * (val w x * val w b ^ 2).re)) := by
    intro w hw
    have h2 := hb2 w hw
    have hxi := hx2 w hw
    have hexp : ε * (2 * (val w x * val w b ^ 2).re) = 4 * (val w x).im * (val w b).re ^ 2 := by
      have him : (val w b).im = -ε * (val w b).re := by linarith
      have e1 : (val w b ^ 2).re = (val w b).re ^ 2 - (val w b).im ^ 2 := by
        rw [pow_two, Complex.mul_re]; ring
      have e2 : (val w b ^ 2).im = 2 * (val w b).re * (val w b).im := by
        rw [pow_two, Complex.mul_im]; ring
      rw [Complex.mul_re, e1, e2, him]
      linear_combination (4 * (val w x).im * (val w b).re ^ 2 -
        2 * ε * (val w x).re * (val w b).re ^ 2) * hε
    rw [hexp]
    refine ⟨by positivity, fun hv => ?_⟩
    have hre : (val w b).re ≠ 0 := by
      intro h
      apply hv
      have him : (val w b).im = -ε * (val w b).re := by linarith
      exact Complex.ext h (by simp [him, h])
    have : 0 < (val w b).re ^ 2 := by positivity
    positivity
  -- some nonzero value
  have hex : ∃ z ∈ rootSet q, val z b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb0 (val_eq_zero_imp hn hmon hnat hsep b hcon)
  obtain ⟨z, hzZ, hzne⟩ := hex
  have hpos : (∃ y ∈ R, val y b ≠ 0 ∧ y ∈ Ap) ∨ ∃ w ∈ U, val w b ≠ 0 := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · right
      refine ⟨starRingEnd ℂ z, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hZ z hzZ, by simpa using h⟩
      · rw [show val (starRingEnd ℂ z) b = starRingEnd ℂ (val z b) from ev_conj z (pol b)]
        simpa using hzne
    · left
      refine ⟨z, Finset.mem_filter.mpr ⟨hzZ, h⟩, hzne, ?_⟩
      by_contra hA
      have hzR : z ∈ Rk := by
        rw [hRk]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hzZ, h⟩, hA⟩
      have hre := hb1 z hzR
      exact hzne (Complex.ext hre (ev_real z h (pol b)))
    · right
      exact ⟨z, Finset.mem_filter.mpr ⟨hzZ, h⟩, hzne⟩
  have hsR : 0 ≤ ∑ z ∈ R, ε * (val z x * val z b ^ 2).re :=
    Finset.sum_nonneg fun z hz => (hRterm z hz).1
  have hsU : 0 ≤ ∑ w ∈ U, ε * (2 * (val w x * val w b ^ 2).re) :=
    Finset.sum_nonneg fun w hw => (hUterm w hw).1
  rcases hpos with ⟨y, hy, hyne, hyA⟩ | ⟨w, hw, hwne⟩
  · have : 0 < ∑ z ∈ R, ε * (val z x * val z b ^ 2).re :=
      Finset.sum_pos' (fun z hz => (hRterm z hz).1) ⟨y, hy, (hRterm y hy).2 hyne hyA⟩
    linarith
  · have : 0 < ∑ w ∈ U, ε * (2 * (val w x * val w b ^ 2).re) :=
      Finset.sum_pos' (fun z hz => (hUterm z hz).1) ⟨w, hw, (hUterm w hw).2 hwne⟩
    linarith

end

end Pconstructible
