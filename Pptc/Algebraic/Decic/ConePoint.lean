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
import Pptc.Algebraic.Decic.ConeSets
import Pptc.Algebraic.DegreeAtMost5

/-! # Pptc.Algebraic.Decic.ConePoint

Lemma 3 of `notes/beyond-octics/D9-D10-quintic-graphs.md`: a P-constructible point `u` of the
trace-zero hyperplane with `T(u³) = 0` and the required sign pattern at the roots. The starting
point `x₀` takes the value pattern `g₀` of `RootClasses`; the direction `e = x₀² - (T(x₀²)/n)`
makes `T((x₀ + t e)³)` change sign at `t = 0`; rational points near `x₀ ± t e` (corrected back to
the hyperplane) are P-points; the cubic `T` along their segment has a root in `P`.
-/

open Polynomial Matrix Module

namespace Pconstructible

noncomputable section

variable {n : ℕ} {q : ℝ[X]}

/-- The real roots of `q`. -/
abbrev realRoots (q : ℝ[X]) : Finset ℂ := (rootSet q).filter (fun z => z.im = 0)

/-- The roots in the open upper half plane. -/
abbrev upperRoots (q : ℝ[X]) : Finset ℂ := (rootSet q).filter (fun z => 0 < z.im)

theorem exists_pattern (hn : n = 9 ∨ n = 10) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) {α : ℝ} (hα : q.eval α = 0) :
    ∃ Ap Am : Finset ℂ, Ap ⊆ realRoots q ∧ Am ⊆ realRoots q ∧ Disjoint Ap Am ∧
      Ap.card + (upperRoots q).card = 4 ∧ Am.card + (upperRoots q).card = 4 := by
  have hq : q ≠ 0 := hmon.ne_zero
  have hZ : ∀ z ∈ rootSet q, starRingEnd ℂ z ∈ rootSet q := fun z hz => conj_mem_rootSet hq hz
  have hn0 : 0 < n := by omega
  have hcard := card_rootSet n hmon hnat hsep
  have hsplit := card_split (rootSet q) hZ
  have hαR : (α : ℂ) ∈ realRoots q := by
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    rw [mem_rootSet hq, Polynomial.eval_map,
      show (α : ℂ) = algebraMap ℝ ℂ α from rfl, Polynomial.eval₂_at_apply, hα]
    simp
  have hR1 : 1 ≤ (realRoots q).card := Finset.card_pos.mpr ⟨_, hαR⟩
  set s := (upperRoots q).card with hs
  set r := (realRoots q).card with hr
  have hrs : n = r + 2 * s := by rw [← hcard]; exact hsplit
  have hs4 : s ≤ 4 := by omega
  obtain ⟨Ap, hApR, hApc⟩ := Finset.exists_subset_card_eq (s := realRoots q) (n := 4 - s)
    (by omega)
  have hcd : (4 - s) ≤ (realRoots q \ Ap).card := by
    rw [Finset.card_sdiff_of_subset hApR]; omega
  obtain ⟨Am, hAmR, hAmc⟩ := Finset.exists_subset_card_eq (s := realRoots q \ Ap) (n := 4 - s) hcd
  refine ⟨Ap, Am, hApR, hAmR.trans Finset.sdiff_subset, ?_, by omega, by omega⟩
  exact Finset.disjoint_left.mpr fun z hz hz' => (Finset.mem_sdiff.mp (hAmR hz')).2 hz

theorem trF_of_values (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (ψ : ℝ[X]) (f : ℂ → ℂ) (hf : ∀ z ∈ rootSet q, ev z ψ = f z) :
    trF n q ψ = (∑ z ∈ rootSet q, f z).re := by
  rw [trF_eq_re_sum n hn hmon hnat hsep]
  exact congrArg Complex.re (Finset.sum_congr rfl hf)

/-- The starting vector `x₀` and the direction `e`. -/
theorem exists_base_vectors (hn : n = 9 ∨ n = 10) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (Ap Am : Finset ℂ) (hAp : Ap ⊆ realRoots q) (hAm : Am ⊆ realRoots q)
    (hdisj : Disjoint Ap Am) (h4p : Ap.card + (upperRoots q).card = 4)
    (h4m : Am.card + (upperRoots q).card = 4) :
    ∃ b e : Fin n → ℝ, (∀ z ∈ Ap, val z b = 1) ∧ (∀ z ∈ Am, val z b = -1) ∧
      (∀ w ∈ upperRoots q, val w b = Complex.I) ∧
      trF n q (pol b) = 0 ∧ trF n q (pol b ^ 3) = 0 ∧ trF n q (pol e) = 0 ∧
      0 < trF n q (pol b ^ 2 * pol e) := by
  have hq : q ≠ 0 := hmon.ne_zero
  have hZ : ∀ z ∈ rootSet q, starRingEnd ℂ z ∈ rootSet q := fun z hz => conj_mem_rootSet hq hz
  have hn0 : 0 < n := by omega
  have hcard := card_rootSet n hmon hnat hsep
  have hApim : ∀ z ∈ Ap, z.im = 0 := fun z hz => (Finset.mem_filter.mp (hAp hz)).2
  have hAmim : ∀ z ∈ Am, z.im = 0 := fun z hz => (Finset.mem_filter.mp (hAm hz)).2
  set m := Ap.card with hm
  set s := (upperRoots q).card with hs
  have hmm : Am.card = m := by omega
  have hms : m + s = 4 := h4p
  -- sums of powers of the value pattern
  have hS : ∀ k, 1 ≤ k → ∑ z ∈ rootSet q, (g0 Ap Am z) ^ k =
      (m : ℂ) + (-1) ^ k * (m : ℂ) + (s : ℂ) * (Complex.I ^ k + (-Complex.I) ^ k) := by
    intro k hk
    rw [sum_g0_pow (rootSet q) hZ Ap Am hAp hAm hdisj k hk, hmm]
  have hS1 : ∑ z ∈ rootSet q, (g0 Ap Am z) ^ 1 = 0 := by rw [hS 1 le_rfl]; ring
  have hS3 : ∑ z ∈ rootSet q, (g0 Ap Am z) ^ 3 = 0 := by
    rw [hS 3 (by norm_num)]
    have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have h2 : (-Complex.I) ^ 3 = Complex.I := by
      rw [show (-Complex.I) ^ 3 = -(Complex.I ^ 3) by ring, this]; ring
    rw [this, h2]; ring
  have hS2 : ∑ z ∈ rootSet q, (g0 Ap Am z) ^ 2 = (2 * m - 2 * s : ℝ) := by
    rw [hS 2 (by norm_num)]
    have : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [this, Complex.I_sq]; push_cast; ring
  have hS4 : ∑ z ∈ rootSet q, (g0 Ap Am z) ^ 4 = (2 * m + 2 * s : ℝ) := by
    rw [hS 4 (by norm_num)]
    have h1 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    have h2 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, h1]; ring
    rw [h1, h2]; push_cast; ring
  -- the polynomial `x₀`
  obtain ⟨p₀, hp₀deg, hp₀⟩ := exists_real_poly_values n hn0 hmon hnat hsep (g0 Ap Am)
    (fun z _ => g0_conj Ap Am hApim hAmim z)
  set c : ℂ := (((2 * m - 2 * s : ℝ) / n : ℝ) : ℂ) with hc
  obtain ⟨pe, hpedeg, hpe⟩ := exists_real_poly_values n hn0 hmon hnat hsep
    (fun z => g0 Ap Am z ^ 2 - c)
    (fun z _ => by
      rw [g0_conj Ap Am hApim hAmim z, map_sub, map_pow, hc, Complex.conj_ofReal])
  have hb : pol (fun i : Fin n => p₀.coeff i) = p₀ := pol_coeff p₀ hp₀deg
  have he : pol (fun i : Fin n => pe.coeff i) = pe := pol_coeff pe hpedeg
  have hvb : ∀ z ∈ rootSet q, val z (fun i : Fin n => p₀.coeff i) = g0 Ap Am z := fun z hz => by
    simp only [val, hb]; exact hp₀ z hz
  have hRsub : ∀ z ∈ Ap, z ∈ rootSet q := fun z hz => (Finset.mem_filter.mp (hAp hz)).1
  have hRsub' : ∀ z ∈ Am, z ∈ rootSet q := fun z hz => (Finset.mem_filter.mp (hAm hz)).1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hcn : (n : ℂ) * c = ((2 * m - 2 * s : ℝ) : ℂ) := by
    rw [hc]; push_cast; field_simp
  refine ⟨fun i => p₀.coeff i, fun i => pe.coeff i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hvb z (hRsub z hz)]; simp [g0, hz]
  · intro z hz
    have hnA : z ∉ Ap := fun h => (Finset.disjoint_left.mp hdisj h) hz
    rw [hvb z (hRsub' z hz)]; simp [g0, hz, hnA]
  · intro w hw
    have hw' := Finset.mem_filter.mp hw
    have hnA : w ∉ Ap := fun h => by have := hApim w h; linarith [hw'.2]
    have hnAm : w ∉ Am := fun h => by have := hAmim w h; linarith [hw'.2]
    rw [hvb w hw'.1]; simp [g0, hnA, hnAm, hw'.2]
  · rw [hb, trF_of_values (by omega) hmon hnat hsep p₀ (g0 Ap Am) (fun z hz => hp₀ z hz)]
    have := hS1; simp only [pow_one] at this; rw [this]; simp
  · have hev : ∀ z ∈ rootSet q, ev z (p₀ ^ 3) = g0 Ap Am z ^ 3 := by
      intro z hz
      rw [map_pow, ev_apply, hp₀ z hz]
    rw [hb, trF_of_values (by omega) hmon hnat hsep (p₀ ^ 3) (fun z => g0 Ap Am z ^ 3) hev]
    rw [hS3]; simp
  · rw [he, trF_of_values (by omega) hmon hnat hsep pe (fun z => g0 Ap Am z ^ 2 - c)
      (fun z hz => hpe z hz)]
    rw [Finset.sum_sub_distrib, hS2, Finset.sum_const, hcard, nsmul_eq_mul, hcn]; simp
  · have hev : ∀ z ∈ rootSet q, ev z (p₀ ^ 2 * pe) =
        g0 Ap Am z ^ 2 * (g0 Ap Am z ^ 2 - c) := by
      intro z hz
      rw [map_mul, map_pow, ev_apply, ev_apply, hp₀ z hz, hpe z hz]
    rw [hb, he, trF_of_values (by omega) hmon hnat hsep (p₀ ^ 2 * pe)
      (fun z => g0 Ap Am z ^ 2 * (g0 Ap Am z ^ 2 - c)) hev]
    have : ∑ z ∈ rootSet q, g0 Ap Am z ^ 2 * (g0 Ap Am z ^ 2 - c) =
        ((2 * m + 2 * s : ℝ) : ℂ) - c * ((2 * m - 2 * s : ℝ) : ℂ) := by
      have e : ∀ z, g0 Ap Am z ^ 2 * (g0 Ap Am z ^ 2 - c) =
          g0 Ap Am z ^ 4 - c * g0 Ap Am z ^ 2 := fun z => by ring
      simp only [e]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hS4, hS2]
    rw [this, hc]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have hmr : (m : ℝ) + s = 4 := by exact_mod_cast hms
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hnr : (9 : ℝ) ≤ n := by rcases hn with h | h <;> simp [h] <;> norm_num
    have hd : (2 * m - 2 * s : ℝ) ^ 2 ≤ 64 := by nlinarith
    rw [show ((2 * (m : ℝ) + 2 * s) : ℝ) = 8 by linarith]
    rw [show ((2 * m - 2 * s : ℝ) / n * (2 * m - 2 * s : ℝ)) =
      (2 * m - 2 * s : ℝ) ^ 2 / n by ring]
    have : (2 * m - 2 * s : ℝ) ^ 2 / n < 8 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith

/-! ### Linear and cubic behaviour along a line -/

theorem trF_sub (n : ℕ) (a b : ℝ[X]) : trF n q (a - b) = trF n q a - trF n q b := by
  simp [trF, map_sub, Matrix.trace_sub]

/-- The cubic trace functional along a line. -/
theorem F3_line (n : ℕ) (a c : Fin n → ℝ) (t : ℝ) :
    trF n q (pol (a + t • c) ^ 3) = trF n q (pol a ^ 3) + 3 * t * trF n q (pol a ^ 2 * pol c) +
      3 * t ^ 2 * trF n q (pol a * pol c ^ 2) + t ^ 3 * trF n q (pol c ^ 3) := by
  have h : pol (a + t • c) ^ 3 = pol a ^ 3 + C (3 * t) * (pol a ^ 2 * pol c) +
      C (3 * t ^ 2) * (pol a * pol c ^ 2) + C (t ^ 3) * pol c ^ 3 := by
    rw [pol_add, pol_smul]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [h, trF_add, trF_add, trF_add, trF_smul, trF_smul, trF_smul]

/-- `T` is linear along a line. -/
theorem tau_line (n : ℕ) (a c : Fin n → ℝ) (t : ℝ) :
    trF n q (pol (a + t • c)) = trF n q (pol a) + t * trF n q (pol c) := by
  rw [pol_add, pol_smul, trF_add, trF_smul]

theorem exists_cone_sign_change (Ω : Set (Fin n → ℝ)) (hΩ : IsOpen Ω) (b e : Fin n → ℝ) (hb : b ∈ Ω)
    (hF : trF n q (pol b ^ 3) = 0) (hA : 0 < trF n q (pol b ^ 2 * pol e)) :
    ∃ t : ℝ, 0 < t ∧ b + t • e ∈ Ω ∧ b + (-t) • e ∈ Ω ∧
      0 < trF n q (pol (b + t • e) ^ 3) ∧ trF n q (pol (b + (-t) • e) ^ 3) < 0 := by
  set A := trF n q (pol b ^ 2 * pol e) with hAdef
  set B := trF n q (pol b * pol e ^ 2) with hBdef
  set C' := trF n q (pol e ^ 3) with hCdef
  have hline : ∀ t : ℝ, trF n q (pol (b + t • e) ^ 3) = t * (3 * A + 3 * B * t + C' * t ^ 2) := by
    intro t; rw [F3_line, hF]; ring
  have hev1 : ∀ᶠ t in nhds (0 : ℝ), 0 < 3 * A + 3 * B * t + C' * t ^ 2 := by
    have hc : Continuous (fun t : ℝ => 3 * A + 3 * B * t + C' * t ^ 2) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using (by linarith : 0 < 3 * A)))
  have hev2 : ∀ᶠ t in nhds (0 : ℝ), b + t • e ∈ Ω := by
    have hc : Continuous (fun t : ℝ => b + t • e) := by fun_prop
    exact hc.continuousAt.eventually (hΩ.mem_nhds (by simpa using hb))
  have hev3 : ∀ᶠ t in nhds (0 : ℝ), b + (-t) • e ∈ Ω := by
    have hc : Continuous (fun t : ℝ => b + (-t) • e) := by fun_prop
    exact hc.continuousAt.eventually (hΩ.mem_nhds (by simpa using hb))
  have hev4 : ∀ᶠ t in nhds (0 : ℝ), 0 < 3 * A + 3 * B * (-t) + C' * (-t) ^ 2 := by
    have hc : Continuous (fun t : ℝ => 3 * A + 3 * B * (-t) + C' * (-t) ^ 2) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using (by linarith : 0 < 3 * A)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hev1.and hev2).and (hev3.and hev4))
  refine ⟨δ / 2, by positivity, ?_⟩
  have hmem : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq]; simp only [sub_zero]; rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hball hmem
  refine ⟨h2, h3, ?_, ?_⟩
  · rw [hline]; exact mul_pos (by positivity) h1
  · rw [hline]; exact mul_neg_of_neg_of_pos (by linarith) h4

/-! ### P-points near a point of the hyperplane -/

/-- The coefficient vector of the constant polynomial `1`. -/
def oneVec (hn : 0 < n) : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1

theorem pol_oneVec (hn : 0 < n) : pol (oneVec hn) = 1 := by
  simp only [pol, oneVec]
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Projection to the hyperplane `T = 0` along the constants. -/
def hproj (q : ℝ[X]) (hn : 0 < n) (y : Fin n → ℝ) : Fin n → ℝ :=
  y + (-(trF n q (pol y) / n)) • oneVec hn

theorem tau_hproj (hn : 0 < n) (y : Fin n → ℝ) : trF n q (pol (hproj q hn y)) = 0 := by
  rw [hproj, tau_line, pol_oneVec, trF_one]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem hproj_of_tau_zero (hn : 0 < n) {a : Fin n → ℝ} (ha : trF n q (pol a) = 0) :
    hproj q hn a = a := by
  simp [hproj, ha]

theorem continuous_hproj (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) : Continuous (hproj q hn) := by
  have h1 : Continuous (fun y : Fin n → ℝ => trF n q (pol y)) := by
    simpa using continuous_trF_pow hn hmon hnat hsep 1
  unfold hproj
  fun_prop

theorem exists_rat_point_near (U : Set (Fin n → ℝ)) (hU : IsOpen U) (a : Fin n → ℝ)
    (ha : a ∈ U) : ∃ y : Fin n → ℝ, y ∈ U ∧ ∀ i, ∃ r : ℚ, y i = r := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have : ∀ i, ∃ r : ℚ, a i - ε / 2 < r ∧ (r : ℝ) < a i + ε / 2 := fun i =>
    exists_rat_btwn (by linarith)
  choose r hr using this
  refine ⟨fun i => (r i : ℝ), hball ?_, fun i => ⟨r i, rfl⟩⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(hr i).1, (hr i).2]

theorem coord_hproj_Pconstructible (hn : 0 < n) (hq : ∀ k, PConstructible (q.coeff k))
    (y : Fin n → ℝ) (hy : ∀ i, PConstructible (y i)) (i : Fin n) :
    PConstructible (hproj q hn y i) := by
  have hτ : PConstructible (trF n q (pol y)) := trF_Pconstructible n hq (PCoef_pol hy)
  have hnP : PConstructible (n : ℝ) := nat_Pconstructible n
  simp only [hproj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine PConstructible.add (hy i) (PConstructible.mul ?_ ?_)
  · exact neg_Pconstructible (PConstructible.div hτ hnP)
  · simp only [oneVec, Pi.single_apply]
    split_ifs
    · exact PConstructible.base_one
    · exact zero_Pconstructible

/-- A P-point of the hyperplane inside any open set around a point of the hyperplane. -/
theorem exists_P_point (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (hq : ∀ k, PConstructible (q.coeff k)) (O : Set (Fin n → ℝ))
    (hO : IsOpen O) (a : Fin n → ℝ) (haO : a ∈ O) (ha : trF n q (pol a) = 0) :
    ∃ u : Fin n → ℝ, u ∈ O ∧ trF n q (pol u) = 0 ∧ ∀ i, PConstructible (u i) := by
  have hU : IsOpen (hproj q hn ⁻¹' O) := hO.preimage (continuous_hproj hn hmon hnat hsep)
  obtain ⟨y, hyU, hyr⟩ := exists_rat_point_near _ hU a (by simpa [hproj_of_tau_zero hn ha] using haO)
  refine ⟨hproj q hn y, hyU, tau_hproj hn y, ?_⟩
  intro i
  refine coord_hproj_Pconstructible hn hq y (fun j => ?_) i
  obtain ⟨r, hr⟩ := hyr j
  rw [hr]; exact rat_Pconstructible r

/-! ### The segment and the cone point -/

theorem exists_P_root_on_segment (hq : ∀ k, PConstructible (q.coeff k)) (um up : Fin n → ℝ)
    (hm : ∀ i, PConstructible (um i)) (hp : ∀ i, PConstructible (up i))
    (hneg : trF n q (pol um ^ 3) < 0) (hpos : 0 < trF n q (pol up ^ 3)) :
    ∃ t : ℝ, PConstructible t ∧ 0 ≤ t ∧ t ≤ 1 ∧
      trF n q (pol (um + t • (up - um)) ^ 3) = 0 := by
  set c : Fin n → ℝ := up - um with hc
  have hcP : ∀ i, PConstructible (c i) := fun i => by
    simp only [hc, Pi.sub_apply]; exact PConstructible.sub (hp i) (hm i)
  have hPm : PCoef (pol um) := PCoef_pol hm
  have hPc : PCoef (pol c) := PCoef_pol hcP
  set k0 := trF n q (pol um ^ 3) with hk0
  set k1 := trF n q (pol um ^ 2 * pol c) with hk1
  set k2 := trF n q (pol um * pol c ^ 2) with hk2
  set k3 := trF n q (pol c ^ 3) with hk3
  have h3 : PConstructible (3 : ℝ) := by simpa using nat_Pconstructible 3
  have hk0P : PConstructible k0 := trF_Pconstructible n hq (hPm.pow 3)
  have hk1P : PConstructible k1 := trF_Pconstructible n hq ((hPm.pow 2).mul hPc)
  have hk2P : PConstructible k2 := trF_Pconstructible n hq (hPm.mul (hPc.pow 2))
  have hk3P : PConstructible k3 := trF_Pconstructible n hq (hPc.pow 3)
  set Gp : ℝ[X] := C k0 + C (3 * k1) * X ^ 1 + C (3 * k2) * X ^ 2 + C k3 * X ^ 3 with hGp
  have hG : ∀ t : ℝ, Gp.eval t = trF n q (pol (um + t • c) ^ 3) := by
    intro t; rw [F3_line]; simp only [hGp]; simp; ring
  have hGP : PCoef Gp :=
    (((PCoef.C hk0P).add (PCoef.C_mul (PConstructible.mul h3 hk1P) (PCoef.X_pow 1))).add
      (PCoef.C_mul (PConstructible.mul h3 hk2P) (PCoef.X_pow 2))).add
      (PCoef.C_mul hk3P (PCoef.X_pow 3))
  have hG0 : Gp.eval 0 < 0 := by rw [hG]; simpa using hneg
  have hG1 : 0 < Gp.eval 1 := by
    rw [hG]; simp only [one_smul, hc, add_sub_cancel]; exact hpos
  have hcont : ContinuousOn (fun t => Gp.eval t) (Set.Icc 0 1) := (Polynomial.continuous Gp).continuousOn
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one) hcont ⟨hG0.le, hG1.le⟩
  have hne : Gp ≠ 0 := fun h => by rw [h] at hG1; simp at hG1
  have hdeg : Gp.natDegree ≤ 5 := by
    have : Gp.natDegree ≤ 3 := by simp only [hGp]; compute_degree
    omega
  refine ⟨t, root_Pconstructible_le_five_coeffs hne hdeg hGP ht0, ht.1, ht.2, ?_⟩
  rw [← hG]; exact ht0

theorem tau_sub (n : ℕ) (a b : Fin n → ℝ) :
    trF n q (pol (a - b)) = trF n q (pol a) - trF n q (pol b) := by
  rw [show a - b = a + (-1 : ℝ) • b by simp [sub_eq_add_neg], tau_line]; ring

/-- **The cone point** (Lemma 3 of the note). -/
theorem exists_cone_point (hn : n = 9 ∨ n = 10) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (hq : ∀ k, PConstructible (q.coeff k)) {α : ℝ} (hα : q.eval α = 0) :
    ∃ (Ap Am : Finset ℂ) (u : Fin n → ℝ), Ap ⊆ realRoots q ∧ Am ⊆ realRoots q ∧
      Ap.card + (upperRoots q).card = 4 ∧ Am.card + (upperRoots q).card = 4 ∧
      (∀ i, PConstructible (u i)) ∧ u ∈ Omega n Ap Am (upperRoots q) ∧
      trF n q (pol u) = 0 ∧ trF n q (pol u ^ 3) = 0 := by
  have hn0 : 0 < n := by omega
  obtain ⟨Ap, Am, hAp, hAm, hdisj, h4p, h4m⟩ := exists_pattern hn hmon hnat hsep hα
  obtain ⟨b, e, hb1, hb2, hb3, hτb, hF, hτe, hA⟩ :=
    exists_base_vectors hn hmon hnat hsep Ap Am hAp hAm hdisj h4p h4m
  have hbΩ : b ∈ Omega n Ap Am (upperRoots q) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun w hw => ?_⟩
    · rw [hb1 z hz]; simp
    · rw [hb2 z hz]; simp
    · rw [hb3 w hw]; simp
  have hΩ := isOpen_Omega (n := n) Ap Am (upperRoots q)
  obtain ⟨t, ht, hΩp, hΩm, hFp, hFm⟩ := exists_cone_sign_change _ hΩ b e hbΩ hF hA
  have hτp : trF n q (pol (b + t • e)) = 0 := by rw [tau_line, hτb, hτe]; ring
  have hτm : trF n q (pol (b + (-t) • e)) = 0 := by rw [tau_line, hτb, hτe]; ring
  have hc3 := continuous_trF_pow (n := n) hn0 hmon hnat hsep 3
  obtain ⟨up, hupO, hτup, hupP⟩ := exists_P_point hn0 hmon hnat hsep hq
    (Omega n Ap Am (upperRoots q) ∩ {y | 0 < trF n q (pol y ^ 3)})
    (hΩ.inter (isOpen_lt continuous_const hc3)) (b + t • e) ⟨hΩp, hFp⟩ hτp
  obtain ⟨um, humO, hτum, humP⟩ := exists_P_point hn0 hmon hnat hsep hq
    (Omega n Ap Am (upperRoots q) ∩ {y | trF n q (pol y ^ 3) < 0})
    (hΩ.inter (isOpen_lt hc3 continuous_const)) (b + (-t) • e) ⟨hΩm, hFm⟩ hτm
  obtain ⟨t₀, ht₀P, ht₀0, ht₀1, hroot⟩ := exists_P_root_on_segment hq um up humP hupP
    humO.2 hupO.2
  refine ⟨Ap, Am, um + t₀ • (up - um), hAp, hAm, h4p, h4m, ?_, ?_, ?_, hroot⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact PConstructible.add (humP i) (PConstructible.mul ht₀P
      (PConstructible.sub (hupP i) (humP i)))
  · exact Omega_segment humO.1 hupO.1 ht₀0 ht₀1
  · rw [tau_line, tau_sub, hτup, hτum]; ring

end

end Pconstructible
