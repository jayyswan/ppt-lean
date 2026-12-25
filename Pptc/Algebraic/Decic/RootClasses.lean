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
import Pptc.Algebraic.Decic.TraceForm

/-! # Pptc.Algebraic.Decic.RootClasses

The complex roots of a monic separable real `q` split into real roots `R`, roots with positive
imaginary part `U`, and their conjugates. The trace form as the real part of a sum over the
roots, and the value pattern `g₀` of the starting point `x₀` of
`notes/beyond-octics/D9-D10-quintic-graphs.md` (Lemma 3 and §3.2): `+1` on `m` real roots, `-1`
on `m` other real roots, `0` on the remaining real roots, `i` on `U` and `-i` on the conjugates.
-/

open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-- Evaluation of a real polynomial at a complex point. -/
def ev (z : ℂ) : ℝ[X] →+* ℂ :=
  (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (algebraMap ℝ ℂ))

theorem ev_apply (z : ℂ) (p : ℝ[X]) : ev z p = (p.map (algebraMap ℝ ℂ)).eval z := rfl

theorem ev_conj (z : ℂ) (p : ℝ[X]) : ev (starRingEnd ℂ z) p = starRingEnd ℂ (ev z p) := by
  simp only [ev_apply, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, map_mul,
    map_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.conj_ofReal]

theorem ev_real (z : ℂ) (hz : z.im = 0) (p : ℝ[X]) : (ev z p).im = 0 := by
  have : starRingEnd ℂ z = z := Complex.conj_eq_iff_im.mpr hz
  have h := ev_conj z p
  rw [this] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem ev_C (z : ℂ) (c : ℝ) : ev z (Polynomial.C c) = (c : ℂ) := by
  simp [ev_apply]

variable {q : ℝ[X]}

/-- The trace form as the real part of the sum over the roots. -/
theorem trF_eq_re_sum (n : ℕ) (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (ψ : ℝ[X]) :
    trF n q ψ = (∑ z ∈ rootSet q, ev z ψ).re := by
  have h := trF_eq_sum n hn hmon hnat hsep ψ
  have := congrArg Complex.re h
  simpa [ev_apply] using this

theorem trF_one (n : ℕ) : trF n q 1 = n := by
  simp [trF]

/-! ### Splitting a conjugation-closed finite set of complex numbers -/

theorem sum_split (Z : Finset ℂ) (hZ : ∀ z ∈ Z, starRingEnd ℂ z ∈ Z) (F : ℂ → ℂ) :
    ∑ z ∈ Z, F z = ∑ z ∈ Z.filter (fun z => z.im = 0), F z +
      ∑ w ∈ Z.filter (fun z => 0 < z.im), (F w + F (starRingEnd ℂ w)) := by
  classical
  have h1 : ∑ z ∈ Z, F z = ∑ z ∈ Z.filter (fun z => z.im = 0), F z +
      ∑ z ∈ Z.filter (fun z => ¬ z.im = 0), F z :=
    (Finset.sum_filter_add_sum_filter_not Z _ F).symm
  have h2 : ∑ z ∈ Z.filter (fun z => ¬ z.im = 0), F z =
      ∑ z ∈ Z.filter (fun z => 0 < z.im), F z + ∑ z ∈ Z.filter (fun z => z.im < 0), F z := by
    have : Z.filter (fun z => ¬ z.im = 0) =
        Z.filter (fun z => 0 < z.im) ∪ Z.filter (fun z => z.im < 0) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hz, h⟩; rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr ⟨hz, h⟩
        · exact Or.inl ⟨hz, h⟩
      · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
        · exact ⟨hz, h.ne'⟩
        · exact ⟨hz, h.ne⟩
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_filter] at h1 h2
    linarith [h1.2, h2.2]
  have h3 : ∑ z ∈ Z.filter (fun z => z.im < 0), F z =
      ∑ w ∈ Z.filter (fun z => 0 < z.im), F (starRingEnd ℂ w) := by
    refine Finset.sum_nbij' (starRingEnd ℂ) (starRingEnd ℂ) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hZ z hz.1, by simpa using hz.2⟩
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hZ z hz.1, by simpa using hz.2⟩
    · intro z _; simp
    · intro z _; simp
    · intro z _; simp
  rw [h1, h2, h3, Finset.sum_add_distrib]

theorem card_split (Z : Finset ℂ) (hZ : ∀ z ∈ Z, starRingEnd ℂ z ∈ Z) :
    Z.card = (Z.filter (fun z => z.im = 0)).card + 2 * (Z.filter (fun z => 0 < z.im)).card := by
  have := sum_split Z hZ (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  have h : (Z.card : ℂ) = ((Z.filter (fun z => z.im = 0)).card +
      2 * (Z.filter (fun z => 0 < z.im)).card : ℕ) := by
    push_cast; rw [this]; ring
  exact_mod_cast h

/-! ### The value pattern -/

/-- The value pattern: `1` on `Ap`, `-1` on `Am`, `i` in the upper half plane, `-i` in the
lower one, `0` elsewhere. -/
def g0 (Ap Am : Finset ℂ) (z : ℂ) : ℂ :=
  if z ∈ Ap then 1 else if z ∈ Am then -1 else if 0 < z.im then Complex.I
  else if z.im < 0 then -Complex.I else 0

theorem g0_conj (Ap Am : Finset ℂ) (hAp : ∀ z ∈ Ap, z.im = 0) (hAm : ∀ z ∈ Am, z.im = 0)
    (z : ℂ) : g0 Ap Am (starRingEnd ℂ z) = starRingEnd ℂ (g0 Ap Am z) := by
  have hc : ∀ A : Finset ℂ, (∀ z ∈ A, z.im = 0) → (starRingEnd ℂ z ∈ A ↔ z ∈ A) := by
    intro A hA
    constructor
    · intro h
      have h0 := hA _ h
      have : z.im = 0 := by simpa using h0
      have hz : starRingEnd ℂ z = z := Complex.conj_eq_iff_im.mpr this
      rwa [hz] at h
    · intro h
      have hz : starRingEnd ℂ z = z := Complex.conj_eq_iff_im.mpr (hA z h)
      rwa [hz]
  unfold g0
  by_cases h1 : z ∈ Ap
  · rw [if_pos ((hc Ap hAp).mpr h1), if_pos h1]; simp
  · have h1' : starRingEnd ℂ z ∉ Ap := fun h => h1 ((hc Ap hAp).mp h)
    rw [if_neg h1', if_neg h1]
    by_cases h2 : z ∈ Am
    · rw [if_pos ((hc Am hAm).mpr h2), if_pos h2]; simp
    · have h2' : starRingEnd ℂ z ∉ Am := fun h => h2 ((hc Am hAm).mp h)
      rw [if_neg h2', if_neg h2]
      simp only [Complex.conj_im]
      by_cases h3 : 0 < z.im
      · rw [if_pos h3, if_neg (by linarith), if_pos (by linarith)]; simp
      · rw [if_neg h3]
        by_cases h4 : z.im < 0
        · rw [if_pos h4, if_pos (by linarith)]; simp
        · rw [if_neg h4, if_neg (by linarith), if_neg (by linarith)]; simp

theorem sum_g0_pow (Z : Finset ℂ) (hZ : ∀ z ∈ Z, starRingEnd ℂ z ∈ Z) (Ap Am : Finset ℂ)
    (hAp : Ap ⊆ Z.filter (fun z => z.im = 0)) (hAm : Am ⊆ Z.filter (fun z => z.im = 0))
    (hdisj : Disjoint Ap Am) (k : ℕ) (hk : 1 ≤ k) :
    ∑ z ∈ Z, (g0 Ap Am z) ^ k = Ap.card + (-1) ^ k * Am.card +
      (Z.filter (fun z => 0 < z.im)).card * (Complex.I ^ k + (-Complex.I) ^ k) := by
  classical
  have hApim : ∀ z ∈ Ap, z.im = 0 := fun z hz => (Finset.mem_filter.mp (hAp hz)).2
  have hAmim : ∀ z ∈ Am, z.im = 0 := fun z hz => (Finset.mem_filter.mp (hAm hz)).2
  rw [sum_split Z hZ]
  have hU : ∑ w ∈ Z.filter (fun z => 0 < z.im),
      ((g0 Ap Am w) ^ k + (g0 Ap Am (starRingEnd ℂ w)) ^ k) =
      (Z.filter (fun z => 0 < z.im)).card * (Complex.I ^ k + (-Complex.I) ^ k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' := (Finset.mem_filter.mp hw).2
    have hnA : w ∉ Ap := fun h => by have := hApim w h; linarith
    have hnAm : w ∉ Am := fun h => by have := hAmim w h; linarith
    have hnA' : starRingEnd ℂ w ∉ Ap := fun h => by
      have := hApim _ h; simp at this; linarith
    have hnAm' : starRingEnd ℂ w ∉ Am := fun h => by
      have := hAmim _ h; simp at this; linarith
    simp only [g0, if_neg hnA, if_neg hnAm, if_neg hnA', if_neg hnAm', if_pos hw',
      Complex.conj_im, not_lt.mpr (neg_nonpos.mpr hw'.le), if_false,
      if_pos (neg_lt_zero.mpr hw')]
  have hR : ∑ z ∈ Z.filter (fun z => z.im = 0), (g0 Ap Am z) ^ k =
      Ap.card + (-1) ^ k * Am.card := by
    have hsub : Ap ∪ Am ⊆ Z.filter (fun z => z.im = 0) := Finset.union_subset hAp hAm
    rw [← Finset.sum_sdiff hsub, Finset.sum_union hdisj]
    have h0 : ∑ z ∈ Z.filter (fun z => z.im = 0) \ (Ap ∪ Am), (g0 Ap Am z) ^ k = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union] at hz
      have him := hz.1.2
      have hn1 : z ∉ Ap := fun h => hz.2 (Or.inl h)
      have hn2 : z ∉ Am := fun h => hz.2 (Or.inr h)
      simp only [g0, if_neg hn1, if_neg hn2, him, lt_irrefl, if_false]
      exact zero_pow (by omega)
    have h1 : ∑ z ∈ Ap, (g0 Ap Am z) ^ k = Ap.card := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
      · simp
      · intro z hz; simp [g0, hz]
    have h2 : ∑ z ∈ Am, (g0 Ap Am z) ^ k = (-1) ^ k * Am.card := by
      rw [Finset.sum_congr rfl (g := fun _ => ((-1 : ℂ)) ^ k)]
      · simp [mul_comm]
      · intro z hz
        have hn : z ∉ Ap := fun h => (Finset.disjoint_left.mp hdisj h) hz
        simp [g0, hz, hn]
    rw [h0, h1, h2]; ring
  rw [hR, hU]

end

end Pconstructible
