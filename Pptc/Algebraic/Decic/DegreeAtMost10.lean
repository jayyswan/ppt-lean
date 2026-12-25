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
import Pptc.Algebraic.Decic.Resolvent
import Pptc.Algebraic.Trinomial.Field

/-! # Pptc.Algebraic.Decic.DegreeAtMost10

Every real root of a nonzero polynomial of degree at most 10 with P-constructible
coefficients is P-constructible, **given the odd Tschirnhaus datum** `OddTschirnhaus`
(Steps 1–4 of `notes/beyond-octics/D9-D10-quintic-graphs.md`).

## The argument

Let `m` be the minimal polynomial of the root `α` over the field `PReal` of P-constructible
reals. It divides the given polynomial, so `deg m ≤ 10`. Degree `≤ 8` is
`root_Pconstructible_deg8_coeffs`. If `deg m ∈ {9, 10}`, the Tschirnhaus datum gives a
nonzero `φ` of degree `< deg m` with `p₁ = p₃ = p₅ = 0`; the resolvent step puts `y = φ(α)` in
`P`; then `φ - y` has degree `< deg m` and vanishes at `α`, so it is zero by minimality,
`φ = y` is constant, and `p₁(φ) = (deg m) · y = 0` forces `φ = 0`: contradiction.
-/

open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-- **The odd Tschirnhaus datum** (Steps 1–4 of the note). For a monic separable `q` of
degree 9 or 10 with P-constructible coefficients and a real root `α`, there is a nonzero
P-constructible polynomial `φ` of degree `< n` with `p₁ = p₃ = p₅ = 0` at `companionN q`. -/
def OddTschirnhaus : Prop :=
  ∀ (n : ℕ), (n = 9 ∨ n = 10) → ∀ (q : ℝ[X]), q.Monic → q.natDegree = n → q.Separable →
    (∀ k, PConstructible (q.coeff k)) → ∀ α : ℝ, q.eval α = 0 →
    ∃ φ : ℝ[X], (∀ k, PConstructible (φ.coeff k)) ∧ φ.natDegree < n ∧ φ ≠ 0 ∧
      Matrix.trace (aeval (companionN (n := n) q) φ) = 0 ∧
      Matrix.trace ((aeval (companionN (n := n) q) φ) ^ 3) = 0 ∧
      Matrix.trace ((aeval (companionN (n := n) q) φ) ^ 5) = 0

/-- A polynomial with P-constructible coefficients, vanishing at `α`, of degree below that of
the minimal polynomial of `α` over `PReal`, is zero. -/
theorem eq_zero_of_natDegree_lt_minpoly {α : ℝ} {ψ : ℝ[X]}
    (hc : ∀ k, PConstructible (ψ.coeff k)) (h0 : ψ.eval α = 0)
    (hdeg : ψ.natDegree < (minpoly PReal α).natDegree) : ψ = 0 := by
  obtain ⟨ψ', hψ'⟩ := Subfield.exists_map_eq_of_forall_coeff_mem PReal (p := ψ) hc
  have hal : aeval α ψ' = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hψ'.symm ▸ h0
  have hdvd := minpoly.dvd PReal α hal
  have hdeg' : ψ'.natDegree < (minpoly PReal α).natDegree := by
    rwa [← hψ', Polynomial.natDegree_map] at hdeg
  have hz : ψ' = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg'
  rw [← hψ', hz, Polynomial.map_zero]

/-- No real number has minimal polynomial of degree 9 or 10 over `PReal`, given the
Tschirnhaus datum. -/
theorem not_minpoly_natDegree_nine_ten (hT : OddTschirnhaus) {α : ℝ}
    (hint : IsIntegral PReal α)
    (hd : (minpoly PReal α).natDegree = 9 ∨ (minpoly PReal α).natDegree = 10) : False := by
  set m : PReal[X] := minpoly PReal α with hm
  set d : ℕ := m.natDegree with hdd
  set q : ℝ[X] := m.map (algebraMap PReal ℝ) with hq
  have hmon : q.Monic := (minpoly.monic hint).map _
  have hnat : q.natDegree = d := Polynomial.natDegree_map _
  have hsepm : m.Separable := (minpoly.irreducible hint).separable
  have hsep : q.Separable := hsepm.map
  have hqc : ∀ k, PConstructible (q.coeff k) := by
    intro k
    rw [hq, Polynomial.coeff_map]
    exact (m.coeff k).2
  have hqα : q.eval α = 0 := by
    have h := minpoly.aeval PReal α
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h
  obtain ⟨φ, hφc, hφdeg, hφne, hp1, hp3, hp5⟩ := hT d hd q hmon hnat hsep hqc α hqα
  have hy : PConstructible (φ.eval α) :=
    resolvent_value_Pconstructible d hd hmon hnat hsep hqc hφc hp1 hp3 hp5 hqα
  set y : ℝ := φ.eval α with hydef
  -- `φ - y` has P-constructible coefficients, vanishes at `α`, and has degree `< d`
  have hψc : ∀ k, PConstructible ((φ - C y).coeff k) := by
    intro k
    rw [Polynomial.coeff_sub, Polynomial.coeff_C]
    split_ifs
    · exact PConstructible.sub (hφc k) hy
    · simpa using hφc k
  have hψ0 : (φ - C y).eval α = 0 := by
    rw [Polynomial.eval_sub, Polynomial.eval_C, hydef, sub_self]
  have hψdeg : (φ - C y).natDegree < (minpoly PReal α).natDegree := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
    rw [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
    exact hφdeg
  have hzero := eq_zero_of_natDegree_lt_minpoly hψc hψ0 hψdeg
  have hφC : φ = C y := sub_eq_zero.mp hzero
  -- the trace of a constant is `d * y`
  have htr : Matrix.trace (aeval (companionN (n := d) q) φ) = (d : ℝ) * y := by
    rw [hφC, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]
    simp [mul_comm]
  have hd0 : (d : ℝ) ≠ 0 := by
    rcases hd with h | h <;> rw [h] <;> norm_num
  have hy0 : y = 0 := by
    rw [htr] at hp1
    exact (mul_eq_zero.mp hp1).resolve_left hd0
  apply hφne
  rw [hφC, hy0, Polynomial.C_0]

/-- **Every real root of a nonzero polynomial of degree at most 10 with P-constructible
coefficients is P-constructible**, given the Tschirnhaus datum. -/
theorem root_Pconstructible_deg10_coeffs_of (hT : OddTschirnhaus) {g : ℝ[X]} (hg : g ≠ 0)
    (h10 : g.natDegree ≤ 10) (hcoef : ∀ k, PConstructible (g.coeff k)) {α : ℝ}
    (hα : g.eval α = 0) : PConstructible α := by
  obtain ⟨g', hg'⟩ := Subfield.exists_map_eq_of_forall_coeff_mem PReal (p := g) hcoef
  have hg'ne : g' ≠ 0 := by
    rintro rfl
    exact hg (by rw [← hg', Polynomial.map_zero])
  have hal : aeval α g' = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg']
    exact hα
  have hint : IsIntegral PReal α :=
    (isAlgebraic_iff_isIntegral).mp ⟨g', hg'ne, hal⟩
  have hdvd := minpoly.dvd PReal α hal
  have hdle : (minpoly PReal α).natDegree ≤ 10 := by
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hg'ne
    have h2 : g'.natDegree = g.natDegree := by rw [← hg', Polynomial.natDegree_map]
    omega
  by_cases h8 : (minpoly PReal α).natDegree ≤ 8
  · set q : ℝ[X] := (minpoly PReal α).map (algebraMap PReal ℝ) with hq
    have hqne : q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
    have hqdeg : q.natDegree ≤ 8 := by rw [hq, Polynomial.natDegree_map]; exact h8
    have hqc : ∀ k, PConstructible (q.coeff k) := by
      intro k
      rw [hq, Polynomial.coeff_map]
      exact ((minpoly PReal α).coeff k).2
    have hqα : q.eval α = 0 := by
      have h := minpoly.aeval PReal α
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h
    exact root_Pconstructible_deg8_coeffs hqne hqdeg hqc hqα
  · exact (not_minpoly_natDegree_nine_ten hT hint (by omega)).elim

end

end Pconstructible
