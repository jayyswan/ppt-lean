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
import Mathlib.LinearAlgebra.Lagrange

/-! # Pptc.Algebraic.Decic.RootValues

The trace of `aeval (companionN q) ψ` as a sum over the complex roots of `q`, and real
polynomials with prescribed conjugation-compatible values at those roots, for a monic
separable real `q` of any degree `n ≥ 1`. The general-`n` form of `Algebraic/Octic/Roots`.
-/

open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-- The set of complex roots of a real polynomial. -/
def rootSet (q : ℝ[X]) : Finset ℂ := (q.map (algebraMap ℝ ℂ)).roots.toFinset

/-- The trace form `T(ψ) = tr ψ(C_q)` on real polynomials. -/
def trF (n : ℕ) (q ψ : ℝ[X]) : ℝ := Matrix.trace (aeval (companionN (n := n) q) ψ)

variable {q : ℝ[X]}

theorem mem_rootSet (hq : q ≠ 0) {z : ℂ} :
    z ∈ rootSet q ↔ (q.map (algebraMap ℝ ℂ)).eval z = 0 := by
  unfold rootSet
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hq)]
  rfl

theorem conj_mem_rootSet (hq : q ≠ 0) {z : ℂ} (hz : z ∈ rootSet q) :
    starRingEnd ℂ z ∈ rootSet q := by
  rw [mem_rootSet hq] at hz ⊢
  have h := congrArg (starRingEnd ℂ) hz
  rw [map_zero] at h
  rw [← h]
  simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.conj_ofReal]

theorem card_rootSet (n : ℕ) (hmon : q.Monic) (hnat : q.natDegree = n) (hsep : q.Separable) :
    (rootSet q).card = n := by
  have hmon' : (q.map (algebraMap ℝ ℂ)).Monic := hmon.map _
  have hsep' : (q.map (algebraMap ℝ ℂ)).Separable := hsep.map
  have hnat' : (q.map (algebraMap ℝ ℂ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact hnat
  unfold rootSet
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep'),
    ← (IsAlgClosed.splits (q.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots, hnat']

/-- The trace form is the sum over the roots. -/
theorem trF_eq_sum (n : ℕ) (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (ψ : ℝ[X]) :
    algebraMap ℝ ℂ (trF n q ψ) = ∑ z ∈ rootSet q, (ψ.map (algebraMap ℝ ℂ)).eval z := by
  have h := companionN_trace_pow_aeval n hn q ψ hmon hnat hsep 1
  simp only [pow_one] at h
  have hsep' : (q.map (algebraMap ℝ ℂ)).Separable := hsep.map
  unfold trF
  rw [h]
  unfold rootSet
  rw [Finset.sum, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep')]

theorem trF_add (n : ℕ) (a b : ℝ[X]) : trF n q (a + b) = trF n q a + trF n q b := by
  simp [trF, map_add, Matrix.trace_add]

theorem trF_smul (n : ℕ) (c : ℝ) (a : ℝ[X]) : trF n q (C c * a) = c * trF n q a := by
  simp [trF, map_mul, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul]

/-- Real polynomials of degree `< n` with prescribed, conjugation-compatible values at the
roots. -/
theorem exists_real_poly_values (n : ℕ) (hn : 0 < n) (hmon : q.Monic) (hnat : q.natDegree = n)
    (hsep : q.Separable) (g : ℂ → ℂ)
    (hg : ∀ z ∈ rootSet q, g (starRingEnd ℂ z) = starRingEnd ℂ (g z)) :
    ∃ p : ℝ[X], p.natDegree < n ∧ ∀ z ∈ rootSet q, (p.map (algebraMap ℝ ℂ)).eval z = g z := by
  classical
  have hq : q ≠ 0 := hmon.ne_zero
  set s := rootSet q with hs
  have hcard : s.card = n := card_rootSet n hmon hnat hsep
  have hinj : Set.InjOn (id : ℂ → ℂ) (s : Set ℂ) := Set.injOn_id _
  set P : ℂ[X] := Lagrange.interpolate s id g with hP
  have hPeval : ∀ z ∈ s, P.eval z = g z := fun z hz => by
    exact Lagrange.eval_interpolate_at_node g hinj hz
  have hPdeg : P.degree < s.card := Lagrange.degree_interpolate_lt g hinj
  -- the conjugate polynomial agrees with `P` on `s`, hence equals it
  set P' : ℂ[X] := P.map (starRingEnd ℂ) with hP'
  have hconjeval : ∀ z : ℂ, P'.eval z = starRingEnd ℂ (P.eval (starRingEnd ℂ z)) := by
    intro z
    rw [hP', Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval_eq_sum_range (p := P), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Complex.conj_conj]
  have hP'deg : P'.degree < s.card := by
    rw [hP', Polynomial.degree_map]; exact hPdeg
  have hPP' : P' = P := by
    refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq (s := s) hP'deg hPdeg ?_
    intro z hz
    rw [hconjeval, hPeval _ (conj_mem_rootSet hq hz), hg z hz, Complex.conj_conj]
    exact (hPeval z hz).symm
  have hreal : ∀ k, starRingEnd ℂ (P.coeff k) = P.coeff k := by
    intro k
    have := congrArg (fun p : ℂ[X] => p.coeff k) hPP'
    simpa [hP', Polynomial.coeff_map] using this
  set p : ℝ[X] := ∑ k ∈ Finset.range n, C (P.coeff k).re * X ^ k with hp
  have hcoeffP : ∀ k, n ≤ k → P.coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le (by rwa [hcard] at hPdeg) (by exact_mod_cast hk)
  have hmap : p.map (algebraMap ℝ ℂ) = P := by
    ext k
    simp only [hp, Polynomial.coeff_map, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hk : k < n
    · rw [if_pos hk]
      simpa using (Complex.conj_eq_iff_re.mp (hreal k))
    · rw [if_neg hk, hcoeffP k (not_lt.mp hk)]
      simp
  refine ⟨p, ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n - 1) ?_) ?_
    · intro k hk
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
        have := Finset.mem_range.mp hk; omega)
    · omega
  · intro z hz
    rw [hmap]
    exact hPeval z hz

end

end Pconstructible
