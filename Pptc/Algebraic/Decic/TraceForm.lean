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
import Pptc.Algebraic.Decic.RootValues
import Pptc.Algebraic.Trinomial.Field

/-! # Pptc.Algebraic.Decic.TraceForm

Coefficient vectors, the polynomial `pol b = Σ bᵢ Xⁱ`, P-constructible coefficients, and the
trace form `T(ψ) = tr ψ(C_q)` as a linear map and as a Gram matrix over `PReal`.
-/

open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-- A real polynomial all of whose coefficients are P-constructible. -/
def PCoef (p : ℝ[X]) : Prop := ∀ k, PConstructible (p.coeff k)

theorem PCoef.zero : PCoef (0 : ℝ[X]) := fun k => by
  simpa using zero_Pconstructible

theorem PCoef.add {p r : ℝ[X]} (hp : PCoef p) (hr : PCoef r) : PCoef (p + r) := fun k => by
  rw [Polynomial.coeff_add]; exact PConstructible.add (hp k) (hr k)

theorem PCoef.sum {ι : Type*} (s : Finset ι) {p : ι → ℝ[X]} (h : ∀ i ∈ s, PCoef (p i)) :
    PCoef (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PCoef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PCoef.C_mul {c : ℝ} {p : ℝ[X]} (hc : PConstructible c) (hp : PCoef p) :
    PCoef (C c * p) := fun k => by
  rw [Polynomial.coeff_C_mul]; exact PConstructible.mul hc (hp k)

theorem PCoef.C {c : ℝ} (hc : PConstructible c) : PCoef (Polynomial.C c) := fun k => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · exact zero_Pconstructible

theorem PCoef.X_pow (k : ℕ) : PCoef ((X : ℝ[X]) ^ k) := fun j => by
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact PConstructible.base_one
  · exact zero_Pconstructible

theorem PCoef.mul {p r : ℝ[X]} (hp : PCoef p) (hr : PCoef r) : PCoef (p * r) := fun k => by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_induction _ PConstructible (fun _ _ ha hb => PConstructible.add ha hb)
    zero_Pconstructible fun x _ => PConstructible.mul (hp _) (hr _)

theorem PCoef.pow {p : ℝ[X]} (hp : PCoef p) (k : ℕ) : PCoef (p ^ k) := by
  induction k with
  | zero => simpa using PCoef.X_pow 0
  | succ k ih => rw [pow_succ]; exact ih.mul hp

/-- The polynomial with coefficient vector `b`. -/
def pol {n : ℕ} (b : Fin n → ℝ) : ℝ[X] := ∑ i : Fin n, Polynomial.C (b i) * X ^ (i : ℕ)

theorem pol_add {n : ℕ} (b c : Fin n → ℝ) : pol (b + c) = pol b + pol c := by
  simp [pol, Polynomial.C_add, add_mul, Finset.sum_add_distrib]

theorem pol_smul {n : ℕ} (a : ℝ) (b : Fin n → ℝ) : pol (a • b) = Polynomial.C a * pol b := by
  simp [pol, Finset.mul_sum, mul_assoc]

theorem pol_sum {n : ℕ} {ι : Type*} (s : Finset ι) (b : ι → Fin n → ℝ) :
    pol (∑ j ∈ s, b j) = ∑ j ∈ s, pol (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pol]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pol_add, ih]

theorem coeff_pol {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : (pol b).coeff i = b i := by
  simp only [pol, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [this]
  · simp

theorem pol_natDegree_lt {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) : (pol b).natDegree < n := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n - 1) ?_) (by omega)
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)

theorem pol_coeff {n : ℕ} (p : ℝ[X]) (hp : p.natDegree < n) :
    pol (fun i : Fin n => p.coeff i) = p := by
  ext k
  by_cases hk : k < n
  · have := coeff_pol (fun i : Fin n => p.coeff i) ⟨k, hk⟩
    simpa using this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (not_lt.mp hk))]
    have : (pol fun i : Fin n => p.coeff i).natDegree < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; exact absurd hp (Nat.not_lt_zero _)
      · exact pol_natDegree_lt h0 _
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le this (not_lt.mp hk))

theorem PCoef_pol {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, PConstructible (b i)) : PCoef (pol b) :=
  PCoef.sum _ fun i _ => (PCoef.C (hb i)).mul (PCoef.X_pow _)

variable {q : ℝ[X]}

/-- The trace form as a linear map. -/
def trL (n : ℕ) (q : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).comp (aeval (companionN (n := n) q)).toLinearMap

theorem trL_apply (n : ℕ) (q ψ : ℝ[X]) : trL n q ψ = trF n q ψ := rfl

theorem trF_Pconstructible (n : ℕ) (hq : ∀ k, PConstructible (q.coeff k)) {ψ : ℝ[X]}
    (hψ : PCoef ψ) : PConstructible (trF n q ψ) := by
  have := trace_pow_companionN_Pconstructible n q ψ hq hψ 1
  simpa [trF] using this

/-- The Gram matrix over `PReal` of `(v, w) ↦ T(u v w)`, in the monomial basis. -/
def gramF (n : ℕ) (q u : ℝ[X]) (hq : ∀ k, PConstructible (q.coeff k)) (hu : PCoef u) :
    Matrix (Fin n) (Fin n) PReal := fun i j =>
  ⟨trF n q (u * X ^ (i : ℕ) * X ^ (j : ℕ)),
    trF_Pconstructible n hq ((hu.mul (PCoef.X_pow _)).mul (PCoef.X_pow _))⟩

theorem gramF_symm (n : ℕ) (hq : ∀ k, PConstructible (q.coeff k)) (u : ℝ[X]) (hu : PCoef u) :
    (gramF n q u hq hu).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gramF]
  congr 1
  ring

/-- The bilinear form on real coefficient vectors. -/
theorem gramF_real_form (n : ℕ) (hq : ∀ k, PConstructible (q.coeff k)) (u : ℝ[X]) (hu : PCoef u)
    (b c : Fin n → ℝ) :
    b ⬝ᵥ ((gramF n q u hq hu).map (algebraMap PReal ℝ) *ᵥ c) = trF n q (u * pol b * pol c) := by
  have hexp : u * pol b * pol c =
      ∑ i : Fin n, ∑ j : Fin n, (b i * c j) • (u * X ^ (i : ℕ) * X ^ (j : ℕ)) := by
    simp only [pol]
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul]
    ring
  rw [hexp, ← trL_apply]
  simp only [map_sum, map_smul, trL_apply, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, gramF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

/-- Linear functional on coefficient vectors: `v ↦ T(w · pol v)`. -/
theorem trF_pol_real (n : ℕ) (w : ℝ[X]) (b : Fin n → ℝ) :
    trF n q (w * pol b) = ∑ i : Fin n, b i * trF n q (w * X ^ (i : ℕ)) := by
  have hexp : w * pol b = ∑ i : Fin n, b i • (w * X ^ (i : ℕ)) := by
    simp only [pol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [hexp, ← trL_apply]
  simp only [map_sum, map_smul, trL_apply, smul_eq_mul]

end

end Pconstructible
