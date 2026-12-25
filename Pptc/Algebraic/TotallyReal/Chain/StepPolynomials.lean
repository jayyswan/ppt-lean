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

import Pptc.Algebraic.TotallyReal.Chain.Inputs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue

/-! # Pptc.Algebraic.TotallyReal.Chain.StepPolynomials

Each step root solves a polynomial of degree at most 6, so it is P-constructible.
-/

namespace Pconstructible

open Polynomial

noncomputable section

variable {n : ℕ}

/-! ### The step polynomials, and P-constructibility of the step roots



Each of the four steps is a polynomial in its own variable whose coefficients are

*symmetric* functionals of the y-vectors of the inputs, and therefore P-constructible.

That is the whole content of PLAN §2.6. The degrees are `3, 2, 6, 5`;

`root_Pconstructible_le_six_coeffs` then makes every step root P-constructible. -/



/-! #### The four step polynomials

Each step polynomial's coefficients are *symmetric* functionals of the y-vectors of the
inputs, hence weighted power sums `∑ᵢ αs i ^ m` of the roots, and
`psumRoots_Pconstructible_of_roots` makes them P-constructible once the root hypotheses
`(hmon) (hn) (hnat) (hsep) (hcoef) (hαs) (hnd)` are available. Everything downstream
(`exists_step3_poly`, `stepRoots_Pconstructible`, `chainBLift_Pconstructible`,
`exists_oddTschirnhaus`) is proved in terms of these four. -/



/-- **Step 1** as a degree-`≤ 3` polynomial with P-constructible coefficients. -/
theorem exists_step1_poly_of_roots {q : ℝ[X]} {αs : Fin n → ℝ} (a b : Fin n → ℝ)
    (hmon : q.Monic) (hn : 0 < n) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoef : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin n, q.eval (αs i) = 0)
    (hnd : Function.Injective αs)
    (ha : ∀ k, PConstructible (a k)) (hb : ∀ k, PConstructible (b k)) :
    ∃ g : ℝ[X], g.natDegree ≤ 3 ∧ (∀ k, PConstructible (g.coeff k)) ∧
      ∀ lam : ℝ, g.eval lam = chainStep1 (yvec αs a) (yvec αs b) lam := by
  obtain ⟨g, hdeg, hcoeff, heval⟩ :=
    psumY_line_poly (αs := αs) (u := a) (v := b) hmon hn hnat hsep hcoef hαs hnd ha hb 3
  refine ⟨g, hdeg, hcoeff, fun lam => ?_⟩
  rw [heval, chainStep1, yvec_add, yvec_smul]



/-- **Step 4** as a degree-`≤ 5` polynomial with P-constructible coefficients. -/
theorem exists_step4_poly_of_roots {q : ℝ[X]} {αs : Fin n → ℝ} (P v : Fin n → ℝ)
    (hmon : q.Monic) (hn : 0 < n) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoef : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin n, q.eval (αs i) = 0)
    (hnd : Function.Injective αs)
    (hP : ∀ k, PConstructible (P k)) (hv : ∀ k, PConstructible (v k)) :
    ∃ f : ℝ[X], f.natDegree ≤ 5 ∧ (∀ k, PConstructible (f.coeff k)) ∧
      ∀ kappa : ℝ, f.eval kappa = chainStep4 (yvec αs P) (yvec αs v) kappa := by
  obtain ⟨f, hdeg, hcoeff, heval⟩ :=
    psumY_line_poly (αs := αs) (u := P) (v := v) hmon hn hnat hsep hcoef hαs hnd hP hv 5
  refine ⟨f, hdeg, hcoeff, fun kappa => ?_⟩
  rw [heval, chainStep4, yvec_add, yvec_smul]



/-- The same, in `b`-coordinates. -/
theorem yConicB_add_smul_right {n : ℕ} (αs : Fin n → ℝ) (P u w : Fin n → ℝ) (s : ℝ) :
    yConicB αs P (u + s • w)
      = yConicB αs P u + 2 * s * yBdot αs P u w + s ^ 2 * yConicB αs P w := by
  rw [yConicB_eq_yConicY, yvec_add, yvec_smul, yConicY_add_smul_right, ← yBdot_eq_yBdotY,
    ← yConicB_eq_yConicY, ← yConicB_eq_yConicY]

/-- **Step 2** as a degree-`≤ 2` polynomial with P-constructible coefficients. The two

coefficients are `yConicB αs P w̃₁` and `yConicB αs P w̃₂`, the second pairing of the
`N_P`-projections; those are P-constructible because the projections are
`w - (⟨P,w⟩/⟨P,g⟩)·g` and both pairings are. -/
theorem exists_step2_poly_of_roots {q : ℝ[X]} {αs : Fin n → ℝ} (P g w₁ w₂ : Fin n → ℝ)
    (hmon : q.Monic) (hn : 0 < n) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoef : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin n, q.eval (αs i) = 0)
    (hnd : Function.Injective αs)
    (hP : ∀ k, PConstructible (P k)) (hg : ∀ k, PConstructible (g k))
    (hw1 : ∀ k, PConstructible (w₁ k)) (hw2 : ∀ k, PConstructible (w₂ k)) :
    ∃ f : ℝ[X], f.natDegree ≤ 2 ∧ (∀ k, PConstructible (f.coeff k)) ∧
      ∀ x : ℝ, f.eval x
        = chainStep2 (yvec αs P) (yvec αs g) (yvec αs w₁) (yvec αs w₂) x := by
  have hprojPC (w : Fin n → ℝ) (hw : ∀ k, PConstructible (w k)) :
      ∀ k, PConstructible (ChainB.projN αs P g w k) := by
    intro k
    rw [ChainB.projN, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.sub (hw k)
      (PConstructible.mul
        (PConstructible.div
          (yNB_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hw)
          (yNB_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hg))
        (hg k))
  have hproj (w : Fin n → ℝ) :
      chainProjN (yvec αs P) (yvec αs g) (yvec αs w)
        = yvec αs (ChainB.projN αs P g w) := by
    unfold chainProjN ChainB.projN
    rw [← yvec_smul, ← ChainB.yvec_sub]
    simp only [← yNB_eq_yNBY]
  set a : ℝ := yConicB αs P (ChainB.projN αs P g w₁) with ha_def
  set b : ℝ := 2 * yBdot αs P (ChainB.projN αs P g w₁) (ChainB.projN αs P g w₂) with hb_def
  set c : ℝ := yConicB αs P (ChainB.projN αs P g w₂) with hc_def
  have haPC : PConstructible a := by
    rw [ha_def]
    exact yConicB_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP (hprojPC w₁ hw1)
  have hbPC : PConstructible b := by
    rw [hb_def]
    exact PConstructible.mul (nat_Pconstructible 2)
      (yBdot_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP (hprojPC w₁ hw1)
        (hprojPC w₂ hw2))
  have hcPC : PConstructible c := by
    rw [hc_def]
    exact yConicB_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP (hprojPC w₂ hw2)
  have hXcoeff : ∀ k : ℕ, PConstructible (Polynomial.X.coeff k) := by
    intro k
    rw [Polynomial.coeff_X]
    split_ifs
    · exact PConstructible.base_one
    · exact zero_Pconstructible
  have hlincoeff : ∀ k : ℕ,
      PConstructible ((Polynomial.C b + Polynomial.C c * Polynomial.X).coeff k) := by
    intro k
    rw [Polynomial.coeff_add]
    exact PConstructible.add (coeff_C_Pconstructible hbPC k)
      (coeff_mul_Pconstructible (fun i => coeff_C_Pconstructible hcPC i) hXcoeff k)
  have hXsqcoeff : ∀ k : ℕ, PConstructible ((Polynomial.X ^ 2).coeff k) := by
    intro k
    simpa [pow_two] using (coeff_mul_Pconstructible hXcoeff hXcoeff k)
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X
    + Polynomial.C c * Polynomial.X ^ 2, ?_, ?_, ?_⟩
  · have h1 : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_add_le_of_degree_le (by simp)
        (by simpa using Polynomial.natDegree_C_mul_X_pow_le b 1)
    refine le_trans
      (Polynomial.natDegree_add_le_of_degree_le (by omega)
        (Polynomial.natDegree_C_mul_X_pow_le c 2)) (by omega)
  · intro k
    rw [Polynomial.coeff_add, Polynomial.coeff_add]
    exact PConstructible.add
      (PConstructible.add (coeff_C_Pconstructible haPC k)
        (C_mul_coeff_Pconstructible hbPC hXcoeff k))
      (C_mul_coeff_Pconstructible hcPC hXsqcoeff k)
  · intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [chainStep2, hproj w₁, hproj w₂, yConicY_add_smul_right, ← yConicB_eq_yConicY,
      ← yBdot_eq_yBdotY, ← yConicB_eq_yConicY, ← ha_def, ← hc_def, hb_def]
    ring

/-! ### Step 3: the cleared cubic is a polynomial of degree `≤ 6`

**Why the cleared step-3 equation is a polynomial at all.** Along the affine line
`d = w₃ + mu • w₁` the cleared form is `Σᵢ (Yq₀ᵢ·B − 2·C·dᵢ)³` with `B = ⟨P,d,d⟩` and
`C = ⟨P,q₀,d⟩`. The pairing `⟨P,·,·⟩ = Σᵢ YPᵢ·YUᵢ·YVᵢ` is *trilinear* in its three
y-vectors, so `B` is a **quadratic** in `mu` and `C` is
**linear**: the whole thing is a polynomial of degree `2·3 = 6`
in `mu` — the largest degree the chain ever reaches, and the reason
`root_Pconstructible_le_six_coeffs` is the engine. The witness is

```
p    = Σᵢ (C (Yq₀ᵢ) • Bp − C 2 • (Cp • affᵢ)) ^ 3
affᵢ = C (Yw₃ᵢ) + C (Yw₁ᵢ) • X        (degree ≤ 1)
Bp   = Σᵢ C (YPᵢ) • affᵢ ^ 2           (degree ≤ 2)
Cp   = Σᵢ C (YPᵢ • Yq₀ᵢ) • affᵢ        (degree ≤ 1)
```

**Why the coefficients are P-constructible.** `psumY_line_poly` does *not* apply — the
cleared form is a cubic of a quadratic, not a power sum of an affine line — but the
*engine* behind it does. A polynomial of degree `≤ 6` is determined by its values at the
seven rational nodes `0,…,6`, and the `Lagrange` basis at those nodes has P-constructible
coefficients, so the four helpers `prod_coeff_Pconstructible`,
`X_sub_C_coeff_Pconstructible`, `basisDivisor_coeff_Pconstructible` and
`basis_coeff_Pconstructible` from `YSpace` are used directly. The *node values* are
P-constructible because the cleared form is itself a power sum: by
`chainStep3Cleared_eq_psumY` below it is `psumY (yvec αs (B • q₀ − (2 • C) • b)) 3` with
`B = yBdot αs P b b` and `C = yBdot αs P q₀ b`, both P-constructible by
`yBdot_Pconstructible`, so `psum_yvec_Pconstructible` applies to the P-constructible
`b`-vector `B • q₀ − (2 • C) • b` at every rational `b`. -/

/-- **The cleared form is itself a power sum.** `chainStep3Cleared P q₀ b` is the cubic
power sum of the y-vector of the denominator-cleared conic point
`⟨P,b,b⟩ • q₀ − 2·⟨P,q₀,b⟩ • b`, i.e. of `yvec αs (B • q₀ − (2 • C) • b)` — which is what
lets `psum_yvec_Pconstructible` be applied to it. -/
private theorem chainStep3Cleared_eq_psumY (αs : Fin n → ℝ) (P q₀ b : Fin n → ℝ) (B C : ℝ)
    (hB : B = yBdotY (yvec αs P) (yvec αs b) (yvec αs b))
    (hC : C = yBdotY (yvec αs P) (yvec αs q₀) (yvec αs b)) :
    chainStep3Cleared (yvec αs P) (yvec αs q₀) (yvec αs b)
      = psumY (yvec αs (B • q₀ - (2 • C) • b)) 3 := by
  simp only [chainStep3Cleared, psumY, psumFinY, ChainB.yvec_sub, yvec_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hB, hC]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The affine polynomial of the step-3 direction: the `i`-th coordinate of
`d = w₃ + mu • w₁`, as a polynomial in `mu`. -/
private def step3Aff (αs : Fin n → ℝ) (w₁ w₃ : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  Polynomial.C (yvec αs w₃ i) + Polynomial.C (yvec αs w₁ i) * Polynomial.X

/-- `step3Aff` has degree `≤ 1`, so its second power has degree `≤ 2`. -/
private theorem step3Aff_natDegree (αs : Fin n → ℝ) (w₁ w₃ : Fin n → ℝ) (i : Fin n) :
    (step3Aff αs w₁ w₃ i).natDegree ≤ 1 := by
  unfold step3Aff
  exact Polynomial.natDegree_add_le_of_degree_le (by simp)
    (by simpa using Polynomial.natDegree_C_mul_X_pow_le (yvec αs w₁ i) 1)

/-- `step3Aff αs w₁ w₃ i` evaluated at `s` is the `i`-th entry of `w₃ + s • w₁` in
y-coordinates. -/
private theorem step3Aff_eval (αs : Fin n → ℝ) (w₁ w₃ : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    (step3Aff αs w₁ w₃ i).eval s = yvec αs w₃ i + s * yvec αs w₁ i := by
  unfold step3Aff
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Step 3, denominator cleared, as a degree-`≤ 6` polynomial with P-constructible
coefficients.

The witness is `p = Σᵢ (C (Yq₀ᵢ) • Bp − C 2 • (Cp • affᵢ))³` with `Bp`, `Cp` the two
denominator pairings written as polynomials in `mu`; the section note above gives the
degree count and explains why the coefficients come from the `Lagrange` engine copied in
above. -/
theorem exists_step3_poly {q : ℝ[X]} {αs : Fin n → ℝ} (P q₀ w₁ w₃ : Fin n → ℝ)
    (hmon : q.Monic) (hn : 0 < n) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoef : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin n, q.eval (αs i) = 0)
    (hnd : Function.Injective αs)
    (hP : ∀ k, PConstructible (P k)) (hq₀ : ∀ k, PConstructible (q₀ k))
    (hw₁ : ∀ k, PConstructible (w₁ k)) (hw₃ : ∀ k, PConstructible (w₃ k)) :
    ∃ f : ℝ[X], f.natDegree ≤ 6 ∧ (∀ k, PConstructible (f.coeff k)) ∧
      ∀ mu : ℝ, f.eval mu
        = chainStep3Cleared (yvec αs P) (yvec αs q₀) (mu • yvec αs w₁ + yvec αs w₃) := by
  classical
  -- HALF (a). The two pairings `B = ⟨P,d,d⟩` and `C = ⟨P,q₀,d⟩`, as polynomials in `mu`.
  set Bp : ℝ[X] := ∑ i : Fin n, Polynomial.C (yvec αs P i) * (step3Aff αs w₁ w₃ i) ^ 2
    with hBp
  set Cp : ℝ[X] :=
    ∑ i : Fin n, Polynomial.C (yvec αs P i * yvec αs q₀ i) * step3Aff αs w₁ w₃ i
    with hCp
  have hBpdeg : Bp.natDegree ≤ 2 := by
    rw [hBp]
    refine
      Polynomial.natDegree_sum_le_of_forall_le (Finset.univ : Finset (Fin n)) _ fun i _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simpa using Polynomial.natDegree_pow_le_of_le 2 (step3Aff_natDegree αs w₁ w₃ i)
  have hCpdeg : Cp.natDegree ≤ 1 := by
    rw [hCp]
    refine Polynomial.natDegree_sum_le_of_forall_le (Finset.univ : Finset (Fin n)) _
      fun i _ => ?_
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (step3Aff_natDegree αs w₁ w₃ i)
  have hBpval (s : ℝ) : Bp.eval s
      = yBdotY (yvec αs P) (yvec αs w₃ + s • yvec αs w₁)
          (yvec αs w₃ + s • yvec αs w₁) := by
    rw [hBp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, yBdotY, ymoment3Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step3Aff_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hCpval (s : ℝ) : Cp.eval s
      = yBdotY (yvec αs P) (yvec αs q₀) (yvec αs w₃ + s • yvec αs w₁) := by
    rw [hCp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, yBdotY, ymoment3Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step3Aff_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- HALF (b). The cleared form itself: a cubic of a quadratic, hence degree `≤ 6`.
  set p : ℝ[X] := ∑ i : Fin n,
      (Polynomial.C (yvec αs q₀ i) * Bp
        - Polynomial.C 2 * (Cp * step3Aff αs w₁ w₃ i)) ^ 3 with hp
  have htdeg (i : Fin n) :
      (Polynomial.C (yvec αs q₀ i) * Bp
        - Polynomial.C 2 * (Cp * step3Aff αs w₁ w₃ i)).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_sub_le_of_le
      (Polynomial.natDegree_C_mul_le _ _)
      (Polynomial.natDegree_C_mul_le _ _)) ?_
    exact max_le hBpdeg
      (le_trans (Polynomial.natDegree_mul_le_of_le hCpdeg (step3Aff_natDegree αs w₁ w₃ i))
        (by omega))
  have hpdeg : p.natDegree ≤ 6 := by
    rw [hp]
    refine le_trans (Polynomial.natDegree_sum_le_of_forall_le
      (Finset.univ : Finset (Fin n)) (n := 6) _ fun i _ => ?_) (by omega)
    exact le_trans (Polynomial.natDegree_pow_le_of_le 3 (htdeg i)) (by omega)
  have hval (s : ℝ) : p.eval s
      = chainStep3Cleared (yvec αs P) (yvec αs q₀) (yvec αs w₃ + s • yvec αs w₁) := by
    rw [hp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, chainStep3Cleared, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hBpval, hCpval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step3Aff_eval]
    ring
  -- HALF (c). Interpolation at the seven rational nodes `0, …, 6`, exactly as in
  -- `YSpace.psumY_line_poly`: a degree-`≤ 6` polynomial is a rational linear combination
  -- of the `Lagrange` basis polynomials at those nodes.
  set vv : Fin (6 + 1) → ℝ := fun r => (r : ℕ)
  have hinj : Set.InjOn vv ((Finset.univ : Finset (Fin (6 + 1))) : Set (Fin (6 + 1))) := by
    rintro i _ j _ hij
    apply Fin.ext
    exact Nat.cast_injective hij
  have hcard : 6 < (Finset.univ : Finset (Fin (6 + 1))).card := by simp
  have hpdeg' : p.degree ≤ 6 :=
    (Polynomial.natDegree_le_iff_degree_le (p := p) (n := 6)).mp hpdeg
  have hdeglt : p.degree < (Finset.univ : Finset (Fin (6 + 1))).card :=
    lt_of_le_of_lt hpdeg' (Nat.cast_lt.mpr hcard)
  have hgp : p = Lagrange.interpolate (Finset.univ : Finset (Fin (6 + 1))) vv
      fun r => p.eval (vv r) :=
    Lagrange.eq_interpolate_of_eval_eq (fun r => p.eval (vv r)) hinj hdeglt fun _ _ => rfl
  set g : ℝ[X] := Lagrange.interpolate (Finset.univ : Finset (Fin (6 + 1))) vv
    fun r => p.eval (vv r) with hg
  have hg' : g = p := hg.trans hgp.symm
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [hg']
    exact hpdeg
  · intro j
    have hvi : ∀ i : Fin (6 + 1), PConstructible (vv i) := fun i => nat_Pconstructible i
    have hw : ∀ i : Fin (6 + 1), PConstructible (p.eval (vv i)) := by
      intro i
      rw [hval, ← yvec_smul, ← yvec_add]
      have hbrPC : ∀ k, PConstructible ((w₃ + vv i • w₁) k) := by
        intro k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact PConstructible.add (hw₃ k) (PConstructible.mul (hvi i) (hw₁ k))
      have hBPC : PConstructible (yBdotY (yvec αs P) (yvec αs (w₃ + vv i • w₁))
          (yvec αs (w₃ + vv i • w₁))) :=
        yBdot_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hbrPC hbrPC
      have hCPC : PConstructible (yBdotY (yvec αs P) (yvec αs q₀)
          (yvec αs (w₃ + vv i • w₁))) :=
        yBdot_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hq₀ hbrPC
      rw [chainStep3Cleared_eq_psumY αs P q₀ (w₃ + vv i • w₁) _ _ rfl rfl]
      refine psum_yvec_Pconstructible (αs := αs)
        (b := (yBdotY (yvec αs P) (yvec αs (w₃ + vv i • w₁))
            (yvec αs (w₃ + vv i • w₁))) • q₀
          - (2 • yBdotY (yvec αs P) (yvec αs q₀) (yvec αs (w₃ + vv i • w₁)))
            • (w₃ + vv i • w₁))
        hmon hn hnat hsep hcoef hαs hnd ?_ 3
      intro k
      convert PConstructible.sub (PConstructible.mul hBPC (hq₀ k))
        (PConstructible.mul (PConstructible.mul (nat_Pconstructible 2) hCPC) (hbrPC k)) using 1;
        simp; ring
    rw [hg, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_induction _ PConstructible (fun _ _ ha hb => PConstructible.add ha hb)
      zero_Pconstructible fun i _ => ?_
    exact C_mul_coeff_Pconstructible (hw i) (basis_coeff_Pconstructible hvi i) j
  · intro s
    rw [hg', hval]
    exact congrArg (fun d => chainStep3Cleared (yvec αs P) (yvec αs q₀) d) (add_comm _ _)



/-- Step 4 as a degree-`≤ 5` polynomial with P-constructible coefficients. -/
theorem exists_step4_poly {q : ℝ[X]} {αs : Fin n → ℝ} (P v : Fin n → ℝ)
    (hmon : q.Monic) (hn : 0 < n) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoef : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin n, q.eval (αs i) = 0)
    (hnd : Function.Injective αs)
    (hP : ∀ k, PConstructible (P k)) (hv : ∀ k, PConstructible (v k)) :
    ∃ f : ℝ[X], f.natDegree ≤ 5 ∧ (∀ k, PConstructible (f.coeff k)) ∧
      ∀ kappa : ℝ, f.eval kappa = chainStep4 (yvec αs P) (yvec αs v) kappa := by
  exact exists_step4_poly_of_roots P v hmon hn hnat hsep hcoef hαs hnd hP hv



/-- Every step root of a good chain is P-constructible.

**RESTATEMENT — the two defects listed in the previous WARNING on this `sorry` are
fixed here, and the proof is real.**

1. *Missing root hypotheses.*  The seven `(hmon) (hn) (hnat) (hsep) (hcoef) (hαs) (hnd)`
   are now hypotheses.  They are needed because the coefficients of a step polynomial are
   symmetric functionals of the `b`-vectors of the inputs, and `yNB_Pconstructible`,
   `yBdot_Pconstructible`, `yConicB_Pconstructible` — which build every coefficient of
   step 2, through `ChainB.projN` — return a P-constructible number only for a `b`-vector
   whose entries are powers of a polynomial `q` with separable roots and P-constructible
   coefficients.  See the section note above.

2. *Non-degeneracy.*  `root_Pconstructible_le_six_coeffs` needs its polynomial to be
   `≠ 0`, and `ChainGood` does not give that.  The four new conjuncts `(hne1) … (hne4)`
   do: each says that the corresponding step *function* is not identically `0`.  That is
   exactly the missing hypothesis, and it is a condition on the data `(I, lam, x, mu)`,
   not on the existential witness, so `exists_open_good7/8` can supply it.

   **A non-zero leading coefficient is NOT enough**, which is the substantive finding
   behind this restatement.  `chainStep1 A B lam = psumY A 3 + 3·lam·yNBY A B
   + 3·lam^2·yConicY A B + lam^3·psumY B 3`, and the leading coefficient
   `psumY B 3 = ∑ᵢ Bᵢ³` vanishes already for `B = ![1, -1] ≠ 0`; worse, with
   `A = B = ![1, -1]` (so `n = 2`) **all four** coefficients vanish, i.e.
   `chainStep1 A B ≡ 0` although `B ≠ 0`.  The same objection defeats
   `ChainB.V αs I lam x mu ≠ 0` for step 4 and `ChainB.Wt αs I lam j ≠ 0` for steps 2
   and 3: nonzero direction, identically zero step function.  So the condition really is
   "not identically zero", and it cannot be replaced by the simpler data conditions.

   *Recommendation to the caller:* **`ChainGood` should be extended with these four
   conjuncts.**  At each rational centre a strict sign change across each step function
   makes each step nonzero *somewhere*, and "step `k` is nonzero somewhere" is **open**
   in `(I, lam, …)`, so the open set of good inputs inherits all four.  `ChainGood` is not
   edited here, since it has other callers.

   For step 3 the hypothesis is on `chainStep3Cleared`, not on `chainStep3'`, because
   `chainStep3Cleared P q₀ (t • w₁ + w₃) = yBdotY P (t • w₁ + w₃) (t • w₁ + w₃) ^ 3 *
   chainStep3' …` and that cubic denominator may vanish away from the good set;
   `chainStep3Cleared` is the polynomial the degree bound `≤ 6` applies to.

   `hchain` is used only for the four step equations and the two denominators; its
   `Function.Injective (chainY …)` conjunct is not needed. -/
theorem stepRoots_Pconstructible {q : ℝ[X]} {αs : Fin n → ℝ} {I : ChainBInputs n}
    (hmon : q.Monic) (hn : 0 < n) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoef : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin n, q.eval (αs i) = 0)
    (hnd : Function.Injective αs)
    (hI : ∀ k, PConstructible (I.a k) ∧ PConstructible (I.b k) ∧ PConstructible (I.g k) ∧
      PConstructible (I.w1 k) ∧ PConstructible (I.w2 k) ∧ PConstructible (I.w3 k))
    (lam x mu kappa : ℝ) (hchain : ChainGood (chainBtoY αs I) lam x mu kappa)
    (hne1 : ∃ t : ℝ, chainStep1' (chainBtoY αs I) t ≠ 0)
    (hne2 : ∃ t : ℝ, chainStep2' (chainBtoY αs I) lam t ≠ 0)
    (hne3 : ∃ t : ℝ, chainStep3Cleared (chainP (chainBtoY αs I) lam)
      (chainQ0 (chainBtoY αs I) lam x)
      (t • chainW1 (chainBtoY αs I) lam + chainW3 (chainBtoY αs I) lam) ≠ 0)
    (hne4 : ∃ t : ℝ, chainStep4' (chainBtoY αs I) lam x mu t ≠ 0) :
    PConstructible lam ∧ PConstructible x ∧ PConstructible mu ∧ PConstructible kappa := by
  have ha : ∀ k, PConstructible (I.a k) := fun k => (hI k).1
  have hb : ∀ k, PConstructible (I.b k) := fun k => (hI k).2.1
  have hg : ∀ k, PConstructible (I.g k) := fun k => (hI k).2.2.1
  have hw1 : ∀ k, PConstructible (I.w1 k) := fun k => (hI k).2.2.2.1
  have hw2 : ∀ k, PConstructible (I.w2 k) := fun k => (hI k).2.2.2.2.1
  have hw3 : ∀ k, PConstructible (I.w3 k) := fun k => (hI k).2.2.2.2.2
  -- the `chainProjN` denominator, in `b`-coordinates: `ChainGood`'s first nonzero
  have hden1Y : yNBY (yvec αs (ChainB.P I lam)) (yvec αs I.g) ≠ 0 := by
    rw [ChainB.yvec_P]
    simpa only [chainBtoY, ChainYInputs.g] using hchain.2.2.2.2.1
  have hden1 : yNB αs (ChainB.P I lam) I.g ≠ 0 := hden1Y
  -- the `g` slot of the y-space chain, spelled both ways
  have hgdef : (chainBtoY αs I).g = yvec αs I.g := by
    simp only [chainBtoY, ChainYInputs.g]
  -- step 1: a cubic, from `psumY_line_poly`
  have hstep1 (t : ℝ) : chainStep1' (chainBtoY αs I) t
      = chainStep1 (yvec αs I.a) (yvec αs I.b) t := rfl
  obtain ⟨g1, hdeg1, hcoeff1, heval1⟩ :=
    exists_step1_poly_of_roots I.a I.b hmon hn hnat hsep hcoef hαs hnd ha hb
  have hg1ne : g1 ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hne1
    rw [hstep1 t] at ht
    exact ht (by simpa using (heval1 t).symm)
  have hstep1lam : chainStep1 (yvec αs I.a) (yvec αs I.b) lam = 0 := by
    rw [← hstep1 lam]
    simpa only [chainStep1'] using hchain.1
  have hlam : PConstructible lam :=
    root_Pconstructible_le_six_coeffs hg1ne (by omega) hcoeff1
      (by rw [heval1 lam, hstep1lam])
  -- the `b`-vector `P = a + lam b`, and the three `N_P`-projections
  have hP : ∀ k, PConstructible (ChainB.P I lam k) := by
    intro k
    rw [ChainB.P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.add (ha k) (PConstructible.mul hlam (hb k))
  have hproj (w : Fin n → ℝ) (hw : ∀ k, PConstructible (w k)) :
      ∀ k, PConstructible (ChainB.projN αs (ChainB.P I lam) I.g w k) := by
    intro k
    rw [ChainB.projN, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.sub (hw k)
      (PConstructible.mul
        (PConstructible.div
          (yNB_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hw)
          (yNB_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hg))
        (hg k))
  have hW1 : ∀ k, PConstructible (ChainB.Wt αs I lam 0 k) := by
    simpa only [ChainB.Wt] using (hproj I.w1 hw1)
  have hW2 : ∀ k, PConstructible (ChainB.Wt αs I lam 1 k) := by
    simpa only [ChainB.Wt] using (hproj I.w2 hw2)
  -- step 2: a quadratic in `x`, from the line expansion of the conic form
  have hstep2 (t : ℝ) : chainStep2' (chainBtoY αs I) lam t
      = chainStep2 (yvec αs (ChainB.P I lam)) (yvec αs I.g)
        (yvec αs (ChainB.Wt αs I lam 0)) (yvec αs (ChainB.Wt αs I lam 1)) t := by
    simp only [chainStep2', chainW1, chainW2]
    rw [← ChainB.yvec_P αs I lam, ← ChainB.yvec_Wt αs I lam 0 hden1,
      ← ChainB.yvec_Wt αs I lam 1 hden1, hgdef]
  obtain ⟨g2, hdeg2, hcoeff2, heval2⟩ := exists_step2_poly_of_roots (P := ChainB.P I lam)
    I.g (ChainB.Wt αs I lam 0) (ChainB.Wt αs I lam 1)
    hmon hn hnat hsep hcoef hαs hnd hP hg hW1 hW2
  have hg2ne : g2 ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hne2
    rw [hstep2 t] at ht
    exact ht (by simpa using (heval2 t).symm)
  have hstep2x : chainStep2 (yvec αs (ChainB.P I lam)) (yvec αs I.g)
    (yvec αs (ChainB.Wt αs I lam 0)) (yvec αs (ChainB.Wt αs I lam 1)) x = 0 := by
    rw [← hstep2 x]
    simpa only [chainStep2'] using hchain.2.1
  have hx : PConstructible x :=
    root_Pconstructible_le_six_coeffs hg2ne (by omega) hcoeff2
      (by rw [heval2 x, hstep2x])
  -- `q₀` and the third projection, needed by steps 3 and 4
  have hW3 : ∀ k, PConstructible (ChainB.Wt αs I lam 2 k) := by
    simpa only [ChainB.Wt] using (hproj I.w3 hw3)
  have hQ0 : ∀ k, PConstructible (ChainB.Q0 αs I lam x k) := by
    intro k
    rw [ChainB.Q0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.add (hW1 k) (PConstructible.mul hx (hW2 k))
  -- step 3: the denominator-cleared sextic
  have hlin (t : ℝ) : t • yvec αs (ChainB.Wt αs I lam 0)
      + yvec αs (ChainB.Wt αs I lam 2) = chainD (chainBtoY αs I) lam t := by
    have h := ChainB.yvec_D αs I lam t hden1
    rw [ChainB.D, yvec_add, yvec_smul] at h
    exact h
  have hcl (t : ℝ) : chainStep3Cleared (yvec αs (ChainB.P I lam))
      (yvec αs (ChainB.Q0 αs I lam x))
      (t • yvec αs (ChainB.Wt αs I lam 0) + yvec αs (ChainB.Wt αs I lam 2))
      = chainStep3Cleared (chainP (chainBtoY αs I) lam) (chainQ0 (chainBtoY αs I) lam x)
        (t • chainW1 (chainBtoY αs I) lam + chainW3 (chainBtoY αs I) lam) := by
    rw [ChainB.yvec_P, ChainB.yvec_Q0 αs I lam x hden1, chainW1, chainW3,
      ChainB.yvec_Wt αs I lam 0 hden1, ChainB.yvec_Wt αs I lam 2 hden1]
  obtain ⟨g3, hdeg3, hcoeff3, heval3⟩ := exists_step3_poly (P := ChainB.P I lam)
    (ChainB.Q0 αs I lam x) (ChainB.Wt αs I lam 0) (ChainB.Wt αs I lam 2)
    hmon hn hnat hsep hcoef hαs hnd hP hQ0 hW1 hW3
  have hg3ne : g3 ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hne3
    rw [← hcl t] at ht
    exact ht (by simpa using (heval3 t).symm)
  have hden2' : yBdotY (chainP (chainBtoY αs I) lam)
      (mu • chainW1 (chainBtoY αs I) lam + chainW3 (chainBtoY αs I) lam)
      (mu • chainW1 (chainBtoY αs I) lam + chainW3 (chainBtoY αs I) lam) ≠ 0 := by
    simpa only [chainD, chainW1, chainW3, chainWt] using hchain.2.2.2.2.2.1
  have h3zero : chainStep3 (chainP (chainBtoY αs I) lam) (chainQ0 (chainBtoY αs I) lam x)
      (chainW1 (chainBtoY αs I) lam) (chainW3 (chainBtoY αs I) lam) mu = 0 := by
    simpa only [chainStep3'] using hchain.2.2.1
  have hclmu : chainStep3Cleared (chainP (chainBtoY αs I) lam)
      (chainQ0 (chainBtoY αs I) lam x)
      (mu • chainW1 (chainBtoY αs I) lam + chainW3 (chainBtoY αs I) lam) = 0 := by
    rw [chainStep3Cleared_eq' hden2', h3zero, mul_zero]
  have hmu : PConstructible mu :=
    root_Pconstructible_le_six_coeffs hg3ne hdeg3 hcoeff3
      (by rw [heval3 mu, hcl mu, hclmu])
  -- step 4: the quintic
  have hD : ∀ k, PConstructible (ChainB.D αs I lam mu k) := by
    intro k
    rw [ChainB.D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.add (PConstructible.mul hmu (hW1 k)) (hW3 k)
  have hBdotDD : PConstructible (yBdot αs (ChainB.P I lam) (ChainB.D αs I lam mu)
      (ChainB.D αs I lam mu)) :=
    yBdot_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hD hD
  have hBdotQD : PConstructible (yBdot αs (ChainB.P I lam) (ChainB.Q0 αs I lam x)
      (ChainB.D αs I lam mu)) :=
    yBdot_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hQ0 hD
  have hV : ∀ k, PConstructible (ChainB.V αs I lam x mu k) := by
    intro k
    rw [ChainB.V, ChainB.conicPt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.sub (hQ0 k)
      (PConstructible.mul
        (PConstructible.div (PConstructible.mul (nat_Pconstructible 2) hBdotQD) hBdotDD)
        (hD k))
  have hden2b : yBdot αs (ChainB.P I lam) (ChainB.D αs I lam mu)
      (ChainB.D αs I lam mu) ≠ 0 := by
    rw [yBdot_eq_yBdotY, ChainB.yvec_P, ChainB.yvec_D αs I lam mu hden1]
    simpa only [chainD, chainW1, chainW3, chainWt] using hden2'
  have hstep4 (t : ℝ) : chainStep4 (yvec αs (ChainB.P I lam))
      (yvec αs (ChainB.V αs I lam x mu)) t = chainStep4' (chainBtoY αs I) lam x mu t := by
    simp only [chainStep4', chainStep4]
    rw [ChainB.yvec_P, ChainB.yvec_V αs I lam x mu hden1 hden2b]
  obtain ⟨g4, hdeg4, hcoeff4, heval4⟩ := exists_step4_poly (P := ChainB.P I lam)
    (ChainB.V αs I lam x mu) hmon hn hnat hsep hcoef hαs hnd hP hV
  have hg4ne : g4 ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hne4
    rw [← hstep4 t] at ht
    exact ht (by simpa using (heval4 t).symm)
  have hstep4kappa : chainStep4 (yvec αs (ChainB.P I lam))
      (yvec αs (ChainB.V αs I lam x mu)) kappa = 0 := by
    rw [hstep4 kappa]
    simpa only [chainStep4'] using hchain.2.2.2.1
  have hkappa : PConstructible kappa :=
    root_Pconstructible_le_six_coeffs hg4ne (by omega) hcoeff4
      (by rw [heval4 kappa, hstep4kappa])
  exact ⟨hlam, hx, hmu, hkappa⟩



/-- **The output `b`-vector is P-constructible.** This is the intended statement (the root

hypotheses added; `hchain` is *not* needed, only the P-constructibility of the inputs and of

the four step roots). Every entry of the chain is a `b`-linear combination of the inputs with

a symmetric-functional coefficient, so the arithmetic closes with `PConstructible.add`,
`.mul`, `.div` and the three pairing lemmas. -/
theorem chainBLift_Pconstructible_of_roots {q : ℝ[X]} {αs : Fin n → ℝ}
    {I : ChainBInputs n}
    (hmon : q.Monic) (hn : 0 < n) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoef : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin n, q.eval (αs i) = 0)
    (hnd : Function.Injective αs)
    (hI : ∀ k, PConstructible (I.a k) ∧ PConstructible (I.b k) ∧ PConstructible (I.g k) ∧
      PConstructible (I.w1 k) ∧ PConstructible (I.w2 k) ∧ PConstructible (I.w3 k))
    (lam x mu kappa : ℝ)
    (hroots : PConstructible lam ∧ PConstructible x ∧ PConstructible mu ∧
      PConstructible kappa) :
    ∀ k, PConstructible (ChainB.out αs I lam x mu kappa k) := by
  have ha : ∀ k, PConstructible (I.a k) := fun k => (hI k).1
  have hb : ∀ k, PConstructible (I.b k) := fun k => (hI k).2.1
  have hg : ∀ k, PConstructible (I.g k) := fun k => (hI k).2.2.1
  have hw1 : ∀ k, PConstructible (I.w1 k) := fun k => (hI k).2.2.2.1
  have hw2 : ∀ k, PConstructible (I.w2 k) := fun k => (hI k).2.2.2.2.1
  have hw3 : ∀ k, PConstructible (I.w3 k) := fun k => (hI k).2.2.2.2.2
  have hP : ∀ k, PConstructible (ChainB.P I lam k) := by
    intro k
    rw [ChainB.P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.add (ha k) (PConstructible.mul hroots.1 (hb k))
  have hproj (w : Fin n → ℝ) (hw : ∀ k, PConstructible (w k)) :
      ∀ k, PConstructible (ChainB.projN αs (ChainB.P I lam) I.g w k) := by
    intro k
    rw [ChainB.projN, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.sub (hw k)
      (PConstructible.mul
        (PConstructible.div
          (yNB_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hw)
          (yNB_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hg))
        (hg k))
  have hW1 : ∀ k, PConstructible (ChainB.Wt αs I lam 0 k) := by
    simpa only [ChainB.Wt] using (hproj I.w1 hw1)
  have hW2 : ∀ k, PConstructible (ChainB.Wt αs I lam 1 k) := by
    simpa only [ChainB.Wt] using (hproj I.w2 hw2)
  have hW3 : ∀ k, PConstructible (ChainB.Wt αs I lam 2 k) := by
    simpa only [ChainB.Wt] using (hproj I.w3 hw3)
  have hQ0 : ∀ k, PConstructible (ChainB.Q0 αs I lam x k) := by
    intro k
    rw [ChainB.Q0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.add (hW1 k) (PConstructible.mul hroots.2.1 (hW2 k))
  have hD : ∀ k, PConstructible (ChainB.D αs I lam mu k) := by
    intro k
    rw [ChainB.D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.add (PConstructible.mul hroots.2.2.1 (hW1 k)) (hW3 k)
  have hBdotDD : PConstructible (yBdot αs (ChainB.P I lam) (ChainB.D αs I lam mu)
      (ChainB.D αs I lam mu)) :=
    yBdot_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hD hD
  have hBdotQD : PConstructible (yBdot αs (ChainB.P I lam) (ChainB.Q0 αs I lam x)
      (ChainB.D αs I lam mu)) :=
    yBdot_Pconstructible hmon hn hnat hsep hcoef hαs hnd hP hQ0 hD
  have hV : ∀ k, PConstructible (ChainB.V αs I lam x mu k) := by
    intro k
    rw [ChainB.V, ChainB.conicPt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.sub (hQ0 k)
      (PConstructible.mul
        (PConstructible.div (PConstructible.mul (nat_Pconstructible 2) hBdotQD) hBdotDD)
        (hD k))
  intro k
  rw [ChainB.out, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact PConstructible.add (hP k) (PConstructible.mul hroots.2.2.2 (hV k))

end

end Pconstructible
