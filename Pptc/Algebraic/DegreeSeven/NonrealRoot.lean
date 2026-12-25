import Pptc.Algebraic.DegreeSeven.SignCertificate
import Pptc.Algebraic.DegreeSeven.StereographicLine
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.IntermediateValue

/-! # Pptc.Algebraic.DegreeSeven.NonrealRoot

Every real root of a septic with P-constructible coefficients and a non-real root is
P-constructible (`root_Pconstructible_of_nonreal_root`).

The proof splits on the number of non-real conjugate pairs:

* `root_Pconstructible_of_nonSeparable` handles the non-separable case;
* `root_Pconstructible_of_two_conjugate_pairs_monic` handles `s ≥ 2`: from the cone point
  and the definite two-planes one builds a totally isotropic plane through the cone point
  (`exists_cone_point_Pconstructible`, `exists_orth_neg_Pconstructible`,
  `exists_isotropic_orth_Pconstructible`), kills the top three resolvent coefficients, and
  finishes with the power-law engine;
* `root_Pconstructible_of_one_conjugate_pair` handles `s = 1`: a P-constructible point
  `P₀` on the light cone (the same `exists_cone_point_Pconstructible`), the conjugation sign
  certificate `exists_sign_change`, rational witnesses by density, the sextic along the
  stereographic line, and the same tail.
-/

open Polynomial Matrix

open Polynomial Matrix

open Polynomial Matrix

open Polynomial Matrix Module

open Polynomial Matrix Module

open Polynomial Matrix Module

open Polynomial Matrix

open Matrix

open Polynomial

open Matrix

open Polynomial Filter

open Polynomial Matrix

open Polynomial

open Polynomial Matrix

open Polynomial Matrix

open Polynomial Matrix

open Polynomial Matrix

open Polynomial Matrix

open Polynomial Matrix

open Polynomial Matrix

/- ==================== assembly and the issue statement ==================== -/


open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-! ### Continuity of the stereographic cubic

The sign certificate `exists_sign_change` produces *some* real directions on which the cubic
has a prescribed sign; to obtain P-constructible (rational) directions we use density, which
needs continuity of the composite `d ↦ p3vec q (Lcomb q (stereo (Gram q) P₀ d))`.  Everything
in sight is polynomial, so continuity is proved coordinatewise. -/

-- Theorem: `qform` is continuous in its vector argument.
theorem continuous_qform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => qform A x) := by
  rw [show (fun x : Fin n → ℝ => qform A x)
      = fun x => ∑ j, ∑ k, x j * A j k * x k by
    funext x; rw [qform_eq_sum]]
  fun_prop

-- Theorem: `bilin A y ·` is continuous in its second argument.
theorem continuous_bilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ => bilin A y x) := by
  rw [show (fun x : Fin n → ℝ => bilin A y x)
      = fun x => ∑ j, ∑ k, y j * A j k * x k by
    funext x; rw [bilin_eq_sum]]
  fun_prop

-- Theorem: `stereo` is continuous in the direction.
theorem continuous_stereo (q : ℝ[X]) (P₀ : Fin 6 → ℝ) :
    Continuous (fun d : Fin 6 → ℝ => stereo (Gram q) P₀ d) := by
  apply continuous_pi
  intro i
  have hq : Continuous (fun d : Fin 6 → ℝ => qform (Gram q) d) := continuous_qform _
  have hb : Continuous (fun d : Fin 6 → ℝ => bilin (Gram q) P₀ d) := continuous_bilin _ _
  have hfun : (fun d : Fin 6 → ℝ => stereo (Gram q) P₀ d i)
      = fun d => qform (Gram q) d * P₀ i - (2 * bilin (Gram q) P₀ d) * d i := by
    funext d
    simp only [stereo, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact (hq.mul continuous_const).sub ((continuous_const.mul hb).mul (continuous_apply i))

-- Theorem: `Lcomb q` is continuous.
theorem continuous_Lcomb (q : ℝ[X]) :
    Continuous (fun v : Fin 6 → ℝ => Lcomb q v) := by
  apply continuous_pi
  intro i
  have hfun : (fun v : Fin 6 → ℝ => Lcomb q v i)
      = fun v => ∑ j : Fin 6, v j * bvec q j i := by
    funext v
    rw [Lcomb, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  fun_prop

-- Theorem: the stereographic cubic is continuous in the direction.
theorem continuous_Phi (q : ℝ[X]) (P₀ : Fin 6 → ℝ) :
    Continuous (fun d : Fin 6 → ℝ => p3vec q (Lcomb q (stereo (Gram q) P₀ d))) :=
  (continuous_p3vec q).comp ((continuous_Lcomb q).comp (continuous_stereo q P₀))

-- Theorem: `stereo` of P-constructible data has P-constructible coordinates.
theorem stereo_Pconstructible (q : ℝ[X]) (hq : ∀ k, PConstructible (q.coeff k))
    {P₀ d : Fin 6 → ℝ} (hP₀ : ∀ i, PConstructible (P₀ i))
    (hd : ∀ i, PConstructible (d i)) :
    ∀ i, PConstructible (stereo (Gram q) P₀ d i) := by
  intro i
  have hG : ∀ i j, PConstructible (Gram q i j) := Gram_Pconstructible q hq
  have hqform : PConstructible (qform (Gram q) d) := bilin_Pconstructible hG hd hd
  have hbilin : PConstructible (bilin (Gram q) P₀ d) := bilin_Pconstructible hG hP₀ hd
  simp only [stereo, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact PConstructible.sub (PConstructible.mul hqform (hP₀ i))
    (PConstructible.mul (PConstructible.mul (by pconstructible) hbilin) (hd i))


/-! ### The `s ≥ 2` case: a totally isotropic plane through the cone point

From the P-constructible cone point `P₀` of `qform (Gram q)` and the definite two-planes of
`neg_dir_of_pair` / `pos_dir_of_pair`, project to the hyperplane `bilin (Gram q) P₀ · = 0`
and rationalise to obtain P-constructible `e`, `f` orthogonal to `P₀` with `Q e < 0 < Q f`.
The line `e + t f` then meets the cone again at a P-constructible `x ⊥ P₀` that is
independent of `P₀`, so `(P₀, x)` is a totally isotropic plane; `binary_cubic_zero` kills
the binary cubic on it. -/

-- Theorem: if `w` is not a scalar multiple of a nonzero `v`, then `s • v + t • w = 0` forces
-- `s = t = 0` (used to show the constructed `φ` is nonzero).
theorem smul_add_smul_eq_zero_of_not_parallel {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v w : V} (hv : v ≠ 0) (h : ¬ ∃ c : ℝ, w = c • v) {s t : ℝ}
    (hst : s • v + t • w = 0) : s = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, add_zero] at hst
    rcases smul_eq_zero.mp hst with h1 | h1
    · exact ⟨h1, rfl⟩
    · exact absurd h1 hv
  · exfalso
    apply h
    refine ⟨-(s * t⁻¹), ?_⟩
    have h1 : t • w = -(s • v) := eq_neg_of_add_eq_zero_right hst
    calc w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • (-(s • v)) := by rw [h1]
      _ = (-(s * t⁻¹)) • v := by rw [smul_neg, smul_smul, ← neg_smul, mul_comm]

-- Theorem: a monic separable septic with a non-real root has a P-constructible nonzero
-- cone point for the trace form on `{p1 = 0}`.
theorem exists_cone_point_Pconstructible (q : ℝ[X]) (hmon : q.Monic) (hnat : q.natDegree = 7)
    (hsep : q.Separable) (hq : ∀ k, PConstructible (q.coeff k)) {z : ℂ}
    (hz : (q.map (algebraMap ℝ ℂ)).eval z = 0) (hzim : z.im ≠ 0) :
    ∃ P₀ : Fin 6 → ℝ, (∀ i, PConstructible (P₀ i)) ∧ qform (Gram q) P₀ = 0 ∧ P₀ ≠ 0 := by
  obtain ⟨fneg, hfnegdeg, hfneg1, hfneg2⟩ := exists_neg_trace q hmon hnat hsep hz hzim
  obtain ⟨fpos, hfposdeg, hfpos1, hfpos2⟩ := exists_pos_trace q hmon hnat hsep hz hzim
  have hvecneg_p1 : p1vec q (vecOf fneg) = 0 := by
    rw [p1vec_vecOf q fneg hfnegdeg, hfneg1]
  have hLneg : Lcomb q (coeff6 (vecOf fneg)) = vecOf fneg := Lcomb_coeff6 q hvecneg_p1
  have hQneg : qform (Gram q) (coeff6 (vecOf fneg)) = -2 := by
    rw [← qform_Hmat_Lcomb q (coeff6 (vecOf fneg)), hLneg, qform_Hmat_eq_hermiteForm,
      hermiteForm_eq_trace_sq, polyOfVec_vecOf hfnegdeg, hfneg2]
  set gpos : ℝ[X] := fpos - C (2 / 7) with hgpos
  have hgposdeg : gpos.natDegree ≤ 6 := by
    rw [hgpos]
    refine le_trans (Polynomial.natDegree_sub_le fpos (C (2 / 7))) ?_
    rw [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
    exact hfposdeg
  have hvecpos_p1 : p1vec q (vecOf gpos) = 0 := by
    rw [p1vec_vecOf q gpos hgposdeg, hgpos, aeval_sub_C, Matrix.trace_sub,
      Matrix.trace_smul, hfpos1, Matrix.trace_one]
    norm_num
  have hLpos : Lcomb q (coeff6 (vecOf gpos)) = vecOf gpos := Lcomb_coeff6 q hvecpos_p1
  have hQpos : qform (Gram q) (coeff6 (vecOf gpos)) = 10 / 7 := by
    rw [← qform_Hmat_Lcomb q (coeff6 (vecOf gpos)), hLpos, qform_Hmat_eq_hermiteForm,
      hermiteForm_eq_trace_sq, polyOfVec_vecOf hgposdeg, hgpos, aeval_sub_C,
      trace_sq_sub_scalar, hfpos1, hfpos2]
    norm_num
  obtain ⟨rneg, hrneg⟩ := exists_rat_vec_pos 6 (continuous_qform (Gram q)).neg
    (x := coeff6 (vecOf fneg)) (by linarith : 0 < -qform (Gram q) (coeff6 (vecOf fneg)))
  obtain ⟨rpos, hrpos⟩ := exists_rat_vec_pos 6 (continuous_qform (Gram q))
    (x := coeff6 (vecOf gpos)) (by linarith : 0 < qform (Gram q) (coeff6 (vecOf gpos)))
  set e : Fin 6 → ℝ := fun i => (rneg i : ℝ) with he
  set f : Fin 6 → ℝ := fun i => (rpos i : ℝ) with hf
  have heP : ∀ i, PConstructible (e i) := fun i => rat_Pconstructible (rneg i)
  have hfP : ∀ i, PConstructible (f i) := fun i => rat_Pconstructible (rpos i)
  have heQ : qform (Gram q) e < 0 := by simpa using hrneg
  have hfQ : 0 < qform (Gram q) f := hrpos
  exact exists_isotropic_Pconstructible q hq heP hfP heQ hfQ

-- Theorem: there is a P-constructible affine projection onto the hyperplane
-- `bilin A P₀ · = 0`, of the form `y ↦ c • y - bilin A P₀ y • u` with `c ≠ 0`.
theorem exists_orth_projection {A : Matrix (Fin 6) (Fin 6) ℝ}
    (hA : ∀ i j, PConstructible (A i j)) {P₀ : Fin 6 → ℝ} (hP₀ : ∀ i, PConstructible (P₀ i)) :
    ∃ (c : ℝ) (u : Fin 6 → ℝ), c ≠ 0 ∧ PConstructible c ∧ (∀ i, PConstructible (u i)) ∧
      ∀ y, bilin A P₀ (c • y - bilin A P₀ y • u) = 0 := by
  classical
  have hsingle : ∀ i j : Fin 6,
      PConstructible ((Pi.single i (1 : ℝ) : Fin 6 → ℝ) j) := by
    intro i j
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same]; exact PConstructible.base_one
    · rw [Pi.single_eq_of_ne hji]; exact zero_Pconstructible
  by_cases h : ∃ i : Fin 6, bilin A P₀ (Pi.single i (1 : ℝ)) ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨bilin A P₀ (Pi.single i (1 : ℝ)), Pi.single i (1 : ℝ), hi,
      bilin_Pconstructible hA hP₀ (hsingle i), hsingle i, ?_⟩
    intro y
    rw [sub_eq_add_neg, bilin_add_right, bilin_smul_right,
      show -(bilin A P₀ y • Pi.single i (1 : ℝ))
          = (-(bilin A P₀ y)) • Pi.single i (1 : ℝ) by rw [neg_smul],
      bilin_smul_right]
    ring
  · push Not at h
    refine ⟨1, 0, one_ne_zero, PConstructible.base_one, fun i => zero_Pconstructible, ?_⟩
    intro y
    have hy : y = ∑ i : Fin 6, y i • (Pi.single i (1 : ℝ) : Fin 6 → ℝ) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro k _ hkj
        rw [Pi.single_eq_of_ne (Ne.symm hkj), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hzero : bilin A P₀ y = 0 := by
      rw [hy, bilin_sum_right]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [bilin_smul_right, h i, mul_zero]
    simp [hzero]

-- Theorem: if `Q = qform A` is negative definite on the real plane spanned by `v₁, v₂`, then
-- there is a P-constructible `e` with `bilin A P₀ e = 0` and `Q e < 0`.
theorem exists_orth_neg_Pconstructible {A : Matrix (Fin 6) (Fin 6) ℝ}
    (hA : ∀ i j, PConstructible (A i j)) {P₀ : Fin 6 → ℝ} (hP₀ : ∀ i, PConstructible (P₀ i))
    {v₁ v₂ : Fin 6 → ℝ}
    (hdef : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → qform A (a • v₁ + b • v₂) < 0) :
    ∃ e : Fin 6 → ℝ, (∀ i, PConstructible (e i)) ∧ bilin A P₀ e = 0 ∧ qform A e < 0 := by
  classical
  obtain ⟨c, u, hcne, hcP, huP, hproj⟩ := exists_orth_projection hA hP₀
  have hreal : ∃ e₀ : Fin 6 → ℝ, bilin A P₀ e₀ = 0 ∧ qform A e₀ < 0 := by
    by_cases hb : bilin A P₀ v₁ = 0 ∧ bilin A P₀ v₂ = 0
    · exact ⟨v₁, hb.1, by simpa using hdef 1 0 (Or.inl one_ne_zero)⟩
    · refine ⟨bilin A P₀ v₂ • v₁ - bilin A P₀ v₁ • v₂, ?_, ?_⟩
      · rw [sub_eq_add_neg, bilin_add_right, bilin_smul_right,
          show -(bilin A P₀ v₁ • v₂) = (-(bilin A P₀ v₁)) • v₂ by rw [neg_smul],
          bilin_smul_right]
        ring
      · have hab : bilin A P₀ v₂ ≠ 0 ∨ (-(bilin A P₀ v₁)) ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hb ⟨neg_eq_zero.mp hc.2, hc.1⟩
        have hq := hdef (bilin A P₀ v₂) (-(bilin A P₀ v₁)) hab
        have heq : bilin A P₀ v₂ • v₁ - bilin A P₀ v₁ • v₂
            = bilin A P₀ v₂ • v₁ + (-(bilin A P₀ v₁)) • v₂ := by
          rw [sub_eq_add_neg, neg_smul]
        rwa [heq]
  obtain ⟨e₀, hBe₀, he₀Q⟩ := hreal
  set π : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun y => c • y - (bilin A P₀ y) • u with hπ
  have hcont : Continuous (fun y : Fin 6 → ℝ => -qform A (π y)) := by
    have h2 : Continuous (fun y : Fin 6 → ℝ => c • y - (bilin A P₀ y) • u) := by
      have h1 : Continuous (fun y : Fin 6 → ℝ => bilin A P₀ y) := continuous_bilin A P₀
      have hc : Continuous (fun y : Fin 6 → ℝ => c • y) := continuous_id.const_smul c
      have hu : Continuous (fun y : Fin 6 → ℝ => (bilin A P₀ y) • u) :=
        h1.smul (continuous_const : Continuous (fun _ : Fin 6 → ℝ => u))
      exact hc.sub hu
    exact ((continuous_qform A).neg).comp h2
  have hπe₀ : π e₀ = c • e₀ := by
    change c • e₀ - (bilin A P₀ e₀) • u = c • e₀
    rw [hBe₀, zero_smul, sub_zero]
  have hx : 0 < -qform A (π e₀) := by
    rw [hπe₀, qform_smul]
    nlinarith [he₀Q, sq_pos_of_ne_zero hcne]
  obtain ⟨r, hr⟩ := exists_rat_vec_pos 6 hcont (x := e₀) hx
  set er : Fin 6 → ℝ := fun i => (r i : ℝ) with her
  have herP : ∀ i, PConstructible (er i) := fun i => rat_Pconstructible (r i)
  have hQer : qform A (π er) < 0 := neg_pos.mp hr
  refine ⟨π er, ?_, ?_, hQer⟩
  · intro i
    have hbil : PConstructible (bilin A P₀ er) := bilin_Pconstructible hA hP₀ herP
    rw [hπ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.sub (PConstructible.mul hcP (herP i))
      (PConstructible.mul hbil (huP i))
  · simpa only [hπ] using hproj er

-- Theorem: from a cone point `P₀` and P-constructible `e, f ⟂ P₀` with `Q e < 0 < Q f`,
-- there is a P-constructible isotropic `x ⟂ P₀` independent of `P₀`.
theorem exists_isotropic_orth_Pconstructible (q : ℝ[X]) (hq : ∀ k, PConstructible (q.coeff k))
    {P₀ e f : Fin 6 → ℝ} (hQ₀ : qform (Gram q) P₀ = 0)
    (he : ∀ i, PConstructible (e i)) (hf : ∀ i, PConstructible (f i))
    (hBe : bilin (Gram q) P₀ e = 0) (hBf : bilin (Gram q) P₀ f = 0)
    (heQ : qform (Gram q) e < 0) (hfQ : 0 < qform (Gram q) f) :
    ∃ x : Fin 6 → ℝ, (∀ i, PConstructible (x i)) ∧ qform (Gram q) x = 0 ∧
      bilin (Gram q) P₀ x = 0 ∧ ¬ ∃ k : ℝ, x = k • P₀ := by
  obtain ⟨t, htP, htpos, htroot⟩ := exists_pos_isotropic_param q hq he hf heQ hfQ
  refine ⟨e + t • f, fun i => PConstructible.add (he i) (PConstructible.mul htP (hf i)),
    htroot, ?_, ?_⟩
  · rw [bilin_add_right, bilin_smul_right, hBe, hBf, mul_zero, add_zero]
  · rintro ⟨k, hk⟩
    have heq : e = k • P₀ - t • f := eq_sub_iff_add_eq.mpr hk
    have hQe : qform (Gram q) e = t ^ 2 * qform (Gram q) f := by
      rw [heq, show k • P₀ - t • f = k • P₀ + (-t) • f by rw [sub_eq_add_neg, neg_smul],
        qform_smul_add (Gram q) (Gram_symm q) k (-t) P₀ f, hQ₀, hBf]
      ring
    nlinarith [heQ, hfQ, sq_pos_of_pos htpos]

theorem exists_tschirnhaus_traces (q : ℝ[X]) (hmon : q.Monic) (hnat : q.natDegree = 7)
    (hsep : q.Separable) (hq : ∀ k, PConstructible (q.coeff k)) {z w : ℂ}
    (hz : (q.map (algebraMap ℝ ℂ)).eval z = 0) (hzim : z.im ≠ 0)
    (hw : (q.map (algebraMap ℝ ℂ)).eval w = 0) (hwim : w.im ≠ 0)
    (hzw : z ≠ w) (hzw' : z ≠ starRingEnd ℂ w) :
    ∃ φ : ℝ[X], (∀ k, PConstructible (φ.coeff k)) ∧ φ.natDegree ≤ 6 ∧ φ ≠ 0 ∧
      Matrix.trace (aeval (companion7 q) φ) = 0 ∧
      Matrix.trace ((aeval (companion7 q) φ) ^ 2) = 0 ∧
      Matrix.trace ((aeval (companion7 q) φ) ^ 3) = 0 := by
  obtain ⟨P₀, hP₀P, hQ₀, hP₀ne⟩ :=
    exists_cone_point_Pconstructible q hmon hnat hsep hq hz hzim
  obtain ⟨v1, v2, hneg⟩ := neg_dir_of_pair q hmon hnat hsep hz hzim hw hwim hzw hzw'
  obtain ⟨w1, w2, hpos⟩ := pos_dir_of_pair q hmon hnat hsep hz hzim hw hwim hzw hzw'
  obtain ⟨e, heP, hBe, heQ⟩ :=
    exists_orth_neg_Pconstructible (Gram_Pconstructible q hq) hP₀P hneg
  have hdefpos : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → qform (-Gram q) (a • w1 + b • w2) < 0 := by
    intro a b hab
    rw [qform_neg]
    linarith [hpos a b hab]
  obtain ⟨f, hfP, hBfneg, hfQneg⟩ :=
    exists_orth_neg_Pconstructible (A := -Gram q)
      (fun i j => neg_Pconstructible (Gram_Pconstructible q hq i j)) hP₀P hdefpos
  have hBf : bilin (Gram q) P₀ f = 0 := by
    rw [bilin_neg] at hBfneg
    linarith
  have hfQ : 0 < qform (Gram q) f := by
    rw [qform_neg] at hfQneg
    linarith
  obtain ⟨x, hxP, hQx, hBx, hxpar⟩ :=
    exists_isotropic_orth_Pconstructible q hq hQ₀ heP hfP hBe hBf heQ hfQ
  set cv : Fin 7 → ℝ := Lcomb q P₀ with hcv
  set cw : Fin 7 → ℝ := Lcomb q x with hcw
  have hcvP : ∀ i, PConstructible (cv i) := Lcomb_Pconstructible q hq hP₀P
  have hcwP : ∀ i, PConstructible (cw i) := Lcomb_Pconstructible q hq hxP
  have hqformv : qform (Hmat q) cv = 0 := by
    rw [hcv, qform_Hmat_Lcomb, hQ₀]
  have hqformw : qform (Hmat q) cw = 0 := by
    rw [hcw, qform_Hmat_Lcomb, hQx]
  have hbilinc : bilin (Hmat q) cv cw = 0 := by
    rw [hcv, hcw, bilin_Hmat_Lcomb, hBx]
  have hp1v : p1vec q cv = 0 := by rw [hcv, p1vec_Lcomb]
  have hp1w : p1vec q cw = 0 := by rw [hcw, p1vec_Lcomb]
  have hindep' : ¬ ∃ c : ℝ, cw = c • cv := by
    rintro ⟨c, hc⟩
    apply hxpar
    refine ⟨c, ?_⟩
    have h1 : Lcomb q (x - c • P₀) = 0 := by
      rw [Lcomb_sub, Lcomb_smul, ← hcw, ← hcv, hc, sub_self]
    exact sub_eq_zero.mp (Lcomb_injective q h1)
  have hcvne : cv ≠ 0 := by
    intro h0
    have h1 : P₀ = 0 := Lcomb_injective q (by rw [hcv] at h0; exact h0)
    exact hP₀ne h1
  set Ncv : Matrix (Fin 7) (Fin 7) ℝ := aeval (companion7 q) (polyOfVec cv) with hNcv
  set Ncw : Matrix (Fin 7) (Fin 7) ℝ := aeval (companion7 q) (polyOfVec cw) with hNcw
  have hNcvP : ∀ i j, PConstructible (Ncv i j) := by
    intro i j
    rw [hNcv]
    exact aeval_entries_Pconstructible _ (companion7_entries_Pconstructible hq) _
      (polyOfVec_coeff_Pconstructible cv hcvP) i j
  have hNcwP : ∀ i j, PConstructible (Ncw i j) := by
    intro i j
    rw [hNcw]
    exact aeval_entries_Pconstructible _ (companion7_entries_Pconstructible hq) _
      (polyOfVec_coeff_Pconstructible cw hcwP) i j
  have hA : PConstructible (p3vec q cv) := by
    rw [p3vec, ← hNcv]; exact trace_pow_Pconstructible hNcvP 3
  have hDc : PConstructible (p3vec q cw) := by
    rw [p3vec, ← hNcw]; exact trace_pow_Pconstructible hNcwP 3
  have hB : PConstructible (3 * Matrix.trace (Ncv ^ 2 * Ncw)) :=
    PConstructible.mul (by pconstructible)
      (trace_mul_Pconstructible (matrix_pow_entries_Pconstructible hNcvP 2) hNcwP)
  have hC : PConstructible (3 * Matrix.trace (Ncv * Ncw ^ 2)) :=
    PConstructible.mul (by pconstructible)
      (trace_mul_Pconstructible hNcvP (matrix_pow_entries_Pconstructible hNcwP 2))
  obtain ⟨s, t, hsP, htP, _hstne, hcub⟩ :=
    binary_cubic_zero (a := p3vec q cv) (b := 3 * Matrix.trace (Ncv ^ 2 * Ncw))
      (c := 3 * Matrix.trace (Ncv * Ncw ^ 2)) (d := p3vec q cw) hA hB hC hDc
  set ψ : Fin 7 → ℝ := s • cv + t • cw with hψ
  have hψP : ∀ i, PConstructible (ψ i) := by
    intro i
    rw [hψ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact PConstructible.add (PConstructible.mul hsP (hcvP i))
      (PConstructible.mul htP (hcwP i))
  have hψne : ψ ≠ 0 := by
    intro h0
    have hcomb : s • cv + t • cw = 0 := by rw [← hψ]; exact h0
    obtain ⟨hs0, ht0⟩ := smul_add_smul_eq_zero_of_not_parallel hcvne hindep' hcomb
    rcases _hstne with h | h
    · exact h hs0
    · exact h ht0
  refine ⟨polyOfVec ψ, polyOfVec_coeff_Pconstructible ψ hψP, polyOfVec_natDegree_le ψ,
    polyOfVec_ne_zero hψne, ?_, ?_, ?_⟩
  · rw [← p1vec_eq_trace, hψ, p1vec_smul_add, hp1v, hp1w]
    ring
  · rw [← hermiteForm_eq_trace_sq q ψ, ← qform_Hmat_eq_hermiteForm, hψ,
      qform_smul_add (Hmat q) (Hmat_symm q), hqformv, hbilinc, hqformw]
    ring
  · have haeval : aeval (companion7 q) (polyOfVec ψ) = s • Ncv + t • Ncw := by
      rw [hψ, aeval_polyOfVec_smul_add, hNcv, hNcw]
    have hAc : p3vec q cv = Matrix.trace (Ncv ^ 3) := by rw [p3vec, ← hNcv]
    have hDc' : p3vec q cw = Matrix.trace (Ncw ^ 3) := by rw [p3vec, ← hNcw]
    rw [haeval, trace_cube_smul_add]
    rw [hAc, hDc'] at hcub
    ring_nf at hcub ⊢
    linarith

-- Theorem: a real root `β` of a monic septic `q` with P-constructible coefficients and two
-- non-real roots `z, w` in distinct conjugate classes is P-constructible. This is the `s ≥ 2`
-- case of issue #6.  Separability is not assumed: if `q` is not separable, either the
-- normalised `gcd q q'` or the quotient of `q` by it has degree at most `6` and kills `β`,
-- and the sextic engine already recovers `β` (see `root_Pconstructible_of_nonSeparable`
-- above); only the separable case goes through the Bring–Jerrard reduction.
theorem root_Pconstructible_of_two_conjugate_pairs_monic {q : ℝ[X]} (hmon : q.Monic)
    (hnat : q.natDegree = 7) (hq : ∀ k, PConstructible (q.coeff k))
    {z w : ℂ} (hz : (q.map (algebraMap ℝ ℂ)).eval z = 0) (hzim : z.im ≠ 0)
    (hw : (q.map (algebraMap ℝ ℂ)).eval w = 0) (hwim : w.im ≠ 0)
    (hzw : z ≠ w) (hzw' : z ≠ starRingEnd ℂ w) {β : ℝ} (hβ : q.eval β = 0) :
    PConstructible β := by
  by_cases hsep : q.Separable
  · obtain ⟨φ, hφc, hφdeg, hφne, hp1, hp2, hp3⟩ :=
      exists_tschirnhaus_traces q hmon hnat hsep hq hz hzim hw hwim hzw hzw'
    have hkill := charpoly_aeval_coeff_6_5_4_eq_zero hmon hnat hsep hp1 hp2 hp3
    have h7 : q.coeff 7 = 1 := by rw [← hnat]; exact hmon.coeff_natDegree
    have hdeg : q.natDegree ≤ 7 := le_of_eq hnat
    obtain ⟨c₀, c₁, c₂, c₃, hc₀, hc₁, hc₂, hc₃, hpow⟩ :=
      resolvent_powerLaw hq hβ h7 hdeg hφc hkill
    exact root_Pconstructible_of_powerLaw hφc hφdeg
      (natDegree_ne_zero_of_trace_zero hp1 hφne) hc₀ hc₁ hc₂ hc₃ hpow
  · exact root_Pconstructible_of_nonSeparable hmon hq (le_of_eq hnat) hsep hβ
/-! ### The one-conjugate-pair case

With all the pieces in place the proof follows `PLAN-degree7-s1.md` Steps 1-7: build a
P-constructible cone point `P₀`, certify a sign change of the stereographic cubic, round the
witnesses to rational directions, solve the resulting sextic, and feed the recovered
Tschirnhaus polynomial to the tail `root_Pconstructible_of_tschirnhaus`. -/

set_option maxHeartbeats 1000000 in
-- the assembly involves large `ring`/`nlinarith` goals in the non-degeneracy argument
-- Theorem: a real root `β` of a monic separable septic `q` with exactly one non-real
-- conjugate pair `{z, z̄}` is P-constructible.
theorem root_Pconstructible_of_one_conjugate_pair {q : ℝ[X]} (hmon : q.Monic)
    (hnat : q.natDegree = 7) (hsep : q.Separable) (hq : ∀ k, PConstructible (q.coeff k))
    {z : ℂ} (hz : (q.map (algebraMap ℝ ℂ)).eval z = 0) (hzim : z.im ≠ 0)
    (hone : ∀ w : ℂ, (q.map (algebraMap ℝ ℂ)).eval w = 0 → w.im ≠ 0 →
      w = z ∨ w = starRingEnd ℂ z)
    {β : ℝ} (hβ : q.eval β = 0) :
    PConstructible β := by
  classical
  -- Steps 1-2: a P-constructible point `P₀` on the cone.
  obtain ⟨P₀, hP₀P, hQ₀, hP₀ne⟩ :=
    exists_cone_point_Pconstructible q hmon hnat hsep hq hz hzim
  -- Step 3: a sign change of the stereographic cubic on the cone.
  obtain ⟨dplus, dminus, hdplus, hdminus⟩ :=
    exists_sign_change hmon hnat hsep hz hzim hone hQ₀ hP₀ne
  -- Step 4: rationalise the two witnesses.
  obtain ⟨rdplus, hrdplus⟩ := exists_rat_vec_pos 6 (continuous_Phi q P₀) (x := dplus) hdplus
  obtain ⟨rdminus, hrdminus⟩ := exists_rat_vec_pos 6 (continuous_Phi q P₀).neg
    (x := dminus) (by linarith : 0 < -p3vec q (Lcomb q (stereo (Gram q) P₀ dminus)))
  set dp : Fin 6 → ℝ := fun i => (rdplus i : ℝ) with hdp
  set dm : Fin 6 → ℝ := fun i => (rdminus i : ℝ) with hdm
  have hdpP : ∀ i, PConstructible (dp i) := fun i => rat_Pconstructible (rdplus i)
  have hdmP : ∀ i, PConstructible (dm i) := fun i => rat_Pconstructible (rdminus i)
  have hPhidp : 0 < p3vec q (Lcomb q (stereo (Gram q) P₀ dp)) := hrdplus
  have hPhidm : p3vec q (Lcomb q (stereo (Gram q) P₀ dm)) < 0 := by simpa using hrdminus
  -- Step 5: the sextic along the line `dp + m • (dm - dp)`.
  set δ : Fin 6 → ℝ := dm - dp with hδ
  have hδP : ∀ i, PConstructible (δ i) := by
    intro i; rw [hδ]; exact PConstructible.sub (hdmP i) (hdpP i)
  obtain ⟨Ψ, hΨc, hΨdeg, hΨeval⟩ := exists_sextic_along_line q hq hP₀P hdpP hδP
  have hΨ0 : 0 < Ψ.eval 0 := by
    rw [hΨeval 0]
    simpa using hPhidp
  have hdm_eq : dp + (1 : ℝ) • δ = dm := by
    rw [hδ]; simp only [one_smul]; abel
  have hΨ1 : Ψ.eval 1 < 0 := by
    rw [hΨeval 1, hdm_eq]
    exact hPhidm
  have hΨne : Ψ ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hΨ0; exact lt_irrefl _ hΨ0
  have hcontOn : ContinuousOn (fun m : ℝ => Ψ.eval m) (Set.Icc (0 : ℝ) 1) :=
    (Polynomial.continuous Ψ).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (Ψ.eval 1) (Ψ.eval 0) :=
    ⟨le_of_lt hΨ1, le_of_lt hΨ0⟩
  obtain ⟨mstar, hmstar_mem, hmstar_root⟩ :=
    (intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcontOn) hmem
  have hmstar_ne0 : mstar ≠ 0 := by
    intro h0; rw [h0] at hmstar_root; linarith [hΨ0]
  have hmstar_ne1 : mstar ≠ 1 := by
    intro h1; rw [h1] at hmstar_root; linarith [hΨ1]
  have hmstar_pos : 0 < mstar := lt_of_le_of_ne hmstar_mem.1 hmstar_ne0.symm
  have hmstar_lt1 : mstar < 1 := lt_of_le_of_ne hmstar_mem.2 hmstar_ne1
  have hmstarP : PConstructible mstar :=
    root_Pconstructible_le_six_coeffs hΨne hΨdeg hΨc hmstar_root
  set xstar : Fin 6 → ℝ := dp + mstar • δ with hxstar
  have hxstarP : ∀ i, PConstructible (xstar i) := by
    intro i
    simp only [hxstar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact PConstructible.add (hdpP i) (PConstructible.mul hmstarP (hδP i))
  set vstar : Fin 6 → ℝ := stereo (Gram q) P₀ xstar with hvstar
  have hvstarP : ∀ i, PConstructible (vstar i) := stereo_Pconstructible q hq hP₀P hxstarP
  have hQvstar : qform (Gram q) vstar = 0 := qform_stereo_eq_zero (Gram_symm q) hQ₀ xstar
  have hphistar0 : p3vec q (Lcomb q vstar) = 0 := by
    have h := hΨeval mstar
    rw [← hxstar, ← hvstar] at h
    exact h.symm.trans hmstar_root
  -- Step 6: non-degeneracy of `vstar`.
  have hnotpar : ¬ ∃ c : ℝ, xstar = c • P₀ := by
    rintro ⟨c, hc⟩
    set Phiδ : ℝ := p3vec q (Lcomb q (stereo (Gram q) P₀ δ)) with hPhiδ
    have hxstar_eq : dp + mstar • δ = c • P₀ := by rw [← hc, hxstar]
    have hdp_eq : dp = c • P₀ - mstar • δ := by rw [← hxstar_eq, add_sub_cancel_right]
    have hPsi_eq : ∀ m : ℝ, Ψ.eval m = (m - mstar) ^ 6 * Phiδ := by
      intro m
      rw [hΨeval m]
      have hx : dp + m • δ = c • P₀ + (m - mstar) • δ := by rw [hdp_eq]; module
      rw [hx, stereo_smul_add_smul (A := Gram q) (Gram_symm q) hQ₀ c (m - mstar) δ,
        Lcomb_smul, p3vec_smul, ← hPhiδ]
      ring
    have h0 : Ψ.eval 0 = mstar ^ 6 * Phiδ := by rw [hPsi_eq 0]; ring
    have h1 : Ψ.eval 1 = (1 - mstar) ^ 6 * Phiδ := hPsi_eq 1
    have hA : 0 < mstar ^ 6 := pow_pos hmstar_pos 6
    have hB : 0 < (1 - mstar) ^ 6 := pow_pos (by linarith) 6
    nlinarith [hΨ0, hΨ1, h0, h1, hA, hB]
  have hvstar_ne : vstar ≠ 0 := by
    intro hv
    have hsub : qform (Gram q) xstar • P₀
        - (2 * bilin (Gram q) P₀ xstar) • xstar = 0 := by
      rw [← hv, hvstar]; rfl
    by_cases hb : bilin (Gram q) P₀ xstar = 0
    · have hQx : qform (Gram q) xstar = 0 := by
        rw [hb] at hsub
        simp only [mul_zero, zero_smul, sub_zero] at hsub
        exact (smul_eq_zero.mp hsub).resolve_right hP₀ne
      have hb' : bilin (Gram q) xstar P₀ = 0 := by
        rw [← bilin_comm (Gram_symm q) P₀ xstar]; exact hb
      exact hnotpar
        (isotropic_plane_trivial hmon hnat hsep hz hzim hone xstar P₀ hQx hQ₀ hb' hP₀ne)
    · by_cases hQx : qform (Gram q) xstar = 0
      · have hx0 : xstar = 0 := by
          rw [hQx, zero_smul, zero_sub] at hsub
          rw [neg_eq_zero] at hsub
          exact (smul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero hb)
        exact hnotpar ⟨0, by rw [hx0, zero_smul]⟩
      · have hx : xstar
            = ((2 * bilin (Gram q) P₀ xstar)⁻¹ * qform (Gram q) xstar) • P₀ := by
          have hrel : qform (Gram q) xstar • P₀
              = (2 * bilin (Gram q) P₀ xstar) • xstar := sub_eq_zero.mp hsub
          have h2b : (2 * bilin (Gram q) P₀ xstar) ≠ 0 := mul_ne_zero two_ne_zero hb
          have h := congrArg (fun v : Fin 6 → ℝ =>
            ((2 * bilin (Gram q) P₀ xstar))⁻¹ • v) hrel
          rw [smul_smul, smul_smul, inv_mul_cancel₀ h2b, one_smul] at h
          exact h.symm
        exact hnotpar ⟨_, hx⟩
  -- Step 7: the Tschirnhaus polynomial and the tail.
  set φ : ℝ[X] := polyOfVec (Lcomb q vstar) with hφ
  have hLne : Lcomb q vstar ≠ 0 := fun h => hvstar_ne (Lcomb_injective q h)
  refine root_Pconstructible_of_tschirnhaus (φ := φ) hmon hnat hsep hq ?_ ?_ ?_ ?_ ?_ ?_ hβ
  · exact polyOfVec_coeff_Pconstructible _ (Lcomb_Pconstructible q hq hvstarP)
  · exact polyOfVec_natDegree_le _
  · rw [hφ]; exact polyOfVec_ne_zero hLne
  · rw [hφ, ← p1vec_eq_trace q (Lcomb q vstar)]; exact p1vec_Lcomb q vstar
  · rw [hφ, ← hermiteForm_eq_trace_sq q (Lcomb q vstar),
      ← qform_Hmat_eq_hermiteForm, qform_Hmat_Lcomb q vstar]
    exact hQvstar
  · rw [hφ]
    change p3vec q (Lcomb q vstar) = 0
    exact hphistar0

/-! ### The literal issue statement

Finally, drop the separability hypothesis by normalising to a monic septic and splitting on
whether a second conjugate pair exists (`root_Pconstructible_of_two_conjugate_pairs`), with
the non-separable branch handled by `root_Pconstructible_of_nonSeparable`. -/

-- Theorem: a real root `β` of any degree-7 polynomial `q` with P-constructible coefficients
-- and a non-real root `z` is P-constructible (the literal statement of issue #6).
theorem root_Pconstructible_of_nonreal_root {q : ℝ[X]} (hnat : q.natDegree = 7)
    (hq : ∀ k, PConstructible (q.coeff k)) {z : ℂ}
    (hz : (q.map (algebraMap ℝ ℂ)).eval z = 0) (hzim : z.im ≠ 0)
    {β : ℝ} (hβ : q.eval β = 0) : PConstructible β := by
  classical
  have hne : q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  set q₀ : ℝ[X] := C q.leadingCoeff⁻¹ * q with hq₀
  have hmon : q₀.Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hnat₀ : q₀.natDegree = 7 := by
    rw [hq₀, Polynomial.natDegree_C_mul (inv_ne_zero hlc), hnat]
  have hq₀c : ∀ k, PConstructible (q₀.coeff k) :=
    C_mul_coeff_Pconstructible (inv_Pconstructible (hq q.natDegree)) hq
  have hroot₀ : ∀ x : ℂ, (q.map (algebraMap ℝ ℂ)).eval x = 0 →
      (q₀.map (algebraMap ℝ ℂ)).eval x = 0 := by
    intro x hx
    simp [hq₀, Polynomial.map_mul, hx]
  have hz₀ : (q₀.map (algebraMap ℝ ℂ)).eval z = 0 := hroot₀ z hz
  have hβ₀ : q₀.eval β = 0 := by simp [hq₀, hβ]
  by_cases hsep : q₀.Separable
  · by_cases hsecond : ∃ w : ℂ, (q₀.map (algebraMap ℝ ℂ)).eval w = 0 ∧ w.im ≠ 0 ∧
        w ≠ z ∧ w ≠ starRingEnd ℂ z
    · obtain ⟨w, hw, hwim, hwz, hwz'⟩ := hsecond
      have hzw' : z ≠ starRingEnd ℂ w := by
        intro h
        exact hwz' (by
          have := congrArg (starRingEnd ℂ) h
          simpa using this.symm)
      exact root_Pconstructible_of_two_conjugate_pairs_monic hmon hnat₀ hq₀c hz₀ hzim
        hw hwim hwz.symm hzw' hβ₀
    · have hone : ∀ w : ℂ, (q₀.map (algebraMap ℝ ℂ)).eval w = 0 → w.im ≠ 0 →
          w = z ∨ w = starRingEnd ℂ z := by
        intro w hw hwim
        by_contra hc
        rcases not_or.mp hc with ⟨hwz, hwz'⟩
        exact hsecond ⟨w, hw, hwim, hwz, hwz'⟩
      exact root_Pconstructible_of_one_conjugate_pair hmon hnat₀ hsep hq₀c hz₀ hzim hone hβ₀
  · exact root_Pconstructible_of_nonSeparable hmon hq₀c (le_of_eq hnat₀) hsep hβ₀

end

end Pconstructible
