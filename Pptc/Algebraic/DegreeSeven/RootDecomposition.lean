import Pptc.Algebraic.DegreeSeven.HermiteForm
import Pptc.Algebraic.DegreeSeven.PowerSums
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

/-! # Pptc.Algebraic.DegreeSeven.RootDecomposition

The trace form written over the real roots and the one non-real pair.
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

/- ==================== root decomposition for one pair ==================== -/


open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-! ### F1. The root decomposition of a septic with one conjugate pair

For a monic separable real septic `q` whose only non-real roots are `z` and `z̄`, the
complex roots split as `z`, `z̄`, and the images of five distinct real roots.  The real
roots are collected as a `Multiset ℝ` by filtering the complex roots on `im = 0` and
reading off `.re`. -/

-- Theorem: under `hsep` and `hone`, the roots of `q` over `ℂ` are `z`, `z̄` and the five
-- real roots, which form a nodup `Multiset ℝ` of cardinality five.
theorem roots_eq_pair_add_real {q : ℝ[X]} (hmon : q.Monic) (hnat : q.natDegree = 7)
    (hsep : q.Separable) {z : ℂ} (hz : (q.map (algebraMap ℝ ℂ)).eval z = 0)
    (hzim : z.im ≠ 0)
    (hone : ∀ w : ℂ, (q.map (algebraMap ℝ ℂ)).eval w = 0 → w.im ≠ 0 →
      w = z ∨ w = starRingEnd ℂ z) :
    ∃ R : Multiset ℝ, R.Nodup ∧ R.card = 5 ∧
      (q.map (algebraMap ℝ ℂ)).roots
        = z ::ₘ starRingEnd ℂ z ::ₘ (R.map (algebraMap ℝ ℂ)) := by
  classical
  set qC : ℂ[X] := q.map (algebraMap ℝ ℂ) with hqC
  have hqCne : qC ≠ 0 := by rw [hqC]; exact (hmon.map _).ne_zero
  have hnodup : qC.roots.Nodup := by
    rw [hqC]; exact Polynomial.nodup_roots (hsep.map)
  have hcard : qC.roots.card = 7 := by
    rw [show qC.roots.card = qC.natDegree from
      (IsAlgClosed.splits qC).natDegree_eq_card_roots.symm]
    rw [hqC, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hnat]
  have hzmem : z ∈ qC.roots := by
    rw [hqC] at hz ⊢; exact (Polynomial.mem_roots hqCne).mpr hz
  have hzbar : starRingEnd ℂ z ∈ qC.roots := by
    refine (Polynomial.mem_roots hqCne).mpr ?_
    rw [Polynomial.IsRoot, hqC]
    rw [eval_map_conj q z, hz, map_zero]
  have hzbarim : (starRingEnd ℂ z).im ≠ 0 := by
    change -z.im ≠ 0
    exact neg_ne_zero.mpr hzim
  have hznez : z ≠ starRingEnd ℂ z := by
    intro h
    exact hzim (Complex.conj_eq_iff_im.mp h.symm)
  set nonR : Multiset ℂ := qC.roots.filter (fun w => w.im ≠ 0) with hnonR
  set realC : Multiset ℂ := qC.roots.filter (fun w => w.im = 0) with hrealC
  have hsplit : realC + nonR = qC.roots := by
    have h := Multiset.filter_add_not (p := fun w : ℂ => w.im = 0) qC.roots
    rw [hrealC, hnonR]
    simpa using h
  have hnonR_eq : nonR = z ::ₘ starRingEnd ℂ z ::ₘ (0 : Multiset ℂ) := by
    have hnonRnodup : nonR.Nodup := by
      rw [hnonR]; exact hnodup.filter _
    have hpairnodup : (z ::ₘ starRingEnd ℂ z ::ₘ (0 : Multiset ℂ)).Nodup := by
      simp [Multiset.nodup_cons, hznez]
    refine (Multiset.Nodup.ext hnonRnodup hpairnodup).mpr ?_
    intro w
    rw [hnonR]
    simp only [Multiset.mem_filter, Multiset.mem_cons, Multiset.notMem_zero, or_false]
    constructor
    · rintro ⟨hwr, hwim⟩
      have hroot : qC.eval w = 0 := (Polynomial.mem_roots hqCne).mp hwr
      exact hone w hroot hwim
    · rintro (h | h)
      · subst h; exact ⟨hzmem, hzim⟩
      · subst h; exact ⟨hzbar, hzbarim⟩
  set R : Multiset ℝ := realC.map (fun w => w.re) with hR
  have hRmap : R.map (algebraMap ℝ ℂ) = realC := by
    rw [hR, Multiset.map_map]
    nth_rewrite 2 [← Multiset.map_id realC]
    apply Multiset.map_congr rfl
    intro w hw
    have him : w.im = 0 := (Multiset.mem_filter.mp hw).2
    exact Complex.ext (by simp) (by simp [him])
  have hcardR : R.card = 5 := by
    have hnc : nonR.card = 2 := by rw [hnonR_eq]; simp
    have hsum : realC.card + nonR.card = qC.roots.card := by
      rw [← hsplit, Multiset.card_add]
    rw [hR, Multiset.card_map]
    omega
  have hRnodup : R.Nodup := by
    rw [hR]
    refine Multiset.Nodup.map_on ?_ (Multiset.Nodup.filter _ hnodup)
    intro a ha b hb hab
    have hai : a.im = 0 := (Multiset.mem_filter.mp ha).2
    have hbi : b.im = 0 := (Multiset.mem_filter.mp hb).2
    exact Complex.ext hab (by rw [hai, hbi])
  refine ⟨R, hRnodup, hcardR, ?_⟩
  rw [← hsplit, hnonR_eq, hRmap]
  rw [Multiset.add_cons, Multiset.add_cons, Multiset.add_zero]

end

end Pconstructible


/- ==================== the cubic certificate ==================== -/


open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-! ### The cubic certificate for the one-conjugate-pair septic

Given a monic separable real septic `q` with a single non-real conjugate pair `{z, z̄}` and a
prescribed complex value `c` with `c + c̄ = -1`, `c c̄ = 1`, we build a real polynomial `P` of
degree at most six whose values at `z`, `z̄` are `c`, `c̄`, which equals `1` at the chosen real
root `x` and vanishes at every other real root of `q`.  Because the non-real values sum to
`c^k + c̄^k` and the real ones contribute `1` for the root `x` and `0` elsewhere, the first
three trace power sums of `P(companion7 q)` are `0`, `0`, `3`.

The construction is the Lagrange base `L = (q'(x))⁻¹ · (q /ₘ (X - C x))`, normalised to `1`
at `x` and `0` at the other roots, corrected at `z` by `exists_poly_value_at_root`. -/

-- Theorem: for a monic separable septic `q` with one non-real conjugate pair `{z, z̄}` and a
-- complex `c` with `c + c̄ = -1`, `c c̄ = 1`, there is a real polynomial `P` of degree at most
-- six attaining `c`, `c̄` at `z`, `z̄`, equal to `1` at the real root `x`, vanishing at the
-- other real roots, and whose first three trace power sums at `companion7 q` are `0`, `0`, `3`.
theorem exists_lagrange_value {q : ℝ[X]} (hmon : q.Monic) (hnat : q.natDegree = 7)
    (hsep : q.Separable) {z : ℂ} (hz : (q.map (algebraMap ℝ ℂ)).eval z = 0)
    (hzim : z.im ≠ 0)
    (hone : ∀ w : ℂ, (q.map (algebraMap ℝ ℂ)).eval w = 0 → w.im ≠ 0 →
      w = z ∨ w = starRingEnd ℂ z)
    {x : ℝ} (hx : q.eval x = 0) (hxz : (x : ℂ) ≠ z) (hxz' : (x : ℂ) ≠ starRingEnd ℂ z)
    {c : ℂ} (hc1 : c + starRingEnd ℂ c = -1) (hc2 : c * starRingEnd ℂ c = 1) :
    ∃ X : ℝ[X], X.natDegree ≤ 6 ∧
      (X.map (algebraMap ℝ ℂ)).eval z = c ∧
      (X.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = starRingEnd ℂ c ∧
      X.eval x = 1 ∧
      (∀ r : ℝ, q.eval r = 0 → r ≠ x → X.eval r = 0) ∧
      Matrix.trace (aeval (companion7 q) X) = 0 ∧
      Matrix.trace ((aeval (companion7 q) X) ^ 2) = 0 ∧
      Matrix.trace ((aeval (companion7 q) X) ^ 3) = 3 := by
  classical
  have hqCne : (q.map (algebraMap ℝ ℂ)) ≠ 0 := (hmon.map (algebraMap ℝ ℂ)).ne_zero
  have hxrootC : (q.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ x) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
  have hxzC : (algebraMap ℝ ℂ x) ≠ z := by simpa using hxz
  have hxzC' : (algebraMap ℝ ℂ x) ≠ starRingEnd ℂ z := by simpa using hxz'
  -- Lagrange base at the real root `x`
  set m : ℝ[X] := Polynomial.X - C x with hm
  have hmmon : m.Monic := by rw [hm]; exact Polynomial.monic_X_sub_C x
  have hmdvd : m ∣ q := by
    rw [hm]
    exact (Polynomial.dvd_iff_isRoot).mpr hx
  have hmod : q %ₘ m = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hmmon).mpr hmdvd
  have hdiv : m * (q /ₘ m) = q := by
    have h := Polynomial.modByMonic_add_div q m
    rw [hmod, zero_add] at h
    exact h
  have hd : (q /ₘ m).eval x = q.derivative.eval x := by
    have h := congrArg (fun p : ℝ[X] => p.derivative.eval x) hdiv
    rw [Polynomial.derivative_mul, hm] at h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.derivative_X_sub_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, add_zero, one_mul] at h
    exact h
  have hdne : q.derivative.eval x ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero (x := x) (by simpa using hx)
    simpa using h
  set L : ℝ[X] := C ((q.derivative.eval x)⁻¹) * (q /ₘ m) with hL
  have hLdeg : L.natDegree ≤ 6 := by
    rw [hL]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_divByMonic q (Polynomial.monic_X_sub_C x),
      Polynomial.natDegree_X_sub_C, hnat]
  have hLx : L.eval x = 1 := by
    rw [hL, Polynomial.eval_mul, Polynomial.eval_C, hd, inv_mul_cancel₀ hdne]
  have hLother : ∀ r : ℝ, q.eval r = 0 → r ≠ x → L.eval r = 0 := by
    intro r hr hrx
    have hmr : m.eval r ≠ 0 := by
      rw [hm]
      simpa using sub_ne_zero.mpr hrx
    have hq0 : m.eval r * (q /ₘ m).eval r = 0 := by
      rw [← Polynomial.eval_mul, hdiv]
      exact hr
    have hdiv0 : (q /ₘ m).eval r = 0 := (mul_eq_zero.mp hq0).resolve_left hmr
    rw [hL, Polynomial.eval_mul, Polynomial.eval_C, hdiv0, mul_zero]
  -- correction at `z` via the Bring–Jerrard direction
  obtain ⟨A, hAdeg, hAz, hAzbar, hAother⟩ :=
    exists_poly_value_at_root q hmon hnat hsep hz hzim (c - (L.map (algebraMap ℝ ℂ)).eval z)
  set P : ℝ[X] := L + A with hP
  have hPdeg : P.natDegree ≤ 6 := by
    rw [hP]
    exact (Polynomial.natDegree_add_le L A).trans (max_le hLdeg hAdeg)
  have hPz : (P.map (algebraMap ℝ ℂ)).eval z = c := by
    rw [hP, Polynomial.map_add, Polynomial.eval_add, hAz]
    ring
  have hPzbar : (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = starRingEnd ℂ c := by
    rw [hP, Polynomial.map_add, Polynomial.eval_add, eval_map_conj L z, hAzbar, map_sub]
    ring
  have hPx : P.eval x = 1 := by
    have hAx : A.eval x = 0 := by
      have h := hAother (algebraMap ℝ ℂ x) hxrootC hxzC hxzC'
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at h
      exact (algebraMap ℝ ℂ).injective (by simpa using h)
    rw [hP, Polynomial.eval_add, hLx, hAx, add_zero]
  have hPother : ∀ r : ℝ, q.eval r = 0 → r ≠ x → P.eval r = 0 := by
    intro r hr hrx
    have hAr : A.eval r = 0 := by
      have hrC : (q.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ r) = 0 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]
      have hrz : (algebraMap ℝ ℂ r) ≠ z := fun h => hzim (by rw [← h]; simp)
      have hrz' : (algebraMap ℝ ℂ r) ≠ starRingEnd ℂ z := fun h => by
        have hc := congrArg Complex.im h
        simp at hc
        exact hzim (by linarith)
      have h := hAother (algebraMap ℝ ℂ r) hrC hrz hrz'
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at h
      exact (algebraMap ℝ ℂ).injective (by simpa using h)
    rw [hP, Polynomial.eval_add, hLother r hr hrx, hAr, add_zero]
  -- the root multiset decomposes into the conjugate pair and the real roots
  obtain ⟨R, hRnodup, _hRcard, hroots⟩ :=
    roots_eq_pair_add_real hmon hnat hsep hz hzim hone
  have hxmemC : (algebraMap ℝ ℂ x) ∈ (q.map (algebraMap ℝ ℂ)).roots :=
    (Polynomial.mem_roots hqCne).mpr hxrootC
  have hxmemC' : (algebraMap ℝ ℂ x) ∈ R.map (algebraMap ℝ ℂ) := by
    have h := hxmemC
    rw [hroots] at h
    simp only [Multiset.mem_cons] at h
    rcases h with h | h | h
    · exact absurd h hxzC
    · exact absurd h hxzC'
    · exact h
  have hxmem : x ∈ R := by
    rwa [Multiset.mem_map_of_injective (algebraMap ℝ ℂ).injective] at hxmemC'
  have hRroot : ∀ r ∈ R, q.eval r = 0 := by
    intro r hr
    have hmemR : (algebraMap ℝ ℂ r) ∈ R.map (algebraMap ℝ ℂ) :=
      (Multiset.mem_map_of_injective (algebraMap ℝ ℂ).injective).mpr hr
    have hmem : (algebraMap ℝ ℂ r) ∈ (q.map (algebraMap ℝ ℂ)).roots := by
      rw [hroots]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hmemR)
    have hroot := (Polynomial.mem_roots hqCne).mp hmem
    change (q.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ r) = 0 at hroot
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hroot
    exact (algebraMap ℝ ℂ).injective (by simpa using hroot)
  set S : Multiset ℝ := R.erase x with hS
  have hR_eq : R = x ::ₘ S := by
    rw [hS]
    exact (Multiset.cons_erase hxmem).symm
  have hS_mem : ∀ r ∈ S, r ∈ R.erase x := fun r hr => by rwa [hS] at hr
  have hS_root : ∀ r ∈ S, q.eval r = 0 := fun r hr =>
    hRroot r (hRnodup.mem_erase_iff.mp (hS_mem r hr)).2
  have hS_ne : ∀ r ∈ S, r ≠ x := fun r hr =>
    (hRnodup.mem_erase_iff.mp (hS_mem r hr)).1
  have hPeval : ∀ r ∈ S, P.eval r = 0 := fun r hr =>
    hPother r (hS_root r hr) (hS_ne r hr)
  -- power sum of `P` over the complex roots
  have hsum (k : ℕ) (hk : k ≠ 0) :
      ((q.map (algebraMap ℝ ℂ)).roots.map
        (fun w => ((P.map (algebraMap ℝ ℂ)).eval w) ^ k)).sum
        = c ^ k + (starRingEnd ℂ c) ^ k + 1 := by
    have hrest : ((R.map (algebraMap ℝ ℂ)).map
          (fun w => ((P.map (algebraMap ℝ ℂ)).eval w) ^ k)).sum = 1 := by
      rw [hR_eq, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons]
      have hhead : ((P.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ x)) ^ k = 1 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hPx]
        simp
      have htail : ((S.map (algebraMap ℝ ℂ)).map
            (fun w => ((P.map (algebraMap ℝ ℂ)).eval w) ^ k)).sum = 0 := by
        have hmap0 : (S.map (algebraMap ℝ ℂ)).map
              (fun w => ((P.map (algebraMap ℝ ℂ)).eval w) ^ k)
            = S.map (fun _ => (0 : ℂ)) := by
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl (fun r hr => by
            change ((P.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ r)) ^ k = (0 : ℂ)
            rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hPeval r hr]
            simp [zero_pow hk])
        rw [hmap0, Multiset.sum_map_zero]
      simp only [hhead, htail, add_zero]
    rw [hroots, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    simp only [hPz, hPzbar, hrest]
    ring
  have ht1 : Matrix.trace (aeval (companion7 q) P) = 0 := by
    have h := companion7_trace_pow_aeval q P hmon hnat hsep 1
    rw [hsum 1 (by norm_num)] at h
    rw [pow_one] at h
    refine (algebraMap ℝ ℂ).injective ?_
    rw [h, map_zero]
    linear_combination hc1
  have ht2 : Matrix.trace ((aeval (companion7 q) P) ^ 2) = 0 := by
    have h := companion7_trace_pow_aeval q P hmon hnat hsep 2
    rw [hsum 2 (by norm_num)] at h
    refine (algebraMap ℝ ℂ).injective ?_
    rw [h, map_zero]
    linear_combination (c + starRingEnd ℂ c - 1) * hc1 - 2 * hc2
  have ht3 : Matrix.trace ((aeval (companion7 q) P) ^ 3) = 3 := by
    have h := companion7_trace_pow_aeval q P hmon hnat hsep 3
    rw [hsum 3 (by norm_num)] at h
    have h3 : (algebraMap ℝ ℂ (3 : ℝ)) = (3 : ℂ) := by norm_num
    refine (algebraMap ℝ ℂ).injective ?_
    rw [h, h3]
    linear_combination ((c + starRingEnd ℂ c + 1) ^ 2
        - 3 * (c + starRingEnd ℂ c + 1) - 3 * (c * starRingEnd ℂ c - 1)) * hc1
      + 3 * hc2
  exact ⟨P, hPdeg, hPz, hPzbar, hPx, hPother, ht1, ht2, ht3⟩

end

end Pconstructible


/- ==================== no isotropic plane when s = 1 ==================== -/


open Polynomial Matrix

namespace Pconstructible

noncomputable section

/-! ### F5. There is no totally isotropic plane when `s = 1`

With a single conjugate pair `{z, z̄}`, the trace form `Q = qform (Gram q)` has no totally
isotropic plane: `Q x = Q y = B x y = 0` with `y ≠ 0` forces `x ∥ y`.

For `a b : ℝ` put `H = a F + b G`, where `F, G` are the degree-`≤ 6` polynomials of `x, y`.
The second power sum identity `companion7_trace_pow_aeval` and the root decomposition
`roots_eq_pair_add_real` give, over `ℂ`, that the sum of the squares of `H` over the roots
of `q` vanishes.  The conjugate pair contributes `2 Re (H(z)²)` and the other five roots are
real, so
`∑_r H(r)² + 2 Re (H(z)²) = 0`
for every `a, b`.  If `F(z), G(z)` are `ℝ`-dependent there is a nonzero `(a, b)` with
`H(z) = 0`, so the sum of squares vanishes termwise and `H`, of degree `≤ 6`, vanishes at the
seven distinct roots of `q`; hence `H = 0`.  Otherwise some `H` realises `H(z) = 1`, forcing the
sum of squares to be `-2 < 0`, a contradiction. -/

/-- `vecOf` is a left inverse of `polyOfVec`. -/
lemma vecOf_polyOfVec (v : Fin 7 → ℝ) : vecOf (polyOfVec v) = v := by
  funext i
  have hc : (polyOfVec v).coeff i.val = v i := by
    rw [polyOfVec, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Polynomial.coeff_monomial]
      split_ifs with h
      · exact absurd (Fin.ext h) hji
      · rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simpa [vecOf] using hc

/-- Evaluation of a mapped real polynomial at a real point. -/
lemma eval_map_ofReal (f : ℝ[X]) (r : ℝ) :
    (f.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ r) = ((f.eval r : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (f := algebraMap ℝ ℂ) (r := r) (p := f)

/-- Coercing a multiset sum of real values into `ℂ`. -/
lemma ofReal_multiset_sum (R : Multiset ℝ) (F : ℝ → ℝ) :
    (R.map (fun r => (F r : ℂ))).sum = (((R.map F).sum : ℝ) : ℂ) := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      push_cast
      ring

/-- The evaluation at `z` of `(C a * F + C b * G).map` is `a * F(z) + b * G(z)`. -/
private lemma eval_C_mul_add (F G : ℝ[X]) (z : ℂ) (a b : ℝ) :
    (((C a * F + C b * G).map (algebraMap ℝ ℂ)).eval z)
      = (a : ℂ) * ((F.map (algebraMap ℝ ℂ)).eval z)
        + (b : ℂ) * ((G.map (algebraMap ℝ ℂ)).eval z) := by
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C]
  simp

/-- The real sum of squares identity attached to the trace power sum. -/
private theorem sum_sq_add_pair_re {q H : ℝ[X]} (hmon : q.Monic) (hnat : q.natDegree = 7)
    (hsep : q.Separable) {z : ℂ} {R : Multiset ℝ}
    (hroots : (q.map (algebraMap ℝ ℂ)).roots
      = z ::ₘ starRingEnd ℂ z ::ₘ (R.map (algebraMap ℝ ℂ)))
    (htrace : Matrix.trace ((aeval (companion7 q) H) ^ 2) = 0) :
    (R.map (fun r => (H.eval r) ^ 2)).sum
      + 2 * ((((H.map (algebraMap ℝ ℂ)).eval z) ^ 2).re) = 0 := by
  have htr := companion7_trace_pow_aeval q H hmon hnat hsep 2
  rw [htrace, map_zero] at htr
  have hsum : ((q.map (algebraMap ℝ ℂ)).roots.map
      (fun w => ((H.map (algebraMap ℝ ℂ)).eval w) ^ 2)).sum = 0 := htr.symm
  rw [hroots] at hsum
  simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
  set w : ℂ := (H.map (algebraMap ℝ ℂ)).eval z with hw
  set S : ℝ := (R.map (fun r => (H.eval r) ^ 2)).sum with hS
  have hzbar : ((H.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z)) ^ 2
      = starRingEnd ℂ (w ^ 2) := by
    rw [hw, eval_map_conj, map_pow]
  have hRmap : ((R.map (algebraMap ℝ ℂ)).map
      (fun w => ((H.map (algebraMap ℝ ℂ)).eval w) ^ 2)).sum = ((S : ℝ) : ℂ) := by
    rw [Multiset.map_map]
    have hcongr : R.map ((fun w => ((H.map (algebraMap ℝ ℂ)).eval w) ^ 2)
        ∘ algebraMap ℝ ℂ) = R.map (fun r => ((H.eval r) ^ 2 : ℂ)) := by
      apply Multiset.map_congr rfl
      intro r _
      simp only [Function.comp_apply]
      rw [eval_map_ofReal]
    rw [hcongr]
    have hfun : (fun r => ((H.eval r) ^ 2 : ℂ))
        = (fun r => (((H.eval r) ^ 2 : ℝ) : ℂ)) := by
      funext r
      push_cast
      ring
    rw [hfun, ofReal_multiset_sum, hS]
  rw [hzbar, hRmap] at hsum
  have hmain : (2 * (w ^ 2).re + S : ℝ) = 0 := by
    rw [← add_assoc, Complex.add_conj] at hsum
    exact_mod_cast hsum
  rw [hS]
  linarith

-- Theorem: a degree-`≤ 6` real polynomial vanishing at all complex roots of a separable
-- septic `q` is zero.
lemma eq_zero_of_vanishes_on_roots {q H : ℝ[X]} (hnat : q.natDegree = 7) (hsep : q.Separable)
    (hHdeg : H.natDegree ≤ 6)
    (h : ∀ w : ℂ, w ∈ (q.map (algebraMap ℝ ℂ)).roots →
      (H.map (algebraMap ℝ ℂ)).eval w = 0) : H = 0 := by
  have hnodup : (q.map (algebraMap ℝ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots (hsep.map)
  have hcardC : (q.map (algebraMap ℝ ℂ)).roots.card = 7 := by
    rw [show (q.map (algebraMap ℝ ℂ)).roots.card
        = (q.map (algebraMap ℝ ℂ)).natDegree from
      (IsAlgClosed.splits (q.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots.symm]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hnat]
  have hcardfin : Fintype.card ((q.map (algebraMap ℝ ℂ)).roots.toFinset) = 7 := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcardC]
  have hdegC : (H.map (algebraMap ℝ ℂ)).natDegree < 7 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    omega
  refine (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp ?_
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (H.map (algebraMap ℝ ℂ)) (ι := (q.map (algebraMap ℝ ℂ)).roots.toFinset)
    (f := Subtype.val) Subtype.val_injective ?_ ?_
  · intro w
    exact h (w : ℂ) (Multiset.mem_toFinset.mp w.2)
  · rw [hcardfin]; exact hdegC

-- Theorem: with a single conjugate pair the trace form on `{p1 = 0}` has no totally isotropic
-- plane: `Q x = Q y = B x y = 0` and `y ≠ 0` force `x` to be a scalar multiple of `y`.
theorem isotropic_plane_trivial {q : ℝ[X]} (hmon : q.Monic) (hnat : q.natDegree = 7)
    (hsep : q.Separable) {z : ℂ} (hz : (q.map (algebraMap ℝ ℂ)).eval z = 0)
    (hzim : z.im ≠ 0)
    (hone : ∀ w : ℂ, (q.map (algebraMap ℝ ℂ)).eval w = 0 → w.im ≠ 0 →
      w = z ∨ w = starRingEnd ℂ z) :
    ∀ x y : Fin 6 → ℝ, qform (Gram q) x = 0 → qform (Gram q) y = 0 →
      bilin (Gram q) x y = 0 → y ≠ 0 → ∃ c : ℝ, x = c • y := by
  intro x y hQx hQy hBxy hyne
  set F : ℝ[X] := polyOfVec (Lcomb q x) with hF
  set G : ℝ[X] := polyOfVec (Lcomb q y) with hG
  have hFdeg : F.natDegree ≤ 6 := by rw [hF]; exact polyOfVec_natDegree_le _
  have hGdeg : G.natDegree ≤ 6 := by rw [hG]; exact polyOfVec_natDegree_le _
  have hvecF : vecOf F = Lcomb q x := by rw [hF]; exact vecOf_polyOfVec _
  have hvecG : vecOf G = Lcomb q y := by rw [hG]; exact vecOf_polyOfVec _
  obtain ⟨R, _hRnodup, _hRcard, hroots⟩ :=
    roots_eq_pair_add_real hmon hnat hsep hz hzim hone
  have hpoly : ∀ a b : ℝ,
      C a * F + C b * G = polyOfVec (Lcomb q (a • x + b • y)) := by
    intro a b
    rw [← polyOfVec_smul_add hFdeg hGdeg, hvecF, hvecG, Lcomb_smul_add]
  have hHdeg : ∀ a b : ℝ, (C a * F + C b * G).natDegree ≤ 6 := by
    intro a b
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le a F) hFdeg
    · exact le_trans (Polynomial.natDegree_C_mul_le b G) hGdeg
  have key : ∀ a b : ℝ,
      (R.map (fun r => ((C a * F + C b * G).eval r) ^ 2)).sum
        + 2 * (((((C a * F + C b * G).map (algebraMap ℝ ℂ)).eval z) ^ 2).re) = 0 := by
    intro a b
    have hQab : qform (Gram q) (a • x + b • y) = 0 := by
      rw [qform_smul_add (Gram q) (Gram_symm q) a b x y, hQx, hQy, hBxy]
      ring
    have htrace : Matrix.trace ((aeval (companion7 q) (C a * F + C b * G)) ^ 2) = 0 := by
      calc Matrix.trace ((aeval (companion7 q) (C a * F + C b * G)) ^ 2)
          = Matrix.trace ((aeval (companion7 q)
              (polyOfVec (Lcomb q (a • x + b • y)))) ^ 2) := by rw [hpoly a b]
        _ = hermiteForm q (Lcomb q (a • x + b • y)) :=
              (hermiteForm_eq_trace_sq q _).symm
        _ = qform (Hmat q) (Lcomb q (a • x + b • y)) :=
              (qform_Hmat_eq_hermiteForm q _).symm
        _ = qform (Gram q) (a • x + b • y) := qform_Hmat_Lcomb q _
        _ = 0 := hQab
    exact sum_sq_add_pair_re hmon hnat hsep hroots htrace
  set u : ℂ := (F.map (algebraMap ℝ ℂ)).eval z with hu
  set v : ℂ := (G.map (algebraMap ℝ ℂ)).eval z with hv
  set D : ℝ := u.re * v.im - u.im * v.re with hD
  by_cases hD0 : D = 0
  · -- dependent case: a nonzero `(a, b)` with `a u + b v = 0`
    have hex : ∃ a b : ℝ, (a, b) ≠ (0, 0) ∧ (a : ℂ) * u + (b : ℂ) * v = 0 := by
      by_cases hu0 : u = 0
      · exact ⟨1, 0, by simp, by simp [hu0]⟩
      · refine ⟨u.re * v.re + u.im * v.im, -(u.re ^ 2 + u.im ^ 2), ?_, ?_⟩
        · intro h
          have hB : -(u.re ^ 2 + u.im ^ 2) = 0 := by
            have := congrArg Prod.snd h
            simpa using this
          have hsum0 : u.re ^ 2 + u.im ^ 2 = 0 := by linarith
          have hre : u.re = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
          have him : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
          exact hu0 (Complex.ext hre him)
        · have hd : u.re * v.im = u.im * v.re := by
            have := hD0; rw [hD] at this; linarith
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.zero_re]
            ring_nf
            linear_combination (u.im) * hd
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.zero_im]
            ring_nf
            linear_combination (-u.re) * hd
    obtain ⟨a, b, habne, huv0⟩ := hex
    have hHz : (((C a * F + C b * G).map (algebraMap ℝ ℂ)).eval z) = 0 := by
      rw [eval_C_mul_add, ← hu, ← hv]
      exact huv0
    have hkey := key a b
    rw [hHz] at hkey
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), Complex.zero_re, mul_zero, add_zero]
      at hkey
    have hpoint : ∀ r ∈ R, (C a * F + C b * G).eval r = 0 := by
      have hnn : ∀ s ∈ R.map (fun r => ((C a * F + C b * G).eval r) ^ 2), (0 : ℝ) ≤ s := by
        intro s hs
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hs
        exact sq_nonneg _
      have hall := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hnn hkey
      intro r hr
      exact sq_eq_zero_iff.mp (hall _ (Multiset.mem_map_of_mem _ hr))
    have hrootzero : ∀ w : ℂ, w ∈ (q.map (algebraMap ℝ ℂ)).roots →
        ((C a * F + C b * G).map (algebraMap ℝ ℂ)).eval w = 0 := by
      intro w hw
      rw [hroots] at hw
      rcases Multiset.mem_cons.mp hw with hwz | hw
      · subst hwz; exact hHz
      · rcases Multiset.mem_cons.mp hw with hwz | hw
        · subst hwz
          rw [eval_map_conj, hHz, map_zero]
        · obtain ⟨r, hr, hrw⟩ := Multiset.mem_map.mp hw
          rw [← hrw, eval_map_ofReal, hpoint r hr]
          simp
    have hH0 : C a * F + C b * G = 0 :=
      eq_zero_of_vanishes_on_roots hnat hsep (hHdeg a b) hrootzero
    have hL0 : Lcomb q (a • x + b • y) = 0 := by
      rw [hpoly a b] at hH0
      by_contra hne
      exact polyOfVec_ne_zero hne hH0
    have hab0 : a • x + b • y = 0 := Lcomb_injective q hL0
    have ha0 : a ≠ 0 := by
      intro ha
      rw [ha, zero_smul, zero_add] at hab0
      rcases smul_eq_zero.mp hab0 with hb | hy
      · exact habne (Prod.ext ha hb)
      · exact hyne hy
    refine ⟨-(b / a), ?_⟩
    have h1 : a • x = -(b • y) := eq_neg_of_add_eq_zero_left hab0
    calc x = a⁻¹ • (a • x) := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
      _ = a⁻¹ • (-(b • y)) := by rw [h1]
      _ = (-(b / a)) • y := by
          rw [smul_neg, smul_smul, div_eq_mul_inv, neg_smul, mul_comm b a⁻¹]
  · -- independent case: some `(a, b)` realises `H(z) = 1`
    have hvnd : ((v.im / D : ℝ) : ℂ) * u + ((-u.im / D : ℝ) : ℂ) * v = 1 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re]
        field_simp [hD0]
        rw [hD]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im]
        field_simp [hD0]; ring
    have hHz : (((C (v.im / D) * F + C (-u.im / D) * G).map
        (algebraMap ℝ ℂ)).eval z) = 1 := by
      rw [eval_C_mul_add, ← hu, ← hv]
      exact hvnd
    have hkey := key (v.im / D) (-u.im / D)
    rw [hHz] at hkey
    simp only [one_pow, Complex.one_re, mul_one] at hkey
    have hnn : 0 ≤ (R.map (fun r => ((C (v.im / D) * F + C (-u.im / D) * G).eval r) ^ 2)).sum :=
      Multiset.sum_nonneg (fun s hs => by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hs
        exact sq_nonneg _)
    linarith

end

end Pconstructible
