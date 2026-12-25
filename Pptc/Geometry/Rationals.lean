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

import Pptc.Defs
import Pptc.Tactic
import Pptc.Geometry.BoundingBox
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Pptc.Geometry.Rationals

Every rational number is P-constructible.

Also the numeral rule of the `pconstructible` tactic, and the Mathlib imports that the other
pieces of the former `Basic` rely on.
-/

namespace Pconstructible

-- Theorem: All natural numbers are P-constructible.
theorem nat_Pconstructible (n : ℕ) : PConstructible (n : ℝ) := by
  induction n with
  | zero =>
    -- 0 = 1 - 1
    convert PConstructible.sub PConstructible.base_one PConstructible.base_one
    simp
  | succ n ih =>
    -- n + 1 = (n : ℝ) + 1
    convert PConstructible.add ih PConstructible.base_one
    push_cast
    rfl

-- Theorem: All integers are P-constructible.
theorem int_Pconstructible (z : ℤ) : PConstructible (z : ℝ) := by
  cases z with
  | ofNat n =>
    exact nat_Pconstructible n
  | negSucc n =>
    have h1 : PConstructible ((n + 1 : ℕ) : ℝ) := nat_Pconstructible (n + 1)
    have h0 : PConstructible (0 : ℝ) := by
      convert PConstructible.sub PConstructible.base_one PConstructible.base_one
      simp
    -- z = 0 - (n + 1)
    convert PConstructible.sub h0 h1
    push_cast
    ring

-- Theorem: All rational numbers are P-constructible.
theorem rat_Pconstructible (q : ℚ) : PConstructible (q : ℝ) := by
  -- Use q.num and q.den directly instead of structural 'cases q' to
  -- match Mathlib's cast definitions
  have h1 : PConstructible (q.num : ℝ) := int_Pconstructible q.num
  have h2 : PConstructible (q.den : ℝ) := nat_Pconstructible q.den
  convert PConstructible.div h1 h2
  exact Rat.cast_def q

-- Theorem: the graph of a rational polynomial of degree at most 6 is constructible, the
-- rational-coefficient case of `PConstructibleCurve.poly_graph`.
theorem PConstructibleCurve.poly_graph_rat (p : Polynomial ℚ) (hdeg : p.natDegree ≤ 6) :
    PConstructibleCurve {pt : ℝ × ℝ | pt.2 = Polynomial.aeval pt.1 p} := by
  have h := PConstructibleCurve.poly_graph (p.map (algebraMap ℚ ℝ))
    (fun n => by
      rw [Polynomial.coeff_map]
      exact rat_Pconstructible (p.coeff n))
    (Polynomial.natDegree_map_le.trans hdeg)
  simpa only [Polynomial.eval_map_algebraMap] using h

-- Theorem: the old three-stop text constructor, recovered from the general constructor at
-- the stored handle settings and spinner box size.
theorem PConstructibleCurve.text_of_wellFormed (T : TextBox) (hT : T.WellFormed) :
    PConstructibleCurve T.outline := by
  have hwP : PConstructible (T.w : ℝ) := rat_Pconstructible T.w
  have hhP : PConstructible (T.h : ℝ) := rat_Pconstructible T.h
  have hw_pos_q : (0 : ℚ) < T.w := by
    rw [TextBox.w]
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr hT.w_pos)
  have hh_pos_q : (0 : ℚ) < T.h := by
    rw [TextBox.h]
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr hT.h_pos)
  have hw_pos : (0 : ℝ) < (T.w : ℝ) := by exact_mod_cast hw_pos_q
  have hh_pos : (0 : ℝ) < (T.h : ℝ) := by exact_mod_cast hh_pos_q
  simpa only [TextBox.outline] using
    PConstructibleCurve.text T
      (T.warp.handleValues.1 : ℝ) (T.warp.handleValues.2 : ℝ)
      (T.w : ℝ) (T.h : ℝ)
      (rat_Pconstructible _) (rat_Pconstructible _) hwP hhP hw_pos hh_pos
      (TextWarp.handleValues_mem_handleRange hT.warp_ok) hT

-- Theorem: an explicit rational numeral is P-constructible. The value is taken as a
-- hypothesis rather than being the subject, so that `norm_num` can match a numeral such
-- as `3 / 8` against the cast of the corresponding `ℚ`.
theorem ratval_Pconstructible {x : ℝ} (q : ℚ) (h : (q : ℝ) = x) : PConstructible x :=
  h ▸ rat_Pconstructible q

open Lean Elab Tactic Meta in
/-- Leaf rule for the `pconstructible` tactic: close `PConstructible e` when `e` is a
numeric literal.

This has to be a tactic rule rather than an `apply` rule because `rat_Pconstructible`
concludes `PConstructible ((q : ℚ) : ℝ)`, and that `Rat.cast` does not unify with the
`OfNat.ofNat` that a literal like `(37 : ℝ)` elaborates to. Reading the literal off the
goal and handing `norm_num` the resulting equation sidesteps the mismatch.

Only natural-number literals need handling: `37 / 24` is an `HDiv` node that
`PConstructible.div` splits, and `-34` a `Neg.neg` node that `neg_Pconstructible`
peels, so both reach this rule already decomposed. -/
def numTac : TacticM Unit := do
  let tgt ← whnfR (← (← getMainGoal).getType)
  let some e := tgt.app1? ``PConstructible
    | throwError "pconstructible: not a PConstructible goal"
  let_expr OfNat.ofNat _ lit _ := e
    | throwError "pconstructible: {e} is not a numeral"
  let some n := lit.rawNatLit?
    | throwError "pconstructible: {lit} is not a raw literal"
  let q := Syntax.mkNumLit (toString n)
  evalTactic (← `(tactic| exact ratval_Pconstructible $q (by norm_num)))

attribute [aesop safe tactic (rule_sets := [Pconstructible])] numTac

-- Theorem: 0 is P-constructible.
theorem zero_Pconstructible : PConstructible (0 : ℝ) := by
  convert PConstructible.sub PConstructible.base_one PConstructible.base_one
  simp

-- Theorem: the negation of a P-constructible number is P-constructible.
@[pconstructible]
theorem neg_Pconstructible {x : ℝ} (hx : PConstructible x) : PConstructible (-x) := by
  simpa using PConstructible.sub zero_Pconstructible hx

-- Theorem: the reciprocal of a P-constructible number is P-constructible.
@[pconstructible]
theorem inv_Pconstructible {x : ℝ} (hx : PConstructible x) : PConstructible x⁻¹ := by
  simpa [one_div] using PConstructible.div PConstructible.base_one hx

-- Theorem: 2 is P-constructible.
theorem two_Pconstructible : PConstructible (2 : ℝ) := by
  convert PConstructible.add PConstructible.base_one PConstructible.base_one
  norm_num

-- Theorem: 3 is P-constructible.
theorem three_Pconstructible : PConstructible (3 : ℝ) := by
  convert PConstructible.add two_Pconstructible PConstructible.base_one
  norm_num

-- Theorem: 4 is P-constructible.
theorem four_Pconstructible : PConstructible (4 : ℝ) := by
  convert PConstructible.add three_Pconstructible PConstructible.base_one
  norm_num

end Pconstructible
