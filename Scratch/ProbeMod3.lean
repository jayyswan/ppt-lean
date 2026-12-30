import Mathlib

open Polynomial

lemma eval_cubic_mod3 (x : ZMod 3) :
    (X ^ 3 + C (2 : ZMod 3) * X - C 1 : (ZMod 3)[X]).eval x =
      x ^ 3 + 2 * x - 1 := by
  simp [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]

lemma cubic_mod3_irreducible :
    Irreducible (X ^ 3 + C (2 : ZMod 3) * X - C 1 : (ZMod 3)[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have h : (X ^ 3 + C (2 : ZMod 3) * X - C 1 : (ZMod 3)[X]).natDegree = 3 := by
      compute_degree!
    rw [h]
    norm_num
  · intro x hx
    rw [Polynomial.IsRoot.def, eval_cubic_mod3] at hx
    fin_cases x <;> exact absurd hx (by decide)
