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

lemma cubic_mod3_monic :
    (X ^ 3 + C (2 : ZMod 3) * X - C 1 : (ZMod 3)[X]).Monic := by
  rw [show X ^ 3 + C (2 : ZMod 3) * X - C 1 = X ^ 3 + (C 2 * X - C 1) by ring]
  apply monic_X_pow_add
  compute_degree!

lemma theta_linear_independent {F : Type*} [Field F] [Algebra (ZMod 3) F]
    {θ : F} (hθ : θ ^ 3 + 2 * θ - 1 = 0) :
    ∀ a b c : ZMod 3,
      algebraMap (ZMod 3) F a + algebraMap (ZMod 3) F b * θ +
        algebraMap (ZMod 3) F c * θ ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c hrel
  let P : (ZMod 3)[X] := X ^ 3 + C (2 : ZMod 3) * X - C 1
  have hProot : Polynomial.aeval θ P = 0 := by
    simpa [P, map_ofNat] using hθ
  have hmin : minpoly (ZMod 3) θ = P :=
    (minpoly.eq_of_irreducible_of_monic cubic_mod3_irreducible hProot cubic_mod3_monic).symm
  let q : (ZMod 3)[X] := C a + C b * X + C c * X ^ 2
  have hqroot : Polynomial.aeval θ q = 0 := by
    simpa [q, map_add, map_mul, map_pow] using hrel
  have hdvd : minpoly (ZMod 3) θ ∣ q := minpoly.dvd (ZMod 3) θ hqroot
  have hdegP : P.natDegree = 3 := by
    dsimp [P]
    compute_degree!
  have hdegq : q.natDegree < 3 := by
    dsimp [q]
    compute_degree!
  have hq0 : q = 0 :=
    Polynomial.eq_zero_of_dvd_of_natDegree_lt (by simpa [hmin] using hdvd) (by rw [hdegP]; exact hdegq)
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun p => p.coeff 0) hq0
    simpa [q] using this
  · have := congrArg (fun p => p.coeff 1) hq0
    simpa [q] using this
  · have := congrArg (fun p => p.coeff 2) hq0
    simpa [q] using this

example {F : Type*} [Field F] [CharP F 3] {? : F} (h? : ? ^ 3 + 2 * ? - 1 = 0) : True := by
  trivial

