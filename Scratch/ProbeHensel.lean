import Mathlib

open Polynomial PadicInt

example : ∃ z : ℤ_[3], z ^ 2 = -59 := by
  let Fpoly : (ℤ_[3])[X] := X ^ 2 + C (59 : ℤ_[3])
  have hnorm : ‖Fpoly.aeval (1 : ℤ_[3])‖ < ‖Fpoly.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
    have hval : Fpoly.aeval (1 : ℤ_[3]) = (60 : ℤ_[3]) := by
      simp [Fpoly, Polynomial.aeval_def]
      norm_num
    have hder : Fpoly.derivative.aeval (1 : ℤ_[3]) = (2 : ℤ_[3]) := by
      simp [Fpoly, Polynomial.aeval_def]
      norm_num
    rw [hval, hder]
    have h60 : ‖(60 : ℤ_[3])‖ < 1 := by
      have h : ‖((60 : ℕ) : ℤ_[3])‖ < 1 := by
        rw [PadicInt.norm_natCast_lt_one_iff]
        norm_num
      simpa using h
    have h2 : ‖(2 : ℤ_[3])‖ = 1 := by
      have h : ‖((2 : ℕ) : ℤ_[3])‖ = 1 := by
        rw [PadicInt.norm_natCast_eq_one_iff]
        norm_num
      simpa using h
    rw [h2]
    simpa using h60
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := Fpoly) (a := (1 : ℤ_[3])) hnorm
  refine ⟨z, ?_⟩
  have hz2 : z ^ 2 + 59 = 0 := by
    simpa [Fpoly, Polynomial.aeval_def] using hz
  linear_combination hz2
