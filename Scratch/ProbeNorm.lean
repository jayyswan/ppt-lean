import Mathlib

abbrev K3 : Type := AlgebraicClosure ℚ_[3]

example : ‖(2 : K3)‖ = 1 := by
  have h2q : ‖((2 : ℕ) : ℚ_[3])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    norm_num
  have hmap : (2 : K3) = algebraMap ℚ_[3] K3 (2 : ℚ_[3]) := by
    exact (map_ofNat (algebraMap ℚ_[3] K3) 2).symm
  calc
    ‖(2 : K3)‖ = ‖algebraMap ℚ_[3] K3 (2 : ℚ_[3])‖ := by rw [hmap]
    _ = ‖(2 : ℚ_[3])‖ := by
      change spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 (2 : ℚ_[3])) = _
      rw [spectralNorm_extends]
    _ = 1 := by simpa using h2q
