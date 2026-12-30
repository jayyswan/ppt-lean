import Pptc.Elliptic.ThirdKind.Incomplete
import Pptc.Elliptic.ThirdKind.AboveOne

namespace Pconstructible

theorem circ_speed_sq_alg {c k u : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hk0 : 0 < k) :
    let D := c + (1 - k ^ 2) ^ 2 / (4 * k ^ 2)
    let b := ((k + 1 / k) / 2) * ((1 / k - k) / 2) / D
    let a2 := c * (1 - c) / D ^ 2
    ((1 - k ^ 2 * u ^ 2) / (1 + k ^ 2 * u ^ 2) - b) ^ 2 + a2
      = k ^ 2 * (1 + u ^ 2) ^ 2 * (1 - c * (2 * u / (1 + u ^ 2)) ^ 2)
          / ((c + (1 - k ^ 2) ^ 2 / (4 * k ^ 2)) * (1 + k ^ 2 * u ^ 2) ^ 2) := by
  dsimp only
  have hkne : k ≠ 0 := ne_of_gt hk0
  have hDpos : 0 < c + (1 - k ^ 2) ^ 2 / (4 * k ^ 2) := by positivity
  have hDne : c + (1 - k ^ 2) ^ 2 / (4 * k ^ 2) ≠ 0 := ne_of_gt hDpos
  field_simp
  ring

theorem circ_ratio_alg {c k u : ℝ} (hk0 : 0 < k) :
    let q := (1 / k - k) / 2
    let p := (k + 1 / k) / 2
    let w := 1 + q ^ 2 * (2 * u / (1 + u ^ 2)) ^ 2
    (p - q * ((1 - u ^ 2) / (1 + u ^ 2))) / w
      = k * (1 + u ^ 2) / (1 + k ^ 2 * u ^ 2) := by
  dsimp only
  have hkne : k ≠ 0 := ne_of_gt hk0
  field_simp
  ring

theorem circ_pointwise_alg {c k u : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hk0 : 0 < k) :
    let D := c + (1 - k ^ 2) ^ 2 / (4 * k ^ 2)
    let p := (k + 1 / k) / 2
    let q := (1 / k - k) / 2
    let b := p * q / D
    let a := Real.sqrt (c * (1 - c)) / D
    let cosT := (1 - k ^ 2 * u ^ 2) / (1 + k ^ 2 * u ^ 2)
    let sinth := 2 * u / (1 + u ^ 2)
    let costh := (1 - u ^ 2) / (1 + u ^ 2)
    let Delta := Real.sqrt (1 - c * sinth ^ 2)
    let w := 1 + q ^ 2 * sinth ^ 2
    Real.sqrt ((cosT - b) ^ 2 + a ^ 2) * (k * (1 + u ^ 2) / (1 + k ^ 2 * u ^ 2))
      = Delta * (p - q * costh) ^ 2 / (Real.sqrt D * w ^ 2) := by
  dsimp only
  have hkne : k ≠ 0 := ne_of_gt hk0
  set D : ℝ := c + (1 - k ^ 2) ^ 2 / (4 * k ^ 2) with hDdef
  have hDpos : 0 < D := by rw [hDdef]; positivity
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hp2 : 0 < c * (1 - c) := mul_pos hc0 (by linarith)
  set p : ℝ := (k + 1 / k) / 2 with hpdef
  set q : ℝ := (1 / k - k) / 2 with hqdef
  set b : ℝ := p * q / D with hbdef
  set a : ℝ := Real.sqrt (c * (1 - c)) / D with hadef
  set cosT : ℝ := (1 - k ^ 2 * u ^ 2) / (1 + k ^ 2 * u ^ 2) with hCT
  set sinth : ℝ := 2 * u / (1 + u ^ 2) with hs
  set costh : ℝ := (1 - u ^ 2) / (1 + u ^ 2) with hc
  set Delta : ℝ := Real.sqrt (1 - c * sinth ^ 2) with hDel
  set w : ℝ := 1 + q ^ 2 * sinth ^ 2 with hw
  have ha2 : a ^ 2 = c * (1 - c) / D ^ 2 := by
    rw [hadef, div_pow, Real.sq_sqrt hp2.le]
  have hsin_le : sinth ^ 2 ≤ 1 := by
    rw [hs, div_pow, div_le_one (by positivity)]
    nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hDelta2 : Delta ^ 2 = 1 - c * sinth ^ 2 := by
    rw [hDel]
    exact Real.sq_sqrt (by nlinarith [hsin_le, hc0, hc1])
  have hDelta0 : 0 ≤ Delta := by rw [hDel]; positivity
  have hwpos : 0 < w := by rw [hw]; positivity
  have hspeed_sq : ((cosT - b) ^ 2 + a ^ 2)
      = k ^ 2 * (1 + u ^ 2) ^ 2 * Delta ^ 2 / (D * (1 + k ^ 2 * u ^ 2) ^ 2) := by
    have hb' : b = ((k + 1 / k) / 2) * ((1 / k - k) / 2) / D := by
      rw [hbdef, hpdef, hqdef]
    have h := circ_speed_sq_alg (c := c) (k := k) (u := u) hc0 hc1 hk0
    simp only [hDdef, hbdef, hpdef, hqdef, hCT, hs] at h
    rw [hDelta2, ha2, hb', hCT, hs]
    exact h
  have hspeed : Real.sqrt ((cosT - b) ^ 2 + a ^ 2)
      = k * (1 + u ^ 2) * Delta / (Real.sqrt D * (1 + k ^ 2 * u ^ 2)) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [hspeed_sq]
    field_simp
    rw [Real.sq_sqrt hDpos.le]
  have hratio := circ_ratio_alg (c := c) (k := k) (u := u) hk0
  simp only [hpdef, hqdef, hs, hc, hw] at hratio
  have hratio2 : (p - q * costh) ^ 2 / w ^ 2
      = (k * (1 + u ^ 2) / (1 + k ^ 2 * u ^ 2)) ^ 2 := by
    rw [← div_pow]
    exact congrArg (· ^ 2) hratio
  have hcalc : Delta * (p - q * costh) ^ 2 / (Real.sqrt D * w ^ 2)
      = k * (1 + u ^ 2) * Delta / (Real.sqrt D * (1 + k ^ 2 * u ^ 2))
          * (k * (1 + u ^ 2) / (1 + k ^ 2 * u ^ 2)) := by
    calc Delta * (p - q * costh) ^ 2 / (Real.sqrt D * w ^ 2)
        = Delta * ((p - q * costh) ^ 2 / w ^ 2) / Real.sqrt D := by
          field_simp
      _ = Delta * (k * (1 + u ^ 2) / (1 + k ^ 2 * u ^ 2)) ^ 2 / Real.sqrt D := by
            rw [hratio2]
      _ = k * (1 + u ^ 2) * Delta / (Real.sqrt D * (1 + k ^ 2 * u ^ 2))
            * (k * (1 + u ^ 2) / (1 + k ^ 2 * u ^ 2)) := by
            field_simp
  rw [hspeed]
  exact hcalc.symm

end Pconstructible
