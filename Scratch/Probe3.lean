import Mathlib

open scoped BigOperators

abbrev VF := ZMod 9 → ZMod 3

def shiftLM : Module.End (ZMod 3) VF where
  toFun f := fun i => f (i - 1)
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl

def sumLM : VF →ₗ[ZMod 3] ZMod 3 where
  toFun f := ∑ i : ZMod 9, f i
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

lemma sum_shift_apply (f : VF) : sumLM (shiftLM f) = sumLM f := by
  simp only [sumLM, shiftLM, LinearMap.coe_mk, AddHom.coe_mk]
  exact Equiv.sum_comp (Equiv.subRight (1 : ZMod 9)) f

lemma shiftLM_pow_apply (n : ℕ) (f : VF) (i : ZMod 9) :
    ((shiftLM ^ n) f) i = f (i - (n : ZMod 9)) := by
  induction n generalizing f i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    rw [ih (shiftLM f) i]
    simp only [shiftLM, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    push_cast
    ring

lemma shiftLM_pow_nine : shiftLM ^ 9 = 1 := by
  apply LinearMap.ext
  intro f
  funext i
  rw [shiftLM_pow_apply]
  have h9 : (9 : ZMod 9) = 0 := by decide
  rw [h9, sub_zero]

lemma end_charP : CharP (Module.End (ZMod 3) VF) 3 := by
  let φ : ZMod 3 →+* Module.End (ZMod 3) VF := algebraMap (ZMod 3) (Module.End (ZMod 3) VF)
  have hφ : Function.Injective φ := by
    intro a b hab
    have hv := congrArg (fun T : Module.End (ZMod 3) VF => T (fun _ : ZMod 9 => (1 : ZMod 3))) hab
    change a • (fun _ : ZMod 9 => (1 : ZMod 3)) = b • (fun _ : ZMod 9 => (1 : ZMod 3)) at hv
    have hv0 := congrFun hv (0 : ZMod 9)
    simpa using hv0
  exact charP_of_injective_ringHom hφ 3

lemma shiftLM_sub_one_pow_nine : (shiftLM - 1) ^ 9 = 0 := by
  letI : CharP (Module.End (ZMod 3) VF) 3 := end_charP
  have hcomm : Commute (shiftLM : Module.End (ZMod 3) VF) (1 : Module.End (ZMod 3) VF) :=
    Commute.one_right _
  have h := sub_pow_char_pow_of_commute (R := Module.End (ZMod 3) VF) (p := 3) (n := 2)
    (x := (shiftLM : Module.End (ZMod 3) VF)) (y := 1) hcomm
  norm_num at h
  rw [h, shiftLM_pow_nine]
  simp
