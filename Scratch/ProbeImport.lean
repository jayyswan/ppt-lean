import Mathlib

open scoped BigOperators

def Wact' (s : ZMod 9) (e : ZMod 9 → ZMod 3) : Equiv.Perm (ZMod 9 × ZMod 3) where
  toFun p := (p.1 + s, p.2 + e p.1)
  invFun p := (p.1 - s, p.2 - e (p.1 - s))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma Wact'_mul (s t : ZMod 9) (e f : ZMod 9 → ZMod 3) :
    Wact' s e * Wact' t f = Wact' (s + t) (fun i => f i + e (i + t)) := by
  ext p
  · simp [Wact', Equiv.Perm.mul_apply]
    ring
  · simp [Wact', Equiv.Perm.mul_apply]
    ring

lemma Wact'_inv (s : ZMod 9) (e : ZMod 9 → ZMod 3) :
    (Wact' s e)⁻¹ = Wact' (-s) (fun i => -e (i - s)) := by
  ext p
  · simp [Wact']
    ring
  · simp [Wact']
    ring

lemma Wact'_eq_iff (s t : ZMod 9) (e f : ZMod 9 → ZMod 3) :
    Wact' s e = Wact' t f ↔ s = t ∧ e = f := by
  constructor
  · intro h
    have h00 := congrArg (fun p => p (0, 0)) h
    simp only [Wact', Equiv.coe_fn_mk, Prod.mk.injEq, zero_add] at h00
    refine ⟨h00.1, ?_⟩
    funext i
    have hi := congrArg (fun p => p (i, 0)) h
    simp only [Wact', Equiv.coe_fn_mk, Prod.mk.injEq, zero_add] at hi
    exact hi.2
  · rintro ⟨rfl, rfl⟩; rfl

lemma Wact'_one : (1 : Equiv.Perm (ZMod 9 × ZMod 3)) = Wact' 0 0 := by
  ext p <;> simp [Wact']

lemma Wact'_pow_three (s : ZMod 9) (e : ZMod 9 → ZMod 3) :
    Wact' s e ^ 3 = Wact' (3 * s) (fun i => e i + e (i + s) + e (i + 2 * s)) := by
  rw [pow_succ, pow_succ, pow_one]
  rw [Wact'_mul, Wact'_mul]
  ext p
  · simp [Wact']
    ring
  · simp [Wact']
    ring_nf

-- chi formulas
lemma chi1_Wact' (s : ZMod 9) (e : ZMod 9 → ZMod 3) :
    ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) ((Wact' s e (0, 0)).1) =
    ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) s := by
  simp [Wact']

lemma chi2_Wact' (s : ZMod 9) (e : ZMod 9 → ZMod 3) :
    (∑ i : ZMod 9, (Wact' s e (i, 0)).2) = ∑ i : ZMod 9, e i := by
  simp [Wact']
