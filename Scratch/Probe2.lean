import Mathlib
#check @Equiv.Perm.mul_apply
#check @Equiv.Perm.mul_def
#check @Equiv.Perm.coe_mul
#check @Equiv.Perm.trans_apply
#check @Equiv.Perm.inv_apply_self
example (f g : Equiv.Perm (Fin 3)) (x : Fin 3) : (f * g) x = f (g x) := by rfl
example (f g : Equiv.Perm (Fin 3)) (x : Fin 3) : (f * g) x = g (f x) := by rfl
