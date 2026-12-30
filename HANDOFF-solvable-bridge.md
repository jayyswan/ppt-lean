# HANDOFF: mem_solvableByRad_of_isSolvable_gal

Target: `Pptc/Solvable/AbelRuffini.lean`, theorem `Pconstructible.mem_solvableByRad_of_isSolvable_gal`

Goal (unchanged statement):
```lean
theorem mem_solvableByRad_of_isSolvable_gal {z : ℂ}
    (hz : IsAlgebraic ℚ z) (h : Group.IsSolvable (minpoly ℚ z).Gal) :
    z ∈ solvableByRad ℚ ℂ
```

Plan: restrict E to K₀ => L, galois + solvable quotient, then
`le_solvableByRad_of_solvable_tower` with m = d!; prime-divisibility via
finrank bound d * m.

## Log
- [start] created log.
- [plan] Caller's hprime plan is flawed: `N ≤ d*m` gives no divisibility.
  Fix: take `m := (d!)!` instead of `d!`. Then only need the *bound*
  `Nat.card Gal(L/K₀) ≤ d!`; for prime `p ∣ Nat.card` get `p ≤ d!` hence
  `p ∣ (d!)!` by `Nat.Prime.dvd_factorial`.
- [plan] Bound via permutation representation: Gal(L/K₀) ↪ Perm (roots of p in L),
  Nat.card (Perm X) = (Nat.card X)! = (natDegree p)! ≤ d!.
  Needs: `p.natDegree ≤ d = Nat.card p.Gal`.
- [plan] L := `IntermediateField.extendScalars hK₀E : IntermediateField K₀ ℂ`.
  Finite over K₀ via `Module.Finite.of_restrictScalars_finite ℚ K₀ L` (exists!).
  `IsGalois K₀ L` hoped by transporting `hE_galois` (carriers defeq).
