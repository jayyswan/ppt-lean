# HANDOFF: solvable Galois tower lemma

Target file: `Pptc/Solvable/Galois.lean` (append only; existing
`exists_maximal_normal_prime_quotient` untouched).
Status: **DONE** (compiles, no `sorry`, LSP diagnostics clean apart from pre-existing style warnings).

## Theorems added

```lean
theorem Pconstructible.le_solvableByRad_of_solvable_tower
    {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    (hK : ∀ x : K, algebraMap K ℂ x ∈ solvableByRad ℚ ℂ)
    (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsGalois K L]
    (hsolv : Group.IsSolvable Gal(L/K))
    (m : ℕ) (hcard : Nat.card Gal(L/K) ∣ m)
    (hmu : ∀ p, p.Prime → p ∣ m → (primitiveRoots p K).Nonempty) :
    ∀ x : L, (x : ℂ) ∈ solvableByRad ℚ ℂ

theorem Pconstructible.le_solvableByRad_of_solvable
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (hsolv : Group.IsSolvable Gal(E/ℚ))
    (m : ℕ) (hcard : Nat.card Gal(E/ℚ) ∣ m)
    (hmu : ∀ p, p.Prime → p ∣ m → (primitiveRoots p ℚ).Nonempty) :
    ∀ x : E, (x : ℂ) ∈ solvableByRad ℚ ℂ
```

Plus private helper `Pconstructible.solvable_tower_aux` (strong induction on
`Nat.card Gal(L/K)`).

## Proof structure (as implemented)

`solvable_tower_aux n` : `∀ K L, Nat.card Gal(L/K) = n → solvable → K ⊆ S → roots of unity →
∀ x : L, x ∈ S`, by `Nat.strong_induction_on n`:

* `Gal(L/K)` trivial ⟹ `fixedField ⊥ = ⊤ = fixedField ⊤ = ⊥` (`IsGalois.fixedField_top`), so
  `L = K` and `hK` finishes.
* otherwise `exists_maximal_normal_prime_quotient` gives `N ◁ Gal(L/K)`, `N < ⊤`,
  `p := Nat.card (Gal(L/K) ⧸ N)` prime. Let `F := fixedField N`.
  * `IsGalois K ↥F` and `Gal(F/K) ≃* Gal(L/K) ⧸ N` via `IsGalois.of_fixedField_normal_subgroup`
    and `IsGalois.normalAutEquivQuotient` (both available since `N` is normal in the *whole*
    group — this is why the induction descends the full Galois group rather than an
    arbitrary subgroup, avoiding `subgroupOf`/base-change friction entirely).
  * `IsCyclic Gal(F/K)` from `isCyclic_of_prime_card`.
  * Kummer `exists_root_adjoin_eq_top_of_isCyclic`: `β : F` with `β ^ finrank K F ∈ K`,
    `K⟮β⟯ = ⊤`, `finrank K F = p`.
  * `β ∈ S` by `solvableByRad.rad_mem` (root closure), and `F ⊆ S` because
    `K⟮β⟯ = ⊤` and the preimage of `S` in `F` is an intermediate field (`IntermediateField`
    literal + `IntermediateField.adjoin_simple_le_iff`).
  * recurse with base `↥F`: `Gal(L/↥F) ≃* ↥N` (`IntermediateField.subgroupEquivAlgEquiv`),
    `Nat.card N < n` via `Subgroup.index_mul_card` + `Subgroup.one_lt_index_of_ne_top`;
    roots of unity transported along `algebraMap K ↥F` with
    `IsPrimitiveRoot.map_of_injective`.

## Notes / caveats

* Universe restriction: `K` in `le_solvableByRad_of_solvable_tower` is `Type` (universe 0)
  rather than `Type*`. Reason: the induction's base field changes to `↥F`, a *subtype* of the
  top field, so base and top must live in the same universe; since the ambient field is `ℂ`
  (`Type 0`), every subfield of `ℂ` is `Type 0` anyway. No mathematical content is lost.
* Axiom check (`#print axioms`): both theorems depend only on
  `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.
* Rest of `Pptc/Solvable/Galois.lean` untouched; no other Lean file edited; nothing committed.

## Next step for the main theorem

Combine with `Pptc.Solvable.Roots.mem_PComplex_of_mem_solvableByRad` and a solvable
`E/ℚ` (or `L/K` with `K ⊆ solvableByRad ℚ ℂ`) to get `E ⊆ solvableByRad ℚ ℂ`, i.e.
solvable Galois group ⟹ solvable by radicals over `ℂ`. Need only supply
`hmu : ∀ p prime, p ∣ Nat.card Gal(E/ℚ) → (primitiveRoots p ℚ).Nonempty`
(e.g. from `Complex.isPrimitiveRoot_exp` / roots of unity in `ℚ` via `ℂ`).
