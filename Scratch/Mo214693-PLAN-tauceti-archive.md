# MO 214693 Lean formalization plan

Date: 2026-12-25
Scope: the main disproof of MO 214693, i.e. Sections 1-10 of
`notes/imports/codex-2026-12/workspaces/2026-12-12_cont/outputs/trinomial-rounds.md`.
Sections 11-18 (separate parameter theorem / strict rounds consequences) are a
different project and are excluded here.

Formerly this development lived in `Pptc/Scratch/Mo214693.lean`; the file is now
at package-root `Scratch/Mo214693.lean`.

## Goal

Formalize `¬ IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots)` by proving
that the explicit root
`β = (1 + α)^(1/3)`, `α^9 = θ`, `θ^3 + 2θ - 1 = 0`, does not lie in `T =
IntermediateField.adjoin ℚ trinomialRoots`.

The witness polynomials are:

- `g(X) = X^3 + 2X - 1`
- `f(X) = g(X^9) = X^27 + 2X^9 - 1`
- `fb(X) = f(X^3 - 1) = (X^3 - 1)^27 + 2(X^3 - 1)^9 - 1`

The local obstruction is at 3: `[Q_3(β) : Q_3] = 81`, with `e = 27`, `f = 3`.

## Current status

Completed in `Scratch/Mo214693.lean` (Mathlib-only import, zero `sorry` at the
last build):

- `g_irreducible`
- `four_not_cube`, `f_eq_comp`, `fb_eq_comp`, `adjoin_add_one_eq`
- elementary proof that `θ` is not a cube in `ℚ(θ)` (`x9_sub_gen_irreducible`)
- norm computation `N(1 + α) = 4` and `x3sub1_sub_gen_irreducible`
- `f_irreducible`, `fb_irreducible`
- capstone `witness_tower`: monicity, irreducibility, and degrees 3, 27, 81

Out-of-band exact checks: `notes/algebraic/scripts/mo214693_witness_checks.gp`
and `_out.txt` (PARI/GP), plus `check_trinomial_rounds.py`.

Not yet formalized:

- Sections 1-5: local wild-inertia estimates and the local claim for trinomials over `Q_p`
- Section 6: the trinomial commutator statement for `P`, `V`, `R`
- Sections 7-8: radical character, affine splitting group, Frobenius lift, and radical criterion
- Section 9: the `Q_3(θ)` mod 9 calculation
- Section 10: finite group `W = C_3^9 ⋊ C_9`, monodromy image, local degree 81, and the global bridge to `T`

## Minimal TauCeti port inventory

All TauCeti paths below are relative to:

`C:\dev\tc-bench\ws\prepush0\code\TauCeti\`

### 1. Local-field valuation and finite-extension core

Needed for Sections 1-5 and 7-9.

- `NumberTheory/LocalField/NormalizedValuation.lean`
  - `normalizedValuation`, `normalizedValuationWithZero`, normalized absolute value
- `NumberTheory/LocalField/NatCastValuation.lean`
  - `normalizedValuation_natCast`, normalization `v(p) = 1`
- `NumberTheory/LocalField/AlgebraicExtension/Basic.lean`
- `NumberTheory/LocalField/AlgebraicExtension/IntermediateField.lean`
- `NumberTheory/LocalField/FiniteExtension/Basic.lean`
- `NumberTheory/LocalField/FiniteExtension/IntermediateField.lean`
- `NumberTheory/LocalField/RamificationIndex.lean`
- `NumberTheory/LocalField/InertiaDegree.lean`
  - `ramificationIndex`, `inertiaDegree`, `ramificationIndex_mul_inertiaDegree`
- Supporting pieces pulled in by those: `IntegerRing/Basic.lean`,
  `Uniformizer.lean`, `ResidueCorrespondence.lean`, `NormedField.lean`.

### 2. Unramified extensions, Frobenius, inertia, wild inertia

Needed for Sections 6-8.

- `NumberTheory/LocalField/Unramified/Basic.lean`
  - `IsUnramified`, equivalent `e = 1` and residue-field/étale forms
- `NumberTheory/LocalField/Unramified/Criterion.lean`
  - `isUnramified_of_adjoin_eq_top_of_isUnit_aeval_derivative` for `D = Q_3(θ)`
- `NumberTheory/LocalField/Unramified/Existence.lean`
  - `unramifiedExtension`, `finrank_unramifiedExtension`, prime-to-`p`
    roots-of-unity description and uniqueness
- `NumberTheory/LocalField/Unramified/Maximal.lean`
  - `maximalUnramifiedExtension`, Frobenius on the maximal unramified extension
- `NumberTheory/LocalField/Frobenius.lean`
  - arithmetic Frobenius on finite unramified extensions, compatibility, action
    on roots of unity and residue fields
- `NumberTheory/LocalField/Unramified/Inertia/Basic.lean`
  - `inertiaSubgroup`, `IsArithFrobeniusLift`, `exists_isArithFrobeniusLift`
- `NumberTheory/LocalField/Unramified/Inertia/Finite.lean`
  - `map_inertiaSubgroup_restrictNormalHom`,
    `exists_mem_inertiaSubgroup_restrictNormal_eq`
- `NumberTheory/LocalField/FiniteGalois.lean`
- `NumberTheory/LocalField/RamificationGroup.lean`
  - finite lower ramification groups, especially `G_0` and wild inertia `G_1`
- `NumberTheory/LocalField/WildInertia.lean`
  - `maximalTameExtension`
  - `wildInertiaSubgroup`
  - `mem_maximalTameExtension_of_pow_eq`
  - `mem_wildInertiaSubgroup_iff_pow_eq`
  - `wildInertiaSubgroup_le_inertiaSubgroup`
  - `isProP_wildInertiaSubgroup`
  - `le_wildInertiaSubgroup_of_isProP`
  - `map_wildInertiaSubgroup_restrictNormalHom`
  - `exists_mem_wildInertiaSubgroup_restrictNormal_eq`

### 3. Cyclotomic total ramification

Needed for Sections 7-8. Mathlib already has
`cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt`.

TauCeti supplies the local-field consequence:

- `NumberTheory/LocalField/Eisenstein/TotallyRamified.lean`
  - `isTotallyRamified_of_eisenstein_adjoin_eq_top`
- or `NumberTheory/LocalField/Eisenstein/PowerBasis.lean`
  - `ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top`,
    `inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top`

This is enough for `D(μ_3)/D` total tame and `Q_3(μ_{3^n})/Q_3` total
ramification.

### 4. Optional convenience only

- `NumberTheory/LocalField/RootsOfUnity/Cyclotomic.lean`
- `FieldTheory/Galois/AbsoluteGaloisGroup/Cyclotomic/Character.lean`
- `NumberTheory/LocalField/Padic.lean`

These can be avoided by defining `V` directly as the subgroup fixing all roots
of unity and using Mathlib cyclotomic/Eisenstein facts.

## Explicitly not needed for the main disproof

- `NumberTheory/LocalField/Kummer.lean`
- `FieldTheory/GaloisCohomology/Kummer.lean`
- `NumberTheory/LocalField/Unramified/Kummer.lean`
- `RootsOfUnity/Cyclotomic.lean` (if using the Eisenstein route)
- `Different/*`, `Discriminant/*`, `Norm/Basic.lean`, `Herbrand/*`,
  `DeepUnits/*`
- `ClassModule/*`, `Generation/*`, `GeneratorRank.lean`, `Cohomology.lean`
- `TamelyRamified/Galois.lean`, `TamelyRamified/Presentation.lean`, etc.

Sections 7-8 are Kummer-like in appearance, but only need the degree of
`X^p - a`, the affine group `F_p ⋊ F_p^×`, and the character `λ_a : P → μ_p`.
Full Kummer theory belongs to the excluded Sections 11-18 material.

## Bespoke Lean work not supplied by TauCeti

- Sections 1-5: valuation/discriminant estimates and the local wild-inertia bound.
- Section 6: define `P`, `V`, `R` inside `G_{Q_3}` and prove the trinomial
  commutator statement.
- Section 7: define `λ_a` using a chosen `p`-th root and prove the
  affine-group/cyclotomic-conjugation argument.
- Section 8: construct an arithmetic Frobenius lift `F` fixing all `3`-power
  roots of unity; this combines total ramification with linear disjointness from
  the unramified tower.
- Section 9: arithmetic in `D = Q_3(θ)`: define `l(a) = (a^26 - 1)/3`, prove
  additivity/cube-killing/Frobenius equivariance, and verify the mod 9
  congruences for `θ` and `1 + θ`.
- Section 10: finite group `W = C_3^9 ⋊ C_9`, the local degree 81 calculation,
  the monodromy image, the global definition of `T`, and the final proof
  `β ∉ T`.

## Practical implementation notes

- Do not vendor TauCeti modules wholesale. The transitive closure of
  `WildInertia.lean` is roughly 193 TauCeti modules / 44k lines, and
  `Unramified/Inertia/Basic.lean` is roughly 162 modules, mostly due to
  profinite pro-`p`/Sylow and unit-filtration support. Extract the needed
  declarations or specialized finite-level lemmas instead.
- A useful local Mathlib source copy is
  `C:\dev\tc-bench\ws\prepush0\mathlib`, commit
  `2cabef97b63d3275776b8b060d802de6a6fa1055`, which matches TauCeti's
  `lake-manifest.json` and uses Lean `v4.36.0-rc1`. It is a source checkout
  without compiled `Mathlib.olean` files.
- This `pptc` repository is on Lean `v4.33.0` / Mathlib `v4.33.0`. TauCeti
  targets Lean `v4.36.0-rc1` and a newer Mathlib containing
  `Mathlib.NumberTheory.Padics.LocalField` (`IsNonarchimedeanLocalField ℚ_[p]`),
  which is absent here. Choose between upgrading the toolchain/Mathlib or
  backporting the needed local-field instance and normalization lemmas.
- Keep the Mathlib-only witness file `Scratch/Mo214693.lean` compiling while
  developing the local-field port in separate Scratch files.

## Suggested next stages

1. Set up the local-field/toolchain layer (or a specialized `Q_3` development)
   and confirm a minimal `Scratch/Mo214693Local.lean` builds.
2. Formalize `D = Q_3(θ)` unramified cubic and total ramification of
   `D(μ_3)` and `Q_3(μ_{3^n})`.
3. Define wild inertia and establish the finite-level image statement needed for
   the translations in the affine splitting group.
4. Formalize Sections 1-5 and Section 6's `P`/`V`/`R` commutator theorem.
5. Formalize Sections 7-8, then the Section 9 congruence computation.
6. Formalize Section 10's group/action argument and connect `witness_tower` to
   `¬ IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots)`.
