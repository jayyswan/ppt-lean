import Mathlib

instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-!
# MO 214693 — proof skeleton for the lefttosolve disproof

Target (lefttosolve `mo-214693`, `OMA.S_mo_214693.main`):

    `IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots)`

We prove the NEGATION (`OMA.disproof`) along the argument of
`notes/imports/codex-2026-12/workspaces/2026-12-12_cont/outputs/trinomial-rounds.md`
(§§1–10).  Witness: `fb(X) = (X^3-1)^27 + 2 (X^3-1)^9 - 1`, irreducible of degree 81
(`Scratch/Mo214693.lean`, no sorry).

This file is the **blueprint**: every definition is complete, every lemma statement is
meant to be exactly what must be proved, and the sorried lemmas are the independent work
packages.  `disproof` and several glue lemmas are proved from them.  Scratch only
(`sorry` allowed here); when the packages are filled the file must be flattened into one
`proofs/mo-214693.lean` obeying the lefttosolve linter (no `attribute`, `notation`,
`macro`, `@[...]` other than `@[simp]`, no double-quote characters, no `#` commands).

## Strategy (all arithmetic happens in `K3 = Q̄_3`)

* `Tloc` = field generated over `ℚ` by all roots in `K3` of rational trinomials.  If the
  complex field `L` were algebraically closed, `fb` would have a root in `L`, which maps
  into `Tloc` (`transfer`).  `Tloc` is normal over `ℚ` and `fb` is irreducible, so **all**
  roots of `fb` lie in `Tloc` (`roots_mem_Tloc`).
* `R ≤ Gal(K3/Q_3)` is a subgroup of wild-inertia-like automorphisms (`InR`).
  §§1–6: for `σ, τ ∈ R` the cubes `σ^3, τ^3` COMMUTE on every trinomial root, hence on
  `Tloc` (`cubes_commute_on_Tloc`).
* §§7–10: for the witness, `R` acts on the 27 roots over `D = Q_3(θ)` through
  `W = C_3^9 ⋊ C_9` and the image is all of `W` (`image_eq_W`); in `W` there are `p, q`
  with `p^3 q^3 ≠ q^3 p^3` (`Wset_cubes_noncommute`, **proved here by `decide`**).
  Contradiction (`local_noncommute`).

Work packages (sorry) are tagged `[PKG-n]`; see the table at the end.
-/

namespace Mo214693Skel

open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField

/-! ## 0. Target data (copied from the upstream statement, made generic in the field) -/

/-- Roots in `K` of nonzero rational trinomials `A X^n + B X^m + C`, `m ≤ n`.
For `K = ℂ` this is exactly `OMA.S_mo_214693.trinomialRoots` (see `trinomialRoots_def`). -/
def TrinomialRoots (K : Type*) [Field K] [Algebra ℚ K] : Set K :=
  {z : K | ∃ (A B C : ℚ) (n m : ℕ), m ≤ n ∧
    (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B * Polynomial.X ^ m + Polynomial.C C
      : Polynomial ℚ) ≠ 0 ∧
    Polynomial.aeval z
      (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B * Polynomial.X ^ m + Polynomial.C C
        : Polynomial ℚ) = 0}

/-- Upstream definition, verbatim. -/
def trinomialRoots : Set ℂ :=
  {z : ℂ | ∃ (A B C : ℚ) (n m : ℕ), m ≤ n ∧
    (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B * Polynomial.X ^ m + Polynomial.C C
      : Polynomial ℚ) ≠ 0 ∧
    Polynomial.aeval z
      (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B * Polynomial.X ^ m + Polynomial.C C
        : Polynomial ℚ) = 0}

theorem trinomialRoots_def : trinomialRoots = TrinomialRoots ℂ := rfl

/-- The witness polynomial `f(X^3-1)` with `f = g(X^9)`, `g = X^3 + 2X - 1`. -/
noncomputable def fb : ℚ[X] := (X ^ 3 - 1) ^ 27 + 2 * (X ^ 3 - 1) ^ 9 - 1

/-- The cubic whose root is `θ`. -/
noncomputable def g : ℚ[X] := X ^ 3 + 2 * X - 1

/-- `α`'s polynomial: `g(X^9)`. -/
noncomputable def f : ℚ[X] := X ^ 27 + 2 * X ^ 9 - 1


lemma g_monic : g.Monic := by
  have h : (2 * X - 1 : ℚ[X]).degree < 3 := by
    compute_degree!
  have := monic_X_pow_add (p := (2 * X - 1 : ℚ[X])) (n := 3) h
  rw [show g = X ^ 3 + (2 * X - 1) by unfold g; ring]
  exact this

lemma f_monic : f.Monic := by
  have h : (2 * X ^ 9 - 1 : ℚ[X]).degree < 27 := by
    compute_degree!
  have := monic_X_pow_add (p := (2 * X ^ 9 - 1 : ℚ[X])) (n := 27) h
  rw [show f = X ^ 27 + (2 * X ^ 9 - 1) by unfold f; ring]
  exact this

/-- `f` really is `g` composed with `X^9`. -/
lemma f_eq_comp : f = g.comp (X ^ 9) := by
  unfold f g
  simp [Polynomial.comp]
  try ring

/-- `fb` really is `f` composed with `X^3 - 1`. -/
lemma fb_eq_comp : fb = f.comp (X ^ 3 - 1) := by
  unfold fb f
  simp [Polynomial.comp]
  try ring

/-- `g` is irreducible over `ℚ`: its reduction mod 3 is `X^3 + 2X - 1`, which has
no root because `x^3 = x` in `ZMod 3`; then Gauss. -/
theorem g_irreducible : Irreducible g := by
  have hmon : Monic (X ^ 3 + 2 * X - 1 : ℤ[X]) := by
    have h : (2 * X - 1 : ℤ[X]).degree < 3 := by
      compute_degree!
    have := monic_X_pow_add (p := (2 * X - 1 : ℤ[X])) (n := 3) h
    rw [show (X ^ 3 + 2 * X - 1 : ℤ[X]) = X ^ 3 + (2 * X - 1) by ring]
    exact this
  have hmap :
      (X ^ 3 + 2 * X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = X ^ 3 + 2 * X - 1 := by
    simp
  have hno : ∀ x : ZMod 3, x ^ 3 + 2 * x - 1 ≠ 0 := by decide
  have key : Irreducible ((X ^ 3 + 2 * X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))) := by
    rw [hmap]
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · have h3 : (X ^ 3 + 2 * X - 1 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
      rw [h3]
      exact Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩
    · intro x hx
      rw [IsRoot] at hx
      exact hno x (by simpa using hx)
  have hInt : Irreducible (X ^ 3 + 2 * X - 1 : ℤ[X]) :=
    Monic.irreducible_of_irreducible_map (f := (X ^ 3 + 2 * X - 1 : ℤ[X]))
      (φ := Int.castRingHom (ZMod 3)) hmon key
  have hrat := (Monic.irreducible_iff_irreducible_map_fraction_map (R := ℤ) (K := ℚ)
    (p := (X ^ 3 + 2 * X - 1 : ℤ[X])) hmon).mp hInt
  simpa [g] using hrat

/-- `4` is not a cube in `ℚ`; equivalently `X^3 - 4` is irreducible over `ℚ`
(Eisenstein at 2), so it has no rational root. -/
theorem four_not_cube : ∀ q : ℚ, q ^ 3 ≠ 4 := by
  have hnotint : ∀ y : ℤ, y ^ 3 ≠ 4 := by
    intro y hy
    have hcube : y.natAbs ^ 3 = 4 := by
      have h2 : (y ^ 3).natAbs = (4 : ℤ).natAbs := by rw [hy]
      rw [Int.natAbs_pow] at h2
      norm_num at h2 ⊢
      exact h2
    have hdvd : y.natAbs ∣ 4 := ⟨y.natAbs ^ 2, by rw [← hcube]; ring⟩
    have hle : y.natAbs ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have key : ∀ k : ℕ, k ≤ 4 → k ^ 3 ≠ 4 := by
      intro k hk
      interval_cases k <;> norm_num
    exact key y.natAbs hle hcube
  intro q hq
  have hqR : (q : ℝ) ^ 3 = ((4 : ℤ) : ℝ) := by
    have h : ((q : ℚ) : ℝ) ^ 3 = ((4 : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at h ⊢
    exact h
  have hv : ¬ ∃ y : ℤ, (q : ℝ) = y := by
    rintro ⟨y, hy⟩
    apply hnotint y
    have h : (y : ℝ) ^ 3 = ((4 : ℤ) : ℝ) := by rw [← hy]; exact hqR
    exact_mod_cast h
  have hirr : Irrational (q : ℝ) :=
    irrational_nrt_of_notint_nrt 3 4 hqR hv (by norm_num)
  exact hirr ⟨q, rfl⟩

/-- Capelli in prime degree 3: `X^3 - a` is irreducible as soon as `a` is not a cube. -/
theorem irreducible_cube_of_not_cube {K : Type*} [Field K] {a : K}
    (ha : ∀ b : K, b ^ 3 ≠ a) : Irreducible (X ^ 3 - C a) := by
  simpa using X_pow_sub_C_irreducible_of_prime (p := 3) (by norm_num) ha

/-- Cube expansion in the cubic relation `θ ^ 3 = 1 - 2 * θ`: the cube of
`u + v θ + w θ²` is again a combination of `1, θ, θ²`. -/
lemma cube_expansion {K : Type*} [Field K] [Algebra ℚ K] {θ : K}
    (hθ : θ ^ 3 + 2 * θ - 1 = 0) (u v w : ℚ) :
    (algebraMap ℚ K u + algebraMap ℚ K v * θ + algebraMap ℚ K w * θ ^ 2) ^ 3 =
      algebraMap ℚ K (u ^ 3 + 6 * u * v * w + v ^ 3 - 6 * v * w ^ 2 + w ^ 3) +
      algebraMap ℚ K (3 * u ^ 2 * v - 12 * u * v * w + 3 * u * w ^ 2 - 2 * v ^ 3
        + 3 * v ^ 2 * w + 12 * v * w ^ 2 - 4 * w ^ 3) * θ +
      algebraMap ℚ K (3 * u ^ 2 * w + 3 * u * v ^ 2 - 6 * u * w ^ 2 - 6 * v ^ 2 * w
        + 3 * v * w ^ 2 + 4 * w ^ 3) * θ ^ 2 := by
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat]
  have hQ : (algebraMap ℚ K u + algebraMap ℚ K v * θ + algebraMap ℚ K w * θ ^ 2) ^ 3 -
      (algebraMap ℚ K u ^ 3 + 6 * algebraMap ℚ K u * algebraMap ℚ K v * algebraMap ℚ K w
        + algebraMap ℚ K v ^ 3 - 6 * algebraMap ℚ K v * algebraMap ℚ K w ^ 2
        + algebraMap ℚ K w ^ 3
        + (3 * algebraMap ℚ K u ^ 2 * algebraMap ℚ K v
            - 12 * algebraMap ℚ K u * algebraMap ℚ K v * algebraMap ℚ K w
            + 3 * algebraMap ℚ K u * algebraMap ℚ K w ^ 2
            - 2 * algebraMap ℚ K v ^ 3
            + 3 * algebraMap ℚ K v ^ 2 * algebraMap ℚ K w
            + 12 * algebraMap ℚ K v * algebraMap ℚ K w ^ 2
            - 4 * algebraMap ℚ K w ^ 3) * θ
        + (3 * algebraMap ℚ K u ^ 2 * algebraMap ℚ K w
            + 3 * algebraMap ℚ K u * algebraMap ℚ K v ^ 2
            - 6 * algebraMap ℚ K u * algebraMap ℚ K w ^ 2
            - 6 * algebraMap ℚ K v ^ 2 * algebraMap ℚ K w
            + 3 * algebraMap ℚ K v * algebraMap ℚ K w ^ 2
            + 4 * algebraMap ℚ K w ^ 3) * θ ^ 2) =
      (θ ^ 3 + 2 * θ - 1) * (θ ^ 3 * algebraMap ℚ K w ^ 3
        + 3 * θ ^ 2 * algebraMap ℚ K v * algebraMap ℚ K w ^ 2
        + 3 * θ * algebraMap ℚ K u * algebraMap ℚ K w ^ 2
        + 3 * θ * algebraMap ℚ K v ^ 2 * algebraMap ℚ K w
        - 2 * θ * algebraMap ℚ K w ^ 3
        + 6 * algebraMap ℚ K u * algebraMap ℚ K v * algebraMap ℚ K w
        + algebraMap ℚ K v ^ 3 - 6 * algebraMap ℚ K v * algebraMap ℚ K w ^ 2
        + algebraMap ℚ K w ^ 3) := by ring
  rw [hθ, zero_mul] at hQ
  exact sub_eq_zero.mp hQ

/-- Over `𝔽₂ = ZMod 2` the homogenized system
`F0 = 0`, `F1 = W^3`, `F2 = 0` has only the trivial solution. -/
lemma zmod2_system (U V W2 W : ZMod 2)
    (h0 : U ^ 3 + 6 * U * V * W2 + V ^ 3 - 6 * V * W2 ^ 2 + W2 ^ 3 = 0)
    (h1 : 3 * U ^ 2 * V - 12 * U * V * W2 + 3 * U * W2 ^ 2 - 2 * V ^ 3
      + 3 * V ^ 2 * W2 + 12 * V * W2 ^ 2 - 4 * W2 ^ 3 = W ^ 3)
    (h2 : 3 * U ^ 2 * W2 + 3 * U * V ^ 2 - 6 * U * W2 ^ 2 - 6 * V ^ 2 * W2
      + 3 * V * W2 ^ 2 + 4 * W2 ^ 3 = 0) :
    U = 0 ∧ V = 0 ∧ W2 = 0 ∧ W = 0 := by
  revert U V W2 W
  decide

/-- Integer solutions of the homogenized system are all even (reduce mod 2). -/
lemma even_of_system (U V W2 W : ℤ)
    (h0 : U ^ 3 + 6 * U * V * W2 + V ^ 3 - 6 * V * W2 ^ 2 + W2 ^ 3 = 0)
    (h1 : 3 * U ^ 2 * V - 12 * U * V * W2 + 3 * U * W2 ^ 2 - 2 * V ^ 3
      + 3 * V ^ 2 * W2 + 12 * V * W2 ^ 2 - 4 * W2 ^ 3 = W ^ 3)
    (h2 : 3 * U ^ 2 * W2 + 3 * U * V ^ 2 - 6 * U * W2 ^ 2 - 6 * V ^ 2 * W2
      + 3 * V * W2 ^ 2 + 4 * W2 ^ 3 = 0) :
    (2 ∣ U) ∧ (2 ∣ V) ∧ (2 ∣ W2) ∧ (2 ∣ W) := by
  have hc := zmod2_system (U : ZMod 2) (V : ZMod 2) (W2 : ZMod 2) (W : ZMod 2)
    (by simpa using congrArg (Int.castRingHom (ZMod 2)) h0)
    (by simpa using congrArg (Int.castRingHom (ZMod 2)) h1)
    (by simpa using congrArg (Int.castRingHom (ZMod 2)) h2)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd U 2).mp hc.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd V 2).mp hc.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd W2 2).mp hc.2.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd W 2).mp hc.2.2.2⟩

/-- There is no nonzero integer solution of the homogenized system
`F0 = 0`, `F1 = W ^ 3`, `F2 = 0`: descent using `even_of_system`. -/
lemma no_int_system (U V W2 W : ℤ) (hW : W ≠ 0)
    (h0 : U ^ 3 + 6 * U * V * W2 + V ^ 3 - 6 * V * W2 ^ 2 + W2 ^ 3 = 0)
    (h1 : 3 * U ^ 2 * V - 12 * U * V * W2 + 3 * U * W2 ^ 2 - 2 * V ^ 3
      + 3 * V ^ 2 * W2 + 12 * V * W2 ^ 2 - 4 * W2 ^ 3 = W ^ 3)
    (h2 : 3 * U ^ 2 * W2 + 3 * U * V ^ 2 - 6 * U * W2 ^ 2 - 6 * V ^ 2 * W2
      + 3 * V * W2 ^ 2 + 4 * W2 ^ 3 = 0) : False := by
  suffices ∀ k : ℕ, ∀ U V W2 W : ℤ, W.natAbs = k → W ≠ 0 →
      U ^ 3 + 6 * U * V * W2 + V ^ 3 - 6 * V * W2 ^ 2 + W2 ^ 3 = 0 →
      3 * U ^ 2 * V - 12 * U * V * W2 + 3 * U * W2 ^ 2 - 2 * V ^ 3
        + 3 * V ^ 2 * W2 + 12 * V * W2 ^ 2 - 4 * W2 ^ 3 = W ^ 3 →
      3 * U ^ 2 * W2 + 3 * U * V ^ 2 - 6 * U * W2 ^ 2 - 6 * V ^ 2 * W2
        + 3 * V * W2 ^ 2 + 4 * W2 ^ 3 = 0 → False from
    this W.natAbs U V W2 W rfl hW h0 h1 h2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W2 W hk hW h0 h1 h2
    obtain ⟨hU, hV, hW2, hW'⟩ := even_of_system U V W2 W h0 h1 h2
    obtain ⟨U', hU'⟩ := hU
    obtain ⟨V', hV'⟩ := hV
    obtain ⟨W2', hW2'⟩ := hW2
    obtain ⟨W', hW'⟩ := hW'
    have hW'ne : W' ≠ 0 := by
      intro h0'
      apply hW
      rw [hW', h0']
      ring
    have h0' : U' ^ 3 + 6 * U' * V' * W2' + V' ^ 3 - 6 * V' * W2' ^ 2 + W2' ^ 3 = 0 := by
      have h8 : 8 * (U' ^ 3 + 6 * U' * V' * W2' + V' ^ 3 - 6 * V' * W2' ^ 2 + W2' ^ 3) = 0 := by
        rw [show 8 * (U' ^ 3 + 6 * U' * V' * W2' + V' ^ 3 - 6 * V' * W2' ^ 2 + W2' ^ 3) =
            (2 * U') ^ 3 + 6 * (2 * U') * (2 * V') * (2 * W2') + (2 * V') ^ 3
              - 6 * (2 * V') * (2 * W2') ^ 2 + (2 * W2') ^ 3 by ring,
          ← hU', ← hV', ← hW2']
        exact h0
      exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
    have h1' : 3 * U' ^ 2 * V' - 12 * U' * V' * W2' + 3 * U' * W2' ^ 2 - 2 * V' ^ 3
        + 3 * V' ^ 2 * W2' + 12 * V' * W2' ^ 2 - 4 * W2' ^ 3 = W' ^ 3 := by
      have h8 : 8 * ((3 * U' ^ 2 * V' - 12 * U' * V' * W2' + 3 * U' * W2' ^ 2 - 2 * V' ^ 3
          + 3 * V' ^ 2 * W2' + 12 * V' * W2' ^ 2 - 4 * W2' ^ 3) - W' ^ 3) = 0 := by
        rw [show 8 * ((3 * U' ^ 2 * V' - 12 * U' * V' * W2' + 3 * U' * W2' ^ 2 - 2 * V' ^ 3
              + 3 * V' ^ 2 * W2' + 12 * V' * W2' ^ 2 - 4 * W2' ^ 3) - W' ^ 3) =
            (3 * (2 * U') ^ 2 * (2 * V') - 12 * (2 * U') * (2 * V') * (2 * W2')
              + 3 * (2 * U') * (2 * W2') ^ 2 - 2 * (2 * V') ^ 3
              + 3 * (2 * V') ^ 2 * (2 * W2') + 12 * (2 * V') * (2 * W2') ^ 2
              - 4 * (2 * W2') ^ 3) - (2 * W') ^ 3 by ring,
          ← hU', ← hV', ← hW2', ← hW']
        exact sub_eq_zero.mpr h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left (by norm_num))
    have h2' : 3 * U' ^ 2 * W2' + 3 * U' * V' ^ 2 - 6 * U' * W2' ^ 2 - 6 * V' ^ 2 * W2'
        + 3 * V' * W2' ^ 2 + 4 * W2' ^ 3 = 0 := by
      have h8 : 8 * (3 * U' ^ 2 * W2' + 3 * U' * V' ^ 2 - 6 * U' * W2' ^ 2
          - 6 * V' ^ 2 * W2' + 3 * V' * W2' ^ 2 + 4 * W2' ^ 3) = 0 := by
        rw [show 8 * (3 * U' ^ 2 * W2' + 3 * U' * V' ^ 2 - 6 * U' * W2' ^ 2
              - 6 * V' ^ 2 * W2' + 3 * V' * W2' ^ 2 + 4 * W2' ^ 3) =
            (3 * (2 * U') ^ 2 * (2 * W2') + 3 * (2 * U') * (2 * V') ^ 2
              - 6 * (2 * U') * (2 * W2') ^ 2 - 6 * (2 * V') ^ 2 * (2 * W2')
              + 3 * (2 * V') * (2 * W2') ^ 2 + 4 * (2 * W2') ^ 3) by ring,
          ← hU', ← hV', ← hW2']
        exact h2
      exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
    have hk' : W'.natAbs < k := by
      rw [← hk, hW']
      have h2W : (2 * W').natAbs = 2 * W'.natAbs := by
        rw [Int.natAbs_mul]
        norm_num
      rw [h2W]
      have hpos : 0 < W'.natAbs := Int.natAbs_pos.mpr hW'ne
      omega
    exact ih W'.natAbs hk' U' V' W2' W' rfl hW'ne h0' h1' h2'

/-- Extract coefficients from `c0 + c1 θ + c2 θ² = θ` in a 3-dimensional
ℚ-algebra with basis `1, θ, θ²`. -/
lemma coeffs_eq {K : Type*} [Field K] [Algebra ℚ K] {θ : K}
    {B : Basis (Fin 3) ℚ K} (hB0 : B 0 = 1) (hB1 : B 1 = θ) (hB2 : B 2 = θ ^ 2)
    {c0 c1 c2 : ℚ}
    (h : algebraMap ℚ K c0 + algebraMap ℚ K c1 * θ + algebraMap ℚ K c2 * θ ^ 2 = θ) :
    c0 = 0 ∧ c1 = 1 ∧ c2 = 0 := by
  have hlin := Fintype.linearIndependent_iff.mp B.linearIndependent
  have hsum : ∑ i : Fin 3, (![c0, c1 - 1, c2] : Fin 3 → ℚ) i • B i = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hB0, hB1, hB2, Algebra.smul_def, mul_one,
      map_one, map_sub]
    linear_combination h
  have hz := hlin _ hsum
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  exact ⟨h0, by linarith, h2⟩

/-- **Input 1** — `θ` is not a cube in `ℚ(θ)`, in the exact form consumed by
`Polynomial.irreducible_comp` with `f = g`, `g = X^9`.

The paper's argument is the mod-2 residue one: `disc g = -59` is squarefree, so
`ℤ[θ] = O_K`; `2` has a prime `P` of residue degree 2, so `O_K/P ≅ 𝔽₄`, where
`θ` reduces to a primitive cube root of unity `ω` (root of `X^2 + X + 1`); but
`x ↦ x^3` on `𝔽₄` has image `{0,1}`, so `u^3 = θ` is impossible.

Formalized here without algebraic number theory, entirely inside `K = ℚ⟮x⟯`:
write `b = u + v θ + w θ²` in the power basis (`θ³ = 1 - 2θ`), expand
`b³ = c0 + c1 θ + c2 θ²` (`cube_expansion`), read off `c0 = 0`, `c1 = 1`,
`c2 = 0` (`coeffs_eq`), clear denominators to get integers `U, V, W2, W` with
`W ≠ 0` solving the homogenized system
`F0 = 0`, `F1 = W³`, `F2 = 0`; mod 2 (`zmod2_system`) all four are even, and
descent (`no_int_system`) gives a contradiction.

PARI: `idealprimedec(nf,2)` gives `(e,f) = (1,1)` and `(1,2)`;
`nffactor(nfinit(g), x^9 - y)` is a single factor of exponent 1. -/
theorem x9_sub_gen_irreducible :
    ∀ (E : Type) [Field E] [Algebra ℚ E] (x : E), minpoly ℚ x = g →
      Irreducible (X ^ 9 - C (AdjoinSimple.gen ℚ x) : ℚ⟮x⟯[X]) := by
  intro E _ _ x hx
  let _ : Algebra ℚ ↥ℚ⟮x⟯ := IntermediateField.algebra' (ℚ⟮x⟯)
  have hθroot : (AdjoinSimple.gen ℚ x) ^ 3 + 2 * AdjoinSimple.gen ℚ x - 1 = 0 := by
    have h := aeval_gen_minpoly (F := ℚ) x
    rw [hx] at h
    simp only [g, map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat] at h
    simpa using h
  have hnotcube : ∀ b : ℚ⟮x⟯, b ^ 3 ≠ AdjoinSimple.gen ℚ x := by
    intro b hb
    have hint : IsIntegral ℚ x :=
      minpoly.ne_zero_iff.mp (by rw [hx]; exact g_monic.ne_zero)
    have hdim : (adjoin.powerBasis hint).dim = 3 := by
      rw [adjoin.powerBasis_dim, hx]
      unfold g
      compute_degree!
    let B : Basis (Fin 3) ℚ ℚ⟮x⟯ := (adjoin.powerBasis hint).basis.reindex (finCongr hdim)
    have hB0 : B 0 = 1 := by
      simp [B, adjoin.powerBasis_gen]
    have hB1 : B 1 = AdjoinSimple.gen ℚ x := by
      simp [B, adjoin.powerBasis_gen]
    have hB2 : B 2 = (AdjoinSimple.gen ℚ x) ^ 2 := by
      simp [B, adjoin.powerBasis_gen]
    -- decomposition of `b` in the power basis
    have hdecomp : ∃ u v w : ℚ, b = algebraMap ℚ ℚ⟮x⟯ u +
        algebraMap ℚ ℚ⟮x⟯ v * AdjoinSimple.gen ℚ x +
        algebraMap ℚ ℚ⟮x⟯ w * (AdjoinSimple.gen ℚ x) ^ 2 := by
      have hsum := B.sum_repr b
      rw [Fin.sum_univ_three] at hsum
      refine ⟨B.repr b 0, B.repr b 1, B.repr b 2, ?_⟩
      refine hsum.symm.trans ?_
      rw [hB0, hB1, hB2]
      simp [Algebra.smul_def]
    obtain ⟨u, v, w, hbuvw⟩ := hdecomp
    -- cube and read off coefficients
    have hcb : algebraMap ℚ ℚ⟮x⟯ (u ^ 3 + 6 * u * v * w + v ^ 3 - 6 * v * w ^ 2 + w ^ 3) +
        algebraMap ℚ ℚ⟮x⟯ (3 * u ^ 2 * v - 12 * u * v * w + 3 * u * w ^ 2 - 2 * v ^ 3
          + 3 * v ^ 2 * w + 12 * v * w ^ 2 - 4 * w ^ 3) * AdjoinSimple.gen ℚ x +
        algebraMap ℚ ℚ⟮x⟯ (3 * u ^ 2 * w + 3 * u * v ^ 2 - 6 * u * w ^ 2 - 6 * v ^ 2 * w
          + 3 * v * w ^ 2 + 4 * w ^ 3) * (AdjoinSimple.gen ℚ x) ^ 2 =
        AdjoinSimple.gen ℚ x := by
      rw [← cube_expansion hθroot u v w, ← hbuvw, hb]
    obtain ⟨hc0, hc1, hc2⟩ := coeffs_eq hB0 hB1 hB2 hcb
    -- clear denominators
    obtain ⟨U, V, W2, W, hWpos, hu, hv, hw⟩ : ∃ (U V W2 : ℤ) (W : ℕ), 0 < W ∧
        (U : ℚ) = u * W ∧ (V : ℚ) = v * W ∧ (W2 : ℚ) = w * W := by
      refine ⟨u.num * (v.den * w.den), v.num * (w.den * u.den), w.num * (u.den * v.den),
        u.den * v.den * w.den, ?_, ?_, ?_, ?_⟩
      · positivity
      · push_cast
        rw [← Rat.mul_den_eq_num u]
        ring
      · push_cast
        rw [← Rat.mul_den_eq_num v]
        ring
      · push_cast
        rw [← Rat.mul_den_eq_num w]
        ring
    have hF0q : (U : ℚ) ^ 3 + 6 * (U : ℚ) * (V : ℚ) * (W2 : ℚ) + (V : ℚ) ^ 3
        - 6 * (V : ℚ) * (W2 : ℚ) ^ 2 + (W2 : ℚ) ^ 3 = 0 := by
      have hmul : (u ^ 3 + 6 * u * v * w + v ^ 3 - 6 * v * w ^ 2 + w ^ 3) *
          (W : ℚ) ^ 3 = 0 := by
        rw [hc0]; ring
      have hsub : (U : ℚ) ^ 3 + 6 * (U : ℚ) * (V : ℚ) * (W2 : ℚ) + (V : ℚ) ^ 3
          - 6 * (V : ℚ) * (W2 : ℚ) ^ 2 + (W2 : ℚ) ^ 3 =
          (u ^ 3 + 6 * u * v * w + v ^ 3 - 6 * v * w ^ 2 + w ^ 3) * (W : ℚ) ^ 3 := by
        rw [hu, hv, hw]; ring
      rw [hsub, hmul]
    have hF1q : 3 * (U : ℚ) ^ 2 * (V : ℚ) - 12 * (U : ℚ) * (V : ℚ) * (W2 : ℚ)
        + 3 * (U : ℚ) * (W2 : ℚ) ^ 2 - 2 * (V : ℚ) ^ 3
        + 3 * (V : ℚ) ^ 2 * (W2 : ℚ) + 12 * (V : ℚ) * (W2 : ℚ) ^ 2
        - 4 * (W2 : ℚ) ^ 3 = (W : ℚ) ^ 3 := by
      have hmul : (3 * u ^ 2 * v - 12 * u * v * w + 3 * u * w ^ 2 - 2 * v ^ 3
          + 3 * v ^ 2 * w + 12 * v * w ^ 2 - 4 * w ^ 3) * (W : ℚ) ^ 3 = (W : ℚ) ^ 3 := by
        rw [hc1]; ring
      have hsub : 3 * (U : ℚ) ^ 2 * (V : ℚ) - 12 * (U : ℚ) * (V : ℚ) * (W2 : ℚ)
          + 3 * (U : ℚ) * (W2 : ℚ) ^ 2 - 2 * (V : ℚ) ^ 3
          + 3 * (V : ℚ) ^ 2 * (W2 : ℚ) + 12 * (V : ℚ) * (W2 : ℚ) ^ 2
          - 4 * (W2 : ℚ) ^ 3 =
          (3 * u ^ 2 * v - 12 * u * v * w + 3 * u * w ^ 2 - 2 * v ^ 3
            + 3 * v ^ 2 * w + 12 * v * w ^ 2 - 4 * w ^ 3) * (W : ℚ) ^ 3 := by
        rw [hu, hv, hw]; ring
      rw [hsub, hmul]
    have hF2q : 3 * (U : ℚ) ^ 2 * (W2 : ℚ) + 3 * (U : ℚ) * (V : ℚ) ^ 2
        - 6 * (U : ℚ) * (W2 : ℚ) ^ 2 - 6 * (V : ℚ) ^ 2 * (W2 : ℚ)
        + 3 * (V : ℚ) * (W2 : ℚ) ^ 2 + 4 * (W2 : ℚ) ^ 3 = 0 := by
      have hmul : (3 * u ^ 2 * w + 3 * u * v ^ 2 - 6 * u * w ^ 2 - 6 * v ^ 2 * w
          + 3 * v * w ^ 2 + 4 * w ^ 3) * (W : ℚ) ^ 3 = 0 := by
        rw [hc2]; ring
      have hsub : 3 * (U : ℚ) ^ 2 * (W2 : ℚ) + 3 * (U : ℚ) * (V : ℚ) ^ 2
          - 6 * (U : ℚ) * (W2 : ℚ) ^ 2 - 6 * (V : ℚ) ^ 2 * (W2 : ℚ)
          + 3 * (V : ℚ) * (W2 : ℚ) ^ 2 + 4 * (W2 : ℚ) ^ 3 =
          (3 * u ^ 2 * w + 3 * u * v ^ 2 - 6 * u * w ^ 2 - 6 * v ^ 2 * w
            + 3 * v * w ^ 2 + 4 * w ^ 3) * (W : ℚ) ^ 3 := by
        rw [hu, hv, hw]; ring
      rw [hsub, hmul]
    have hF0 : U ^ 3 + 6 * U * V * W2 + V ^ 3 - 6 * V * W2 ^ 2 + W2 ^ 3 = 0 := by
      have hcast : ((U ^ 3 + 6 * U * V * W2 + V ^ 3 - 6 * V * W2 ^ 2 + W2 ^ 3 : ℤ) : ℚ) =
          ((0 : ℤ) : ℚ) := by
        push_cast
        simpa using hF0q
      exact_mod_cast hcast
    have hF1 : 3 * U ^ 2 * V - 12 * U * V * W2 + 3 * U * W2 ^ 2 - 2 * V ^ 3
        + 3 * V ^ 2 * W2 + 12 * V * W2 ^ 2 - 4 * W2 ^ 3 = (W : ℤ) ^ 3 := by
      have hcast : ((3 * U ^ 2 * V - 12 * U * V * W2 + 3 * U * W2 ^ 2 - 2 * V ^ 3
          + 3 * V ^ 2 * W2 + 12 * V * W2 ^ 2 - 4 * W2 ^ 3 : ℤ) : ℚ) =
          (((W : ℤ) ^ 3 : ℤ) : ℚ) := by
        push_cast
        simpa using hF1q
      exact_mod_cast hcast
    have hF2 : 3 * U ^ 2 * W2 + 3 * U * V ^ 2 - 6 * U * W2 ^ 2 - 6 * V ^ 2 * W2
        + 3 * V * W2 ^ 2 + 4 * W2 ^ 3 = 0 := by
      have hcast : ((3 * U ^ 2 * W2 + 3 * U * V ^ 2 - 6 * U * W2 ^ 2 - 6 * V ^ 2 * W2
          + 3 * V * W2 ^ 2 + 4 * W2 ^ 3 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
        push_cast
        simpa using hF2q
      exact_mod_cast hcast
    have hWZ : (W : ℤ) ≠ 0 := by
      have : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hWpos
      omega
    exact no_int_system U V W2 (W : ℤ) hWZ hF0 hF1 hF2
  have hcap := X_pow_sub_C_irreducible_of_prime_pow (p := 3) (n := 2) (K := ℚ⟮x⟯)
    (by norm_num) (by norm_num) hnotcube
  simpa using hcap

/-- `x` and `x + 1` generate the same intermediate field of `E`. -/
lemma adjoin_add_one_eq {E : Type} [Field E] [Algebra ℚ E] (x : E) :
    ℚ⟮x + 1⟯ = ℚ⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact IntermediateField.add_mem ℚ⟮x⟯ (subset_adjoin ℚ {x} (Set.mem_singleton x))
      (IntermediateField.one_mem ℚ⟮x⟯)
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    have h1 : x + 1 ∈ (ℚ⟮x + 1⟯ : Set E) :=
      subset_adjoin ℚ {x + 1} (Set.mem_singleton (x + 1))
    have hmem : (x + 1) - 1 ∈ (ℚ⟮x + 1⟯ : Set E) :=
      IntermediateField.sub_mem ℚ⟮x + 1⟯ h1 (IntermediateField.one_mem ℚ⟮x + 1⟯)
    rwa [show (x + 1) - 1 = x by ring] at hmem

/-- **Input 2** — `1 + α` is not a cube in `ℚ(α)`, in the exact form consumed by
`Polynomial.irreducible_comp` with `f = f`, `g = X^3 - 1`.

The norm argument works: if `b^3 = 1 + α` then `N(b)^3 = N(1+α) = 4`,
contradicting `four_not_cube`.

Norm computation (`N(1+x) = 4` when `minpoly ℚ x = f`): with `y = x + 1`,
`minpoly ℚ y = f(X - 1)` (`minpoly.add_algebraMap`) is monic of degree 27 with
constant term `f(-1) = -4`; `PowerBasis.norm_gen_eq_coeff_zero_minpoly` gives
`N(y) = (-1)^27 * (-4) = 4`.  Transport from `ℚ⟮x+1⟯` to `ℚ⟮x⟯` along the
algebra isomorphism `equivOfEq (adjoin x+1 = adjoin x)`, using
`Algebra.norm_eq_of_algEquiv`.

PARI: `nfeltnorm(nfinit(f), 1 + y) = 4`;
`nffactor(nfinit(f), x^3 - (1+y))` is irreducible. -/
theorem x3sub1_sub_gen_irreducible :
    ∀ (E : Type) [Field E] [Algebra ℚ E] (x : E), minpoly ℚ x = f →
      Irreducible (X ^ 3 - 1 - C (AdjoinSimple.gen ℚ x) : ℚ⟮x⟯[X]) := by
  intro E _ _ x hx
  have hpoly : (X ^ 3 - 1 - C (AdjoinSimple.gen ℚ x) : ℚ⟮x⟯[X])
      = X ^ 3 - C (1 + AdjoinSimple.gen ℚ x) := by
    rw [map_add, map_one]
    ring
  rw [hpoly]
  apply irreducible_cube_of_not_cube
  intro b hb
  -- Pin the `Algebra ℚ ↥ℚ⟮x⟯` instance to the canonical `algebra'` one, so it
  -- agrees with the power-basis norm lemmas.
  let _ : Algebra ℚ ↥ℚ⟮x⟯ := IntermediateField.algebra' (ℚ⟮x⟯)
  let _ : Algebra ℚ ↥ℚ⟮x + 1⟯ := IntermediateField.algebra' (ℚ⟮x + 1⟯)
  have hint : IsIntegral ℚ x :=
    minpoly.ne_zero_iff.mp (by rw [hx]; exact f_monic.ne_zero)
  have hint1 : IsIntegral ℚ (x + 1) := hint.add isIntegral_one
  have hshift : minpoly ℚ (x + 1) = f.comp (X - C 1) := by
    have h := minpoly.add_algebraMap (A := ℚ) x 1
    simpa [hx] using h
  have hcoeff : (f.comp (X - C 1)).coeff 0 = -4 := by
    rw [coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp [f]
    norm_num
  have hdeg : (f.comp (X - C 1)).natDegree = 27 := by
    rw [show f.comp (X - C 1) = (X - C 1) ^ 27 + 2 * (X - C 1) ^ 9 - 1 by
      unfold f; simp [Polynomial.comp]]
    compute_degree!
  have hnorm : Algebra.norm ℚ (AdjoinSimple.gen ℚ (x + 1)) = 4 := by
    have hp := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hint1)
    rw [adjoin.powerBasis_gen hint1, adjoin.powerBasis_dim hint1, minpoly_gen,
      hshift, hcoeff, hdeg] at hp
    norm_num at hp
    exact hp
  let e := IntermediateField.equivOfEq (adjoin_add_one_eq x)
  have he : e (AdjoinSimple.gen ℚ (x + 1)) = 1 + AdjoinSimple.gen ℚ x := by
    apply Subtype.ext
    simp [e, AdjoinSimple.coe_gen]
    ring
  have hN : Algebra.norm ℚ (1 + AdjoinSimple.gen ℚ x) = 4 := by
    have h2 : Algebra.norm ℚ (e (AdjoinSimple.gen ℚ (x + 1))) = 4 := by
      rw [Algebra.norm_eq_of_algEquiv e, hnorm]
    rwa [he] at h2
  have h := congrArg (Algebra.norm ℚ) hb
  rw [map_pow, hN] at h
  exact four_not_cube (Algebra.norm ℚ b) h

/-- **`f` is irreducible (degree 27).**  This is `Polynomial.irreducible_comp`
applied to `g` and `X^9`, using Input 1. -/
theorem f_irreducible : Irreducible f := by
  have h : Irreducible (g.comp (X ^ 9)) := by
    refine Polynomial.irreducible_comp (K := ℚ) (f := g) (g := (X ^ 9 : ℚ[X]))
      g_monic (monic_X_pow 9) g_irreducible ?_
    intro E _ _ x hx
    simpa only [Polynomial.map_pow, map_X] using x9_sub_gen_irreducible E x hx
  rwa [← f_eq_comp] at h

/-- **`fb` is irreducible (degree 81).**  This is `Polynomial.irreducible_comp`
applied to `f` and `X^3 - 1`, using Input 2. -/
theorem fb_irreducible : Irreducible fb := by
  have h : Irreducible (f.comp (X ^ 3 - 1)) := by
    refine Polynomial.irreducible_comp (K := ℚ) (f := f) (g := (X ^ 3 - 1 : ℚ[X]))
      f_monic (monic_X_pow_sub_C (1 : ℚ) (n := 3) (by norm_num)) f_irreducible ?_
    intro E _ _ x hx
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one, map_X] using
      x3sub1_sub_gen_irreducible E x hx
  rwa [← fb_eq_comp] at h

lemma fb_monic : fb.Monic := by
  have hne : (X ^ 3 - C (1 : ℚ)).natDegree ≠ 0 := by
    have h : (X ^ 3 - C (1 : ℚ) : ℚ[X]).natDegree = 3 := by compute_degree!
    rw [h]
    norm_num
  have h := f_monic.comp (monic_X_pow_sub_C (1 : ℚ) (n := 3) (by norm_num)) hne
  rw [fb_eq_comp]
  simpa using h

lemma g_natDegree : g.natDegree = 3 := by
  unfold g
  compute_degree!

lemma f_natDegree : f.natDegree = 27 := by
  unfold f
  compute_degree!

lemma fb_natDegree : fb.natDegree = 81 := by
  unfold fb
  compute_degree!

/-! ## 1. The local setting `K3 = Q̄_3` and the subgroup `R` -/

/-- An algebraic closure of `ℚ_3`. -/
abbrev K3 : Type := AlgebraicClosure ℚ_[3]

/-- `Gal(Q̄_3 / Q_3)`, as automorphisms. -/
abbrev Gal3 : Type := K3 ≃ₐ[ℚ_[3]] K3

/-- The (unique) absolute value on `K3` extending `|·|_3`: the spectral norm. -/
noncomputable def nrm (x : K3) : ℝ := spectralNorm ℚ_[3] K3 x

/-- The spectral norm on `K3` is its normed-field norm. -/
lemma nrm_eq_norm (x : K3) : nrm x = ‖x‖ := rfl

lemma nrm_natCast (n : ℕ) : nrm (n : K3) = ‖(n : ℚ_[3])‖ := by
  rw [nrm_eq_norm]
  change spectralNorm ℚ_[3] K3 (n : K3) = ‖(n : ℚ_[3])‖
  have hmap : (n : K3) = algebraMap ℚ_[3] K3 (n : ℚ_[3]) := by
    exact (map_natCast (algebraMap ℚ_[3] K3) n).symm
  rw [hmap]
  exact spectralNorm_extends (K := ℚ_[3]) (L := K3) (n : ℚ_[3])

lemma nrm_two : nrm (2 : K3) = 1 := by
  have h : (2 : K3) = ((2 : ℕ) : K3) := by norm_num
  rw [h, nrm_natCast, Padic.norm_natCast_eq_one_iff]
  norm_num

lemma nrm_three_lt_one : nrm (3 : K3) < 1 := by
  have h : (3 : K3) = ((3 : ℕ) : K3) := by norm_num
  rw [h, nrm_natCast, Padic.norm_natCast_lt_one_iff]

lemma nrm_four : nrm (4 : K3) = 1 := by
  have h : (4 : K3) = ((4 : ℕ) : K3) := by norm_num
  rw [h, nrm_natCast, Padic.norm_natCast_eq_one_iff]
  norm_num

lemma nrm_five : nrm (5 : K3) = 1 := by
  have h : (5 : K3) = ((5 : ℕ) : K3) := by norm_num
  rw [h, nrm_natCast, Padic.norm_natCast_eq_one_iff]
  norm_num

lemma exists_sqrt_neg_59_Q3 : ∃ s : ℚ_[3], s ^ 2 = -59 := by
  let Fpoly : (ℤ_[3])[X] :=
    Polynomial.X ^ 2 + Polynomial.C (59 : ℤ_[3])
  have hnorm : ‖Fpoly.aeval (1 : ℤ_[3])‖ <
      ‖Fpoly.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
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
  have hz2 : z ^ 2 + 59 = 0 := by
    simpa [Fpoly, Polynomial.aeval_def] using hz
  refine ⟨(z : ℚ_[3]), ?_⟩
  have hz2q : ((z : ℚ_[3])) ^ 2 + 59 = 0 := by
    have h59z : ((59 : ℤ_[3]) : ℚ_[3]) = (59 : ℚ_[3]) :=
      PadicInt.coe_natCast (p := 3) 59
    have := congrArg (fun w : ℤ_[3] => (w : ℚ_[3])) hz2
    simpa [h59z] using this
  linear_combination hz2q

lemma exists_sqrt_neg_59_K3 : ∃ s : K3, s ^ 2 = -59 := by
  obtain ⟨s, hs⟩ := exists_sqrt_neg_59_Q3
  refine ⟨algebraMap ℚ_[3] K3 s, ?_⟩
  have h59 : algebraMap ℚ_[3] K3 (59 : ℚ_[3]) = (59 : K3) :=
    (map_ofNat (algebraMap ℚ_[3] K3) 59).symm
  calc
    (algebraMap ℚ_[3] K3 s) ^ 2 = algebraMap ℚ_[3] K3 (s ^ 2) := by rw [map_pow]
    _ = algebraMap ℚ_[3] K3 (-59 : ℚ_[3]) := by rw [hs]
    _ = -59 := by rw [map_neg, h59]

lemma nrm_natCast_eq_one_of_not_dvd_three {n : ℕ} (h : ¬ 3 ∣ n) :
    nrm (n : K3) = 1 := by
  rw [nrm_natCast, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr h

/-- In an ultrametric field, `‖a - 1‖ < 1` forces `‖a‖ = 1`. -/
lemma norm_eq_one_of_norm_sub_one_lt_one {a : K3} (ha : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  have hle : ‖a‖ ≤ 1 := by
    have h : ‖(a - 1) + 1‖ ≤ max ‖a - 1‖ ‖(1 : K3)‖ :=
      IsUltrametricDist.norm_add_le_max (a - 1) 1
    rw [show (a - 1) + 1 = a by ring, norm_one, max_eq_right ha.le] at h
    exact h
  have hge : 1 ≤ ‖a‖ := by
    by_contra hlt
    push_neg at hlt
    have h : ‖a + (-(a - 1))‖ ≤ max ‖a‖ ‖(-(a - 1) : K3)‖ :=
      IsUltrametricDist.norm_add_le_max a (-(a - 1))
    rw [show a + (-(a - 1)) = 1 by ring, norm_one, norm_neg] at h
    have hmax : max ‖a‖ ‖a - 1‖ < 1 := max_lt hlt ha
    linarith
  exact le_antisymm hle hge

lemma rootOfUnity_eq_one_of_norm_sub_one_lt_one {z : K3} {n : ℕ}
    (hn : 0 < n) (hnd : ¬ 3 ∣ n) (hz : z ^ n = 1) (hclose : ‖z - 1‖ < 1) :
    z = 1 := by
  by_contra hne
  have hgeom : (z - 1) * (∑ i ∈ Finset.range n, z ^ i) = 0 := by
    rw [mul_geom_sum, hz, sub_self]
  have hS : (∑ i ∈ Finset.range n, z ^ i) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)
  have hznorm : ‖z‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one hclose
  have hsum_le : ∀ m : ℕ, ‖∑ i ∈ Finset.range m, z ^ i‖ ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
        rw [norm_pow, hznorm, one_pow]
  have hterm_lt : ∀ k : ℕ, ‖1 - z ^ k‖ < 1 := by
    intro k
    by_cases hk : k = 0
    · rw [hk, pow_zero, sub_self, norm_zero]
      norm_num
    · have hgeomk : (z - 1) * (∑ i ∈ Finset.range k, z ^ i) = z ^ k - 1 := by
        rw [mul_geom_sum]
      have hbound : ‖z ^ k - 1‖ ≤ ‖z - 1‖ := by
        rw [← hgeomk, norm_mul]
        have hs0 : 0 ≤ ‖∑ i ∈ Finset.range k, z ^ i‖ := norm_nonneg _
        calc
          ‖z - 1‖ * ‖∑ i ∈ Finset.range k, z ^ i‖ ≤ ‖z - 1‖ * 1 :=
            mul_le_mul_of_nonneg_left (hsum_le k) (norm_nonneg _)
          _ = ‖z - 1‖ := mul_one _
      rw [norm_sub_rev]
      exact hbound.trans_lt hclose
  have hsum_lt : ∀ m : ℕ, ‖∑ i ∈ Finset.range m, (1 - z ^ i)‖ < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt ih (hterm_lt m))
  have hn_eq : (n : K3) = ∑ i ∈ Finset.range n, (1 - z ^ i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hS,
      sub_zero]
  have hn_lt : ‖(n : K3)‖ < 1 := by
    rw [hn_eq]
    exact hsum_lt n
  have hn_one : nrm (n : K3) = 1 := nrm_natCast_eq_one_of_not_dvd_three hnd
  rw [nrm_eq_norm] at hn_one
  linarith

lemma nrm_sigma (σ : Gal3) (x : K3) : nrm (σ x) = nrm x := by
  rw [nrm_eq_norm, nrm_eq_norm]
  exact (spectralNorm_eq_of_equiv σ x).symm

/-- Elements of `K3` congruent to `1` modulo the maximal ideal are closed under
multiplication. -/
lemma norm_mul_sub_one_lt_one {a b : K3} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) :
    ‖a * b - 1‖ < 1 := by
  have hprod : ‖(a - 1) * (b - 1)‖ < 1 := by
    have han := norm_nonneg (a - 1)
    have hbn := norm_nonneg (b - 1)
    have hmul : ‖(a - 1) * (b - 1)‖ ≤ ‖a - 1‖ * ‖b - 1‖ := norm_mul_le _ _
    have hle : ‖a - 1‖ * ‖b - 1‖ ≤ ‖a - 1‖ := by nlinarith
    exact hmul.trans_lt (hle.trans_lt ha)
  have hsum1 : ‖(a - 1) * (b - 1) + (a - 1)‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hprod ha)
  have hsum2 : ‖(a - 1) * (b - 1) + (a - 1) + (b - 1)‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hsum1 hb)
  have heq : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rwa [heq]

/-- Elements of `K3` congruent to `1` modulo the maximal ideal are closed under
inversion. -/
lemma norm_inv_sub_one_lt_one {a : K3} (ha : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hanorm : ‖a‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one ha
  have hinvnorm : ‖a⁻¹‖ = 1 := by
    have h := norm_mul a a⁻¹
    rw [mul_inv_cancel₀ ha0, norm_one, hanorm] at h
    linarith
  have heq : a⁻¹ - 1 = (-(a - 1)) * a⁻¹ := by
    field_simp [ha0]
    ring
  rw [heq, norm_mul, norm_neg, hinvnorm, mul_one]
  exact ha

/-- Wild-inertia-like: `σ x / x ≡ 1` (residually) for every `x ≠ 0`.  This is exactly the
property of wild inertia that §§3–5 of the paper use (“the residue of `σ δ / δ` is `1`”),
so no ramification-group machinery is needed. -/
def IsWild (σ : Gal3) : Prop := ∀ x : K3, x ≠ 0 → nrm (σ x / x - 1) < 1

/-- Fixes every root of unity. -/
def FixesRootsOfUnity (σ : Gal3) : Prop :=
  ∀ (z : K3) (n : ℕ), 0 < n → z ^ n = 1 → σ z = z

/-- Fixes every radical of every nonzero element of `ℚ_3`. -/
def FixesRadicals (σ : Gal3) : Prop :=
  ∀ (a : ℚ_[3]), a ≠ 0 → ∀ (n : ℕ), 0 < n → ∀ x : K3,
    x ^ n = algebraMap ℚ_[3] K3 a → σ x = x

/-- `V`: wild and fixing all roots of unity. -/
def InV (σ : Gal3) : Prop := IsWild σ ∧ FixesRootsOfUnity σ

/-- `R`: `V` and fixing all radicals of nonzero elements of `ℚ_3`. -/
def InR (σ : Gal3) : Prop := InV σ ∧ FixesRadicals σ

/-- PKG-0a. `IsWild` is closed under products (ultrametric inequality for `nrm`;
needs `nrm (a b - 1) ≤ max (nrm (a-1)) (nrm (b-1))` when both are `< 1`). -/
theorem isWild_mul {σ τ : Gal3} (hσ : IsWild σ) (hτ : IsWild τ) : IsWild (σ * τ) := by
  intro x hx
  have hτx : τ x ≠ 0 := by
    intro h
    exact hx (τ.injective (by simpa using h))
  rw [nrm_eq_norm]
  have h1 : ‖σ (τ x) / (τ x) - 1‖ < 1 := by
    have := hσ (τ x) hτx
    rwa [nrm_eq_norm] at this
  have h2 : ‖τ x / x - 1‖ < 1 := by
    have := hτ x hx
    rwa [nrm_eq_norm] at this
  have heq : (σ * τ) x / x - 1 = (σ (τ x) / (τ x)) * (τ x / x) - 1 := by
    change σ (τ x) / x - 1 = _
    field_simp [hx, hτx]
  rw [heq]
  exact norm_mul_sub_one_lt_one h1 h2

/-- PKG-0a. -/
theorem isWild_inv {σ : Gal3} (hσ : IsWild σ) : IsWild σ⁻¹ := by
  intro x hx
  rw [nrm_eq_norm]
  let y : K3 := (σ⁻¹) x
  have hy0 : y ≠ 0 := by
    intro hy
    apply hx
    have h : σ y = x := by simp [y]
    rw [hy, map_zero] at h
    exact h.symm
  have hσy : σ y = x := by simp [y]
  have hnear : ‖σ y / y - 1‖ < 1 := by
    have := hσ y hy0
    rwa [nrm_eq_norm] at this
  have hinv : ‖(σ y / y)⁻¹ - 1‖ < 1 := norm_inv_sub_one_lt_one hnear
  have heq : ((σ⁻¹) x) / x - 1 = (σ y / y)⁻¹ - 1 := by
    change y / x - 1 = _
    rw [hσy]
    have hcalc : (x / y)⁻¹ = y / x := by
      field_simp [hx, hy0]
    rw [hcalc]
  rwa [heq]

/-- PKG-0a. -/
theorem isWild_one : IsWild (1 : Gal3) := by
  intro x hx
  rw [nrm_eq_norm]
  have heq : (1 : Gal3) x / x - 1 = 0 := by
    change x / x - 1 = 0
    rw [div_self hx, sub_self]
  rw [heq, norm_zero]
  exact zero_lt_one

theorem fixesRootsOfUnity_mul {σ τ : Gal3} (hσ : FixesRootsOfUnity σ)
    (hτ : FixesRootsOfUnity τ) : FixesRootsOfUnity (σ * τ) := by
  intro z n hn hz
  show σ (τ z) = z
  rw [hτ z n hn hz, hσ z n hn hz]

theorem fixesRootsOfUnity_inv {σ : Gal3} (hσ : FixesRootsOfUnity σ) :
    FixesRootsOfUnity σ⁻¹ := by
  intro z n hn hz
  have := hσ z n hn hz
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
  exact this.symm

theorem fixesRadicals_mul {σ τ : Gal3} (hσ : FixesRadicals σ) (hτ : FixesRadicals τ) :
    FixesRadicals (σ * τ) := by
  intro a ha n hn x hx
  show σ (τ x) = x
  rw [hτ a ha n hn x hx, hσ a ha n hn x hx]

theorem fixesRadicals_inv {σ : Gal3} (hσ : FixesRadicals σ) : FixesRadicals σ⁻¹ := by
  intro a ha n hn x hx
  have := hσ a ha n hn x hx
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
  exact this.symm

theorem fixesRadicals_one : FixesRadicals (1 : Gal3) := fun _ _ _ _ _ _ => rfl

theorem fixesRootsOfUnity_one : FixesRootsOfUnity (1 : Gal3) := fun _ _ _ _ => rfl

/-- The subgroup `V`. -/
noncomputable def Vsub : Subgroup Gal3 where
  carrier := {σ | InV σ}
  mul_mem' := fun ha hb => ⟨isWild_mul ha.1 hb.1, fixesRootsOfUnity_mul ha.2 hb.2⟩
  one_mem' := ⟨isWild_one, fixesRootsOfUnity_one⟩
  inv_mem' := fun ha => ⟨isWild_inv ha.1, fixesRootsOfUnity_inv ha.2⟩

/-- The subgroup `R`. -/
noncomputable def Rsub : Subgroup Gal3 where
  carrier := {σ | InR σ}
  mul_mem' := fun ha hb =>
    ⟨(Vsub.mul_mem ha.1 hb.1), fixesRadicals_mul ha.2 hb.2⟩
  one_mem' := ⟨Vsub.one_mem, fixesRadicals_one⟩
  inv_mem' := fun ha => ⟨Vsub.inv_mem ha.1, fixesRadicals_inv ha.2⟩

theorem mem_Rsub {σ : Gal3} : σ ∈ Rsub ↔ InR σ := Iff.rfl
theorem mem_Vsub {σ : Gal3} : σ ∈ Vsub ↔ InV σ := Iff.rfl

/-- `R ≤ V`. -/
theorem Rsub_le_Vsub : Rsub ≤ Vsub := fun _ h => h.1

/-! ## 2. The local trinomial field and the global-to-local bridge -/

/-- Field generated over `ℚ` by all roots in `K3` of rational trinomials. -/
noncomputable def Tloc : IntermediateField ℚ K3 := IntermediateField.adjoin ℚ (TrinomialRoots K3)

/-- PKG-1 (formal, routine). If the complex trinomial field were algebraically closed then
`fb` has a root in `Tloc`.  Proof: `fb` has a root `x` in `L`; `x` is algebraic so lies in the
relative algebraic closure `𝔸` of `ℚ` in `ℂ`; fix `ι : 𝔸 →ₐ[ℚ] K3` (`IsAlgClosed.lift`);
`ι` maps trinomial roots to trinomial roots (it is a `ℚ`-algebra map), so by
`adjoin_induction` it maps `L ∩ 𝔸` into `Tloc`. -/
theorem transfer (h : IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots)) :
    ∃ z : K3, z ∈ Tloc ∧ Polynomial.aeval z fb = 0 := by
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ trinomialRoots
  let fbL : L[X] := fb.map (algebraMap ℚ L)
  have hnat : fbL.natDegree = 81 := by
    rw [show fbL.natDegree = fb.natDegree by
      exact Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective fb]
    rw [fb_natDegree]
  have hfbLne : fbL ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    simp [hnat] at this
  have hdeg : fbL.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hfbLne, hnat]
    norm_num
  haveI : IsAlgClosed L := h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root fbL hdeg
  have hxfbL : Polynomial.aeval x fbL = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.IsRoot.def] using hx
  have hgen : ∀ y ∈ trinomialRoots, IsAlgebraic ℚ y := by
    rintro y ⟨A, B, C, n, m, hm, hpne, hy⟩
    exact ⟨_, hpne, hy⟩
  haveI : Algebra.IsAlgebraic ℚ L :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := ℚ) (E := ℂ)
      (S := trinomialRoots)).mpr hgen
  let ι : L →ₐ[ℚ] K3 := IsAlgClosed.lift
  have hxfb : Polynomial.aeval x fb = 0 := by
    rw [← Polynomial.aeval_map_algebraMap L x fb]
    exact hxfbL
  refine ⟨ι x, ?_, ?_⟩
  · have hmem : ∀ (y : ℂ) (hy : y ∈ L), ι ⟨y, hy⟩ ∈ Tloc := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hyS =>
        have hyS' : y ∈ trinomialRoots := hyS
        obtain ⟨A, B, C, n, m, hm, hpne, hyroot⟩ := hyS
        let p : ℚ[X] :=
          Polynomial.C A * Polynomial.X ^ n + Polynomial.C B * Polynomial.X ^ m + Polynomial.C C
        have hyLroot : Polynomial.aeval (⟨y, IntermediateField.subset_adjoin ℚ trinomialRoots hyS'⟩ : L) p = 0 := by
          refine (Polynomial.aeval_algebraMap_eq_zero_iff_of_injective (algebraMap L ℂ).injective).mp ?_
          simpa [p] using hyroot
        refine IntermediateField.subset_adjoin ℚ (TrinomialRoots K3) ⟨A, B, C, n, m, hm, hpne, ?_⟩
        rw [Polynomial.aeval_algHom_apply ι]
        exact (congrArg ι hyLroot).trans (map_zero ι)
      | algebraMap q =>
        have hq : ι ⟨algebraMap ℚ ℂ q, L.algebraMap_mem q⟩ = algebraMap ℚ K3 q := by
          exact ι.commutes q
        rw [hq]
        exact Tloc.algebraMap_mem q
      | add a b ha hb iha ihb =>
        change ι ((⟨a, ha⟩ : L) + ⟨b, hb⟩) ∈ Tloc
        rw [map_add]
        exact Tloc.add_mem iha ihb
      | inv a ha iha =>
        change ι (⟨a, ha⟩ : L)⁻¹ ∈ Tloc
        rw [map_inv₀]
        exact Tloc.inv_mem iha
      | mul a b ha hb iha ihb =>
        change ι ((⟨a, ha⟩ : L) * ⟨b, hb⟩) ∈ Tloc
        rw [map_mul]
        exact Tloc.mul_mem iha ihb
    exact hmem x x.2
  · rw [Polynomial.aeval_algHom_apply ι]
    exact (congrArg ι hxfb).trans (map_zero ι)

/-- PKG-2 (formal, routine). `Tloc` is a normal extension of `ℚ`: it is generated by all
roots of a family of polynomials over `ℚ` (`IntermediateField.normal_iSup` over the
`ℚ`-splitting fields of the trinomials, or `Normal` of `adjoin` of a union of root sets). -/
theorem normal_Tloc : Normal ℚ Tloc := by
  have hgenInt : ∀ y ∈ TrinomialRoots K3, IsIntegral ℚ y := by
    rintro y ⟨A, B, C, n, m, hm, hpne, hy⟩
    exact (isAlgebraic_iff_isIntegral.mp ⟨_, hpne, hy⟩)
  have hgenSplit : ∀ y ∈ TrinomialRoots K3,
      IsIntegral ℚ y ∧ ((minpoly ℚ y).map (algebraMap ℚ Tloc)).Splits := by
    rintro y ⟨A, B, C, n, m, hm, hpne, hyroot⟩
    let p : ℚ[X] := Polynomial.C A * Polynomial.X ^ n + Polynomial.C B * Polynomial.X ^ m + Polynomial.C C
    have hyroot' : Polynomial.aeval y p = 0 := by simpa [p] using hyroot
    have hyalg : IsAlgebraic ℚ y := ⟨p, hpne, hyroot'⟩
    have hpK : (p.map (algebraMap ℚ K3)).Splits := IsAlgClosed.splits (p.map (algebraMap ℚ K3))
    have hpT : (p.map (algebraMap ℚ Tloc)).Splits := by
      refine IntermediateField.splits_of_splits (K := ℚ) (L := K3) (F := Tloc) (p := p) hpK ?_
      intro z hz
      have hzp : Polynomial.aeval z p = 0 := Polynomial.aeval_eq_zero_of_mem_rootSet hz
      exact IntermediateField.subset_adjoin ℚ (TrinomialRoots K3)
        ⟨A, B, C, n, m, hm, hpne, by simpa [p] using hzp⟩
    refine ⟨isAlgebraic_iff_isIntegral.mp hyalg, ?_⟩
    have hdvd : minpoly ℚ y ∣ p := minpoly.dvd ℚ y hyroot'
    have hdvdT : (minpoly ℚ y).map (algebraMap ℚ Tloc) ∣ p.map (algebraMap ℚ Tloc) :=
      Polynomial.map_dvd _ hdvd
    have hpTne : p.map (algebraMap ℚ Tloc) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ Tloc).injective).mpr hpne
    exact Polynomial.Splits.of_dvd hpT hpTne hdvdT
  have hMemSplit : ∀ x ∈ TrinomialRoots K3,
      IsIntegral ℚ x ∧ ((minpoly ℚ x).map (algebraMap ℚ Tloc)).Splits := hgenSplit
  refine { toIsAlgebraic := ?_, splits' := ?_ }
  · apply (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := ℚ) (E := K3)
      (S := TrinomialRoots K3)).mpr
    intro y hy
    exact (isAlgebraic_iff_isIntegral.mpr (hgenInt y hy))
  · intro x
    have hx := IntermediateField.splits_of_mem_adjoin (F := ℚ) (K := K3) (L := Tloc) hMemSplit x.2
    have hEq : minpoly ℚ x = minpoly ℚ (x : K3) := IntermediateField.minpoly_eq x
    rw [hEq]
    exact hx

/-- PKG-2 (formal). In a normal intermediate field, all roots of the minimal polynomial of
one of its elements are again in it. -/
theorem mem_of_root_minpoly {z w : K3} (hz : z ∈ Tloc)
    (hw : Polynomial.aeval w (minpoly ℚ z) = 0) : w ∈ Tloc := by
  let f : ℚ[X] := minpoly ℚ z
  let zT : Tloc := ⟨z, hz⟩
  have hzint : IsIntegral ℚ z := by
    exact (normal_Tloc.isIntegral zT).map Tloc.val
  have hf : f ≠ 0 := minpoly.ne_zero hzint
  have hsplit : (f.map (algebraMap ℚ Tloc)).Splits := by
    have h := normal_Tloc.splits zT
    have hEq : minpoly ℚ zT = minpoly ℚ (zT : K3) := IntermediateField.minpoly_eq zT
    rw [hEq] at h
    simpa [zT, f] using h
  have hwroot : w ∈ f.rootSet K3 := by
    rw [Polynomial.mem_rootSet_of_ne hf]
    exact hw
  have himage := Polynomial.Splits.image_rootSet_algebraMap (R := ℚ) (A := Tloc) (B := K3)
    (f := f) hsplit
  rw [← himage] at hwroot
  obtain ⟨y, hyroot, hyw⟩ := hwroot
  have hy : (y : K3) ∈ Tloc := y.2
  simpa [← hyw] using hy

/-- All roots of `fb` lie in `Tloc` once one does. -/
theorem roots_mem_Tloc {z w : K3} (hz : z ∈ Tloc) (hfz : Polynomial.aeval z fb = 0)
    (hfw : Polynomial.aeval w fb = 0) : w ∈ Tloc := by
  have hmin : minpoly ℚ z = fb :=
    (minpoly.eq_of_irreducible_of_monic fb_irreducible hfz fb_monic).symm
  exact mem_of_root_minpoly hz (by rw [hmin]; exact hfw)

/-! ## 3. §§1–6 of the paper: cubes of `R` commute on all trinomial roots -/

/-- PKG-3 (§§1–5, the deep local claim).  Coprime case, after the substitution
`z = -a x^r / b`: for `0 < r < n`, `gcd n r = 1`, `t ∈ ℚ_3^×`, every root `z` of
`z^n = t (z - 1)^r` in `K3` is fixed by `σ^3` for every `σ ∈ R`.
(Newton-polygon / disc-counting estimates for `ψ(h) = min_i {a - i + p^i h}`, the “only one
distance” analysis, and the cancellation argument that the exponent drops to `p`.) -/
theorem local_claim {σ : Gal3} (hσ : σ ∈ Rsub) {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (hcop : Nat.Coprime n r) {t : ℚ_[3]} (ht : t ≠ 0) {z : K3}
    (hz : z ^ n = algebraMap ℚ_[3] K3 t * (z - 1) ^ r) : (σ ^ 3) z = z := sorry

lemma Rsub_fix_of_binomial {σ : Gal3} (hσ : σ ∈ Rsub) {x : K3} {k : ℕ} (hk : 0 < k)
    {q : ℚ} (hq : q ≠ 0) (hx : x ^ k = algebraMap ℚ K3 q) : σ x = x := by
  let t : ℚ_[3] := algebraMap ℚ ℚ_[3] q
  have ht : t ≠ 0 := by
    intro h
    apply hq
    exact (algebraMap ℚ ℚ_[3]).injective (by simpa [t] using h)
  have hx' : x ^ k = algebraMap ℚ_[3] K3 t := by
    rw [hx]
    exact IsScalarTower.algebraMap_apply ℚ ℚ_[3] K3 q
  exact hσ.2 t ht k hk x hx'

lemma pow_eq_rat_of_eq {x : K3} {n : ℕ} {a b : ℚ} (ha : a ≠ 0)
    (h : algebraMap ℚ K3 a * x ^ n + algebraMap ℚ K3 b = 0) :
    x ^ n = algebraMap ℚ K3 (-b / a) := by
  have ha' : algebraMap ℚ K3 a ≠ 0 := by
    intro hz
    exact ha ((algebraMap ℚ K3).injective (by simpa using hz))
  rw [map_div₀, map_neg]
  have hxa : algebraMap ℚ K3 a * x ^ n = - algebraMap ℚ K3 b := by
    linear_combination h
  field_simp [ha']
  simpa [mul_comm] using hxa

/-- PKG-4 (§1, §6, algebraic reduction).  For `σ ∈ R` and a root `x` of a nonzero rational
trinomial, `σ^3 x = ζ x` for some root of unity `ζ`.
Cases: binomial / constant terms (`R` fixes the root outright, `FixesRadicals`); three
nonzero terms with `g = gcd(n, m)`: `y = x^g` satisfies the coprime equation, put
`z = -b y^{m/g} / c`, then `z^{n/g} = t (z-1)^{m/g}`, `σ^3` fixes `y` by `local_claim`,
so `σ^3 x / x` is a `g`-th root of unity. -/
theorem R_cube_acts_by_root_of_unity {σ : Gal3} (hσ : σ ∈ Rsub) {x : K3}
    (hx : x ∈ TrinomialRoots K3) : ∃ ζ : K3, (∃ k : ℕ, 0 < k ∧ ζ ^ k = 1) ∧ (σ ^ 3) x = ζ * x := by
  rcases hx with ⟨A, B, C, n, m, hmn, hpol, hroot⟩
  have hroot' : algebraMap ℚ K3 A * x ^ n + algebraMap ℚ K3 B * x ^ m +
      algebraMap ℚ K3 C = 0 := by
    simpa [Polynomial.aeval_def] using hroot
  have done_fix : (σ : Gal3) x = x → ∃ ζ : K3,
      (∃ k : ℕ, 0 < k ∧ ζ ^ k = 1) ∧ (σ ^ 3) x = ζ * x := by
    intro hσx
    refine ⟨1, ⟨1, by norm_num, by norm_num⟩, ?_⟩
    have h3 : ((σ : Gal3) ^ 3) x = x := by
      rw [pow_succ, pow_succ, pow_one]
      change (σ : Gal3) ((σ : Gal3) ((σ : Gal3) x)) = x
      rw [hσx, hσx, hσx]
    simp [h3]
  by_cases hx0 : x = 0
  · refine ⟨1, ⟨1, by norm_num, by norm_num⟩, ?_⟩
    simp [hx0]
  by_cases hA : A = 0
  · subst A
    rw [map_zero, zero_mul, zero_add] at hroot'
    by_cases hB : B = 0
    · subst B
      rw [map_zero, zero_mul, zero_add] at hroot'
      have hC0 : C = 0 := (algebraMap ℚ K3).injective (by simpa using hroot')
      exfalso
      apply hpol
      simp [hC0]
    · by_cases hm0 : m = 0
      · subst m
        simp only [pow_zero, mul_one] at hroot'
        have hBC : B + C = 0 := by
          have hthis : algebraMap ℚ K3 (B + C) = 0 := by simpa [map_add] using hroot'
          exact (algebraMap ℚ K3).injective (by simpa using hthis)
        exfalso
        apply hpol
        have hCp : Polynomial.C B + Polynomial.C C = 0 := by
          have := congrArg Polynomial.C hBC
          simpa [Polynomial.C_add] using this
        simpa using hCp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hxeq := pow_eq_rat_of_eq (x := x) (n := m) (a := B) (b := C) hB hroot'
        have hq : (-C / B) ≠ 0 := by
          intro hq0
          have hC0 : C = 0 := by
            have hneg : -C = 0 := (div_eq_zero_iff.mp hq0).resolve_right hB
            exact neg_eq_zero.mp hneg
          rw [hq0, map_zero] at hxeq
          exact hx0 ((pow_eq_zero_iff (Nat.ne_of_gt hmpos)).mp hxeq)
        exact done_fix (Rsub_fix_of_binomial hσ hmpos hq hxeq)
  · by_cases hB : B = 0
    · simp only [hB, map_zero, zero_mul, add_zero] at hroot'
      by_cases hn0 : n = 0
      · subst n
        simp only [pow_zero, mul_one] at hroot'
        have hAC : A + C = 0 := by
          have hthis : algebraMap ℚ K3 (A + C) = 0 := by simpa [map_add] using hroot'
          exact (algebraMap ℚ K3).injective (by simpa using hthis)
        exfalso
        apply hpol
        have hCp : Polynomial.C A + Polynomial.C C = 0 := by
          have := congrArg Polynomial.C hAC
          simpa [Polynomial.C_add] using this
        simpa [hB] using hCp
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hxeq := pow_eq_rat_of_eq (x := x) (n := n) (a := A) (b := C) hA hroot'
        have hq : (-C / A) ≠ 0 := by
          intro hq0
          have hC0 : C = 0 := by
            have hneg : -C = 0 := (div_eq_zero_iff.mp hq0).resolve_right hA
            exact neg_eq_zero.mp hneg
          rw [hq0, map_zero] at hxeq
          exact hx0 ((pow_eq_zero_iff (Nat.ne_of_gt hnpos)).mp hxeq)
        exact done_fix (Rsub_fix_of_binomial hσ hnpos hq hxeq)
    · by_cases hm0 : m = 0
      · subst m
        simp only [pow_zero, mul_one] at hroot'
        let D : ℚ := B + C
        have hDroot : algebraMap ℚ K3 A * x ^ n + algebraMap ℚ K3 D = 0 := by
          dsimp [D]
          rw [map_add]
          linear_combination hroot'
        by_cases hD : D = 0
        · have hxn0 : x ^ n = 0 := by
            have hA' : algebraMap ℚ K3 A ≠ 0 := by
              intro hz; exact hA ((algebraMap ℚ K3).injective (by simpa using hz))
            have : algebraMap ℚ K3 A * x ^ n = 0 := by
              rw [hD, map_zero, add_zero] at hDroot
              exact hDroot
            exact (mul_eq_zero.mp this).resolve_left hA'
          have hnpos : 0 < n := by
            by_contra hpos
            have hn0 : n = 0 := Nat.eq_zero_of_not_pos hpos
            subst n
            simp at hxn0
          exfalso
          exact hx0 ((pow_eq_zero_iff (Nat.ne_of_gt hnpos)).mp hxn0)
        · by_cases hn0 : n = 0
          · subst n
            simp only [pow_zero, mul_one] at hDroot
            have hAD : A + D = 0 := by
              have hthis : algebraMap ℚ K3 (A + D) = 0 := by simpa [map_add] using hDroot
              exact (algebraMap ℚ K3).injective (by simpa using hthis)
            exfalso
            apply hpol
            have hAB : A + B + C = 0 := by
              have hAD' : A + (B + C) = 0 := by simpa [D] using hAD
              linear_combination hAD'
            have hCp : Polynomial.C A + Polynomial.C B + Polynomial.C C = 0 := by
              have := congrArg Polynomial.C hAB
              simpa [Polynomial.C_add, add_assoc] using this
            simpa using hCp
          · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
            have hxeq := pow_eq_rat_of_eq (x := x) (n := n) (a := A) (b := D) hA hDroot
            have hq : (-D / A) ≠ 0 := by
              intro hq0
              have hD0 : D = 0 := by
                have hneg : -D = 0 := (div_eq_zero_iff.mp hq0).resolve_right hA
                exact neg_eq_zero.mp hneg
              exact hD hD0
            exact done_fix (Rsub_fix_of_binomial hσ hnpos hq hxeq)
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        by_cases hmn_eq : m = n
        · subst n
          let E : ℚ := A + B
          have hEroot : algebraMap ℚ K3 E * x ^ m + algebraMap ℚ K3 C = 0 := by
            dsimp [E]
            rw [map_add, add_mul]
            linear_combination hroot'
          by_cases hE : E = 0
          · have hC0 : C = 0 := by
              have hthis : algebraMap ℚ K3 C = 0 := by
                simpa only [hE, map_zero, zero_mul, zero_add] using hEroot
              exact (algebraMap ℚ K3).injective (by simpa using hthis)
            exfalso
            apply hpol
            have hAB : A + B = 0 := by simpa [E] using hE
            have hCp : Polynomial.C A + Polynomial.C B = 0 := by
              have := congrArg Polynomial.C hAB
              simpa [Polynomial.C_add] using this
            have hzero : (Polynomial.C A + Polynomial.C B) * Polynomial.X ^ m = 0 := by
              rw [hCp, zero_mul]
            simpa [add_mul, hC0] using hzero
          · have hxeq := pow_eq_rat_of_eq (x := x) (n := m) (a := E) (b := C) hE hEroot
            have hq : (-C / E) ≠ 0 := by
              intro hq0
              have hC0 : C = 0 := by
                have hneg : -C = 0 := (div_eq_zero_iff.mp hq0).resolve_right hE
                exact neg_eq_zero.mp hneg
              rw [hq0, map_zero] at hxeq
              exact hx0 ((pow_eq_zero_iff (Nat.ne_of_gt hmpos)).mp hxeq)
            exact done_fix (Rsub_fix_of_binomial hσ hmpos hq hxeq)
        · have hmltn : m < n := lt_of_le_of_ne hmn hmn_eq
          by_cases hC : C = 0
          · rw [hC, map_zero, add_zero] at hroot'
            have hfac : x ^ m * (algebraMap ℚ K3 A * x ^ (n - m) + algebraMap ℚ K3 B) = 0 := by
              have hpow : x ^ m * x ^ (n - m) = x ^ n := by
                rw [← pow_add, Nat.add_sub_of_le hmn]
              rw [mul_add]
              calc
                x ^ m * (algebraMap ℚ K3 A * x ^ (n - m)) +
                    x ^ m * algebraMap ℚ K3 B =
                    algebraMap ℚ K3 A * (x ^ m * x ^ (n - m)) +
                      algebraMap ℚ K3 B * x ^ m := by ring
                _ = algebraMap ℚ K3 A * x ^ n + algebraMap ℚ K3 B * x ^ m := by
                      rw [hpow]
                _ = 0 := hroot'
            have hxm0 : x ^ m ≠ 0 := pow_ne_zero m hx0
            have hbin : algebraMap ℚ K3 A * x ^ (n - m) + algebraMap ℚ K3 B = 0 :=
              (mul_eq_zero.mp hfac).resolve_left hxm0
            have hkmpos : 0 < n - m := Nat.sub_pos_of_lt hmltn
            have hxeq := pow_eq_rat_of_eq (x := x) (n := n - m) (a := A) (b := B) hA hbin
            have hq : (-B / A) ≠ 0 := by
              intro hq0
              have hB0 : B = 0 := by
                have hneg : -B = 0 := (div_eq_zero_iff.mp hq0).resolve_right hA
                exact neg_eq_zero.mp hneg
              exact hB hB0
            exact done_fix (Rsub_fix_of_binomial hσ hkmpos hq hxeq)
          · let g := Nat.gcd n m
            have hgpos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right n m) hmpos
            have hgn : n = g * (n / g) := by
              rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left n m)).symm
            have hgm : m = g * (m / g) := by
              rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right n m)).symm
            let N := n / g
            let R := m / g
            have hcop : Nat.Coprime N R := Nat.coprime_div_gcd_div_gcd hgpos
            have hRN : R < N := by
              have hmul : g * R < g * N := by rw [← hgm, ← hgn]; exact hmltn
              exact (Nat.mul_lt_mul_left hgpos).mp hmul
            have hRpos : 0 < R := by
              by_contra hnot
              have hR0 : R = 0 := Nat.eq_zero_of_not_pos hnot
              dsimp [R] at hR0
              have hzero : m = 0 := by rw [hgm, hR0, mul_zero]
              omega
            let y : K3 := x ^ g
            have hy0 : y ≠ 0 := pow_ne_zero g hx0
            have hmap_ne : ∀ q : ℚ, q ≠ 0 → algebraMap ℚ K3 q ≠ 0 := by
              intro q hq hz
              exact hq ((algebraMap ℚ K3).injective (by simpa using hz))
            have hxn : x ^ n = y ^ N := by
              dsimp [y, N]
              conv_lhs => rw [hgn]
              rw [pow_mul]
            have hxm : x ^ m = y ^ R := by
              dsimp [y, R]
              conv_lhs => rw [hgm]
              rw [pow_mul]
            have hsub : algebraMap ℚ K3 A * y ^ N + algebraMap ℚ K3 B * y ^ R +
                algebraMap ℚ K3 C = 0 := by
              rw [← hxn, ← hxm]
              exact hroot'
            let qa : ℚ := B / A
            let qb : ℚ := C / A
            have hqa : qa ≠ 0 := div_ne_zero hB hA
            have hqb : qb ≠ 0 := div_ne_zero hC hA
            have hnorm : y ^ N + algebraMap ℚ K3 qa * y ^ R + algebraMap ℚ K3 qb = 0 := by
              have hqa_eq : algebraMap ℚ K3 qa =
                  algebraMap ℚ K3 B / algebraMap ℚ K3 A := by
                dsimp [qa]
                rw [map_div₀]
              have hqb_eq : algebraMap ℚ K3 qb =
                  algebraMap ℚ K3 C / algebraMap ℚ K3 A := by
                dsimp [qb]
                rw [map_div₀]
              rw [hqa_eq, hqb_eq]
              have hA' : algebraMap ℚ K3 A ≠ 0 := hmap_ne A hA
              have hBm : algebraMap ℚ K3 A *
                  (algebraMap ℚ K3 B / algebraMap ℚ K3 A) = algebraMap ℚ K3 B := by
                field_simp [hA']
              have hCm : algebraMap ℚ K3 A *
                  (algebraMap ℚ K3 C / algebraMap ℚ K3 A) = algebraMap ℚ K3 C := by
                field_simp [hA']
              have hmul : algebraMap ℚ K3 A *
                  (y ^ N + algebraMap ℚ K3 B / algebraMap ℚ K3 A * y ^ R +
                    algebraMap ℚ K3 C / algebraMap ℚ K3 A) = 0 := by
                calc
                  algebraMap ℚ K3 A *
                      (y ^ N + algebraMap ℚ K3 B / algebraMap ℚ K3 A * y ^ R +
                        algebraMap ℚ K3 C / algebraMap ℚ K3 A)
                      = algebraMap ℚ K3 A * y ^ N +
                          (algebraMap ℚ K3 A *
                            (algebraMap ℚ K3 B / algebraMap ℚ K3 A)) * y ^ R +
                          algebraMap ℚ K3 A *
                            (algebraMap ℚ K3 C / algebraMap ℚ K3 A) := by ring
                  _ = algebraMap ℚ K3 A * y ^ N + algebraMap ℚ K3 B * y ^ R +
                        algebraMap ℚ K3 C := by rw [hBm, hCm]
                  _ = 0 := hsub
              exact (mul_eq_zero.mp hmul).resolve_left hA'
            let qz : ℚ := -qa / qb
            let z : K3 := algebraMap ℚ K3 qz * y ^ R
            let t : ℚ := qz ^ N * qb ^ R
            have hqz : qz ≠ 0 := div_ne_zero (neg_ne_zero.mpr hqa) hqb
            have htQ : t ≠ 0 := mul_ne_zero (pow_ne_zero N hqz) (pow_ne_zero R hqb)
            let tp : ℚ_[3] := algebraMap ℚ ℚ_[3] t
            have htp : tp ≠ 0 := by
              intro h
              apply htQ
              exact (algebraMap ℚ ℚ_[3]).injective (by simpa [tp] using h)
            have hz_sub : z - 1 = algebraMap ℚ K3 qb⁻¹ * y ^ N := by
              have hqbK : algebraMap ℚ K3 qb ≠ 0 := hmap_ne qb hqb
              have hqz_map : algebraMap ℚ K3 qz =
                  - algebraMap ℚ K3 qa / algebraMap ℚ K3 qb := by
                dsimp [qz]
                rw [map_div₀, map_neg]
              have hyN : y ^ N = -(algebraMap ℚ K3 qa) * y ^ R - algebraMap ℚ K3 qb := by
                linear_combination hnorm
              rw [hyN]
              dsimp [z]
              rw [hqz_map, map_inv₀]
              field_simp [hqbK]
            have hz_eq : z ^ N = algebraMap ℚ_[3] K3 tp * (z - 1) ^ R := by
              have hyN_eq : y ^ N = algebraMap ℚ K3 qb * (z - 1) := by
                rw [hz_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hqb, map_one, one_mul]
              calc
                z ^ N = (algebraMap ℚ K3 qz) ^ N * (y ^ R) ^ N := by
                  dsimp [z]
                  rw [mul_pow]
                _ = (algebraMap ℚ K3 qz) ^ N * (y ^ N) ^ R := by
                  rw [← pow_mul, mul_comm R N, pow_mul]
                _ = (algebraMap ℚ K3 qz) ^ N *
                      (algebraMap ℚ K3 qb * (z - 1)) ^ R := by rw [hyN_eq]
                _ = (algebraMap ℚ K3 qz) ^ N * (algebraMap ℚ K3 qb) ^ R *
                      (z - 1) ^ R := by
                  rw [mul_pow]
                  ring
                _ = algebraMap ℚ K3 t * (z - 1) ^ R := by
                  dsimp [t]
                  rw [map_mul, map_pow, map_pow]
                _ = algebraMap ℚ_[3] K3 tp * (z - 1) ^ R := by
                  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[3] K3 t]
            have hzfix : (σ ^ 3) z = z :=
              local_claim hσ hRpos hRN hcop htp hz_eq
            have hrat : ∀ q : ℚ, (σ ^ 3) (algebraMap ℚ K3 q) = algebraMap ℚ K3 q := by
              intro q
              rw [IsScalarTower.algebraMap_apply ℚ ℚ_[3] K3 q]
              exact (σ ^ 3).commutes (algebraMap ℚ ℚ_[3] q)
            have hyRfix : (σ ^ 3) (y ^ R) = y ^ R := by
              have hqzK : algebraMap ℚ K3 qz ≠ 0 := hmap_ne qz hqz
              have h := hzfix
              dsimp [z] at h
              rw [map_mul, hrat qz] at h
              exact mul_left_cancel₀ hqzK h
            have hyN_eq : y ^ N = - algebraMap ℚ K3 qa * y ^ R - algebraMap ℚ K3 qb := by
              linear_combination hnorm
            have hyNfix : (σ ^ 3) (y ^ N) = y ^ N := by
              calc
                (σ ^ 3) (y ^ N)
                    = (σ ^ 3) ((- algebraMap ℚ K3 qa) * y ^ R - algebraMap ℚ K3 qb) := by
                        rw [hyN_eq]
                _ = (- algebraMap ℚ K3 qa) * ((σ ^ 3) (y ^ R)) - algebraMap ℚ K3 qb := by
                        rw [map_sub, map_mul, map_neg, hrat qa, hrat qb]
                _ = y ^ N := by
                        rw [hyRfix, hyN_eq]
            have hbez : (1 : ℤ) = (N : ℤ) * Nat.gcdA N R + (R : ℤ) * Nat.gcdB N R := by
              have h := Nat.gcd_eq_gcd_ab N R
              rw [hcop.gcd_eq_one] at h
              exact h
            have hy_eq : y = (y ^ N) ^ (Nat.gcdA N R) * (y ^ R) ^ (Nat.gcdB N R) := by
              calc
                y = y ^ (1 : ℤ) := (zpow_one y).symm
                _ = y ^ ((N : ℤ) * Nat.gcdA N R + (R : ℤ) * Nat.gcdB N R) := by rw [← hbez]
                _ = (y ^ ((N : ℤ) * Nat.gcdA N R)) *
                      (y ^ ((R : ℤ) * Nat.gcdB N R)) := by
                      rw [zpow_add₀ hy0]
                _ = (y ^ N) ^ (Nat.gcdA N R) * (y ^ R) ^ (Nat.gcdB N R) := by
                      rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
            have hyfix : (σ ^ 3) y = y := by
              calc
                (σ ^ 3) y = (σ ^ 3) ((y ^ N) ^ (Nat.gcdA N R) *
                      (y ^ R) ^ (Nat.gcdB N R)) := by
                        conv_lhs => rw [hy_eq]
                _ = ((σ ^ 3) (y ^ N)) ^ (Nat.gcdA N R) *
                      ((σ ^ 3) (y ^ R)) ^ (Nat.gcdB N R) := by
                        rw [map_mul, map_zpow₀, map_zpow₀]
                _ = (y ^ N) ^ (Nat.gcdA N R) * (y ^ R) ^ (Nat.gcdB N R) := by
                        rw [hyNfix, hyRfix]
                _ = y := hy_eq.symm
            have hyfix_x : (σ ^ 3) (x ^ g) = x ^ g := by simpa [y] using hyfix
            let ζ : K3 := (σ ^ 3) x / x
            have hζpow : ζ ^ g = 1 := by
              have hpow : ((σ ^ 3) x) ^ g = x ^ g := by
                rw [← map_pow, hyfix_x]
              dsimp [ζ]
              rw [div_pow, hpow, div_self (pow_ne_zero g hx0)]
            refine ⟨ζ, ⟨g, hgpos, hζpow⟩, ?_⟩
            dsimp [ζ]
            field_simp [hx0]

/-- `σ ∈ R` fixes roots of unity, hence so does `σ^3`. -/
theorem pow_fixes_rootsOfUnity {σ : Gal3} (hσ : σ ∈ Rsub) (m : ℕ) {ζ : K3} {k : ℕ}
    (hk : 0 < k) (hζ : ζ ^ k = 1) : (σ ^ m) ζ = ζ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    show (σ ^ m) (σ ζ) = ζ
    rw [hσ.1.2 ζ k hk hζ, ih]

/-- The cubes of two elements of `R` commute on every trinomial root. -/
theorem cubes_commute_on_roots {σ τ : Gal3} (hσ : σ ∈ Rsub) (hτ : τ ∈ Rsub) {x : K3}
    (hx : x ∈ TrinomialRoots K3) : (σ ^ 3) ((τ ^ 3) x) = (τ ^ 3) ((σ ^ 3) x) := by
  obtain ⟨ζσ, ⟨kσ, hkσ, hζσ⟩, hσx⟩ := R_cube_acts_by_root_of_unity hσ hx
  obtain ⟨ζτ, ⟨kτ, hkτ, hζτ⟩, hτx⟩ := R_cube_acts_by_root_of_unity hτ hx
  rw [hτx, hσx, map_mul, map_mul, pow_fixes_rootsOfUnity hσ 3 hkτ hζτ, hσx,
    pow_fixes_rootsOfUnity hτ 3 hkσ hζσ, hτx]
  ring

/-- … hence on all of `Tloc`: the set where two ring endomorphisms agree is a subfield. -/
theorem cubes_commute_on_Tloc {σ τ : Gal3} (hσ : σ ∈ Rsub) (hτ : τ ∈ Rsub) {x : K3}
    (hx : x ∈ Tloc) : (σ ^ 3) ((τ ^ 3) x) = (τ ^ 3) ((σ ^ 3) x) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact cubes_commute_on_roots hσ hτ hy
  | algebraMap q =>
    have h1 : ∀ (ρ : Gal3) (q : ℚ), ρ (algebraMap ℚ K3 q) = algebraMap ℚ K3 q := fun ρ q => by
      simp
    simp only [h1]
  | add a b _ _ iha ihb => simp only [map_add, iha, ihb]
  | inv a _ iha => simp only [map_inv₀, iha]
  | mul a b _ _ iha ihb => simp only [map_mul, iha, ihb]

/-! ## 4. §§7–10: the witness, the group `W`, and the surjection `R ↠ W` -/

/-- Witness data in `K3`: `θ` root of `X^3 + 2X - 1`, `α^9 = θ`, `ζ` a primitive 9th root of
unity, `ω` a primitive cube root of unity, `β_i^3 = 1 + ζ^i α`. -/
structure Wit where
  θ : K3
  α : K3
  ζ : K3
  ω : K3
  β : ZMod 9 → K3
  hθ : θ ^ 3 + 2 * θ - 1 = 0
  hα : α ^ 9 = θ
  hζ : IsPrimitiveRoot ζ 9
  hω : IsPrimitiveRoot ω 3
  hωζ : ω = ζ ^ 3
  hβ : ∀ i : ZMod 9, β i ^ 3 = 1 + ζ ^ i.val * α

/-- PKG-5 (easy). Witness data exists (`K3` is algebraically closed of characteristic `0`).
We choose `ω = ζ^3`. -/
theorem exists_wit : Nonempty Wit := by
  classical
  have hdeg : (X ^ 3 + 2 * X - 1 : K3[X]).degree ≠ 0 := by
    have h : (X ^ 3 + 2 * X - 1 : K3[X]).degree = 3 := by compute_degree!
    rw [h]
    norm_num
  obtain ⟨θ, hθroot⟩ := IsAlgClosed.exists_root (X ^ 3 + 2 * X - 1 : K3[X]) hdeg
  have hθ : θ ^ 3 + 2 * θ - 1 = 0 := by
    simpa [Polynomial.IsRoot] using hθroot
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq θ (by norm_num : 0 < 9)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K3 9
  let ω : K3 := ζ ^ 3
  have hω : IsPrimitiveRoot ω 3 :=
    hζ.pow (by norm_num : 0 < 9) (by norm_num : 9 = 3 * 3)
  have hβex : ∀ i : ZMod 9, ∃ b : K3, b ^ 3 = 1 + ζ ^ i.val * α := fun i =>
    IsAlgClosed.exists_pow_nat_eq (1 + ζ ^ i.val * α) (by norm_num : 0 < 3)
  let β : ZMod 9 → K3 := fun i => Classical.choose (hβex i)
  have hβ : ∀ i : ZMod 9, β i ^ 3 = 1 + ζ ^ i.val * α := fun i =>
    Classical.choose_spec (hβex i)
  exact ⟨{ θ := θ, α := α, ζ := ζ, ω := ω, β := β, hθ := hθ, hα := hα, hζ := hζ, hω := hω, hωζ := rfl, hβ := hβ }⟩

/-- The 27 roots of `fb` over `D = Q_3(θ)`: `ω^k β_i`. -/
noncomputable def Wit.root (W : Wit) (p : ZMod 9 × ZMod 3) : K3 := W.ω ^ p.2.val * W.β p.1

/-- PKG-5 (easy algebra). They are roots of `fb`: `x^3 - 1 = ζ^i α`, and
`f(ζ^i α) = α^27 + 2 α^9 - 1 = θ^3 + 2θ - 1 = 0`. -/
theorem Wit.aeval_root (W : Wit) (p : ZMod 9 × ZMod 3) :
    Polynomial.aeval (W.root p) fb = 0 := by
  have hz3 : W.root p ^ 3 - 1 = W.ζ ^ p.1.val * W.α := by
    unfold Wit.root
    rw [mul_pow, ← pow_mul, mul_comm p.2.val 3, pow_mul, W.hω.pow_eq_one, one_pow, one_mul,
      W.hβ p.1]
    ring
  have hz9 : (W.root p ^ 3 - 1) ^ 9 = W.θ := by
    rw [hz3, mul_pow]
    have hζ9 : (W.ζ ^ p.1.val) ^ 9 = 1 := by
      rw [← pow_mul, show p.1.val * 9 = 9 * p.1.val by ring, pow_mul,
        W.hζ.pow_eq_one, one_pow]
    rw [hζ9, one_mul, W.hα]
  rw [show fb = f.comp (X ^ 3 - 1 : ℚ[X]) from fb_eq_comp, Polynomial.aeval_comp]
  rw [show (Polynomial.aeval (W.root p) (X ^ 3 - 1 : ℚ[X])) = W.root p ^ 3 - 1 by simp]
  rw [show f = g.comp (X ^ 9 : ℚ[X]) from f_eq_comp, Polynomial.aeval_comp]
  rw [show (Polynomial.aeval (W.root p ^ 3 - 1) (X ^ 9 : ℚ[X])) = (W.root p ^ 3 - 1) ^ 9 by simp]
  rw [hz9]
  unfold g
  simpa [Polynomial.aeval_def] using W.hθ

/-- PKG-5 (easy-moderate). The 27 roots are pairwise distinct (`θ ≠ -1`, `θ ≠ 0`, `ζ`
primitive, `ω` primitive). -/
theorem Wit.root_injective (W : Wit) : Function.Injective W.root := by
  have hroot3 : ∀ r : ZMod 9 × ZMod 3, W.root r ^ 3 = 1 + W.ζ ^ r.1.val * W.α := by
    intro r
    unfold Wit.root
    rw [mul_pow, ← pow_mul, mul_comm r.2.val 3, pow_mul, W.hω.pow_eq_one, one_pow,
      one_mul, W.hβ r.1]
  have hθne : W.θ ≠ -1 := by
    intro h
    have hh := W.hθ
    rw [h] at hh
    norm_num at hh
  have hαne : W.α ≠ 0 := by
    intro h
    have hθ0 : W.θ = 0 := by
      rw [← W.hα, h, zero_pow (by norm_num)]
    have hh := W.hθ
    rw [hθ0] at hh
    norm_num at hh
  have hβne : ∀ i : ZMod 9, W.β i ≠ 0 := by
    intro i h0
    have hsi : W.ζ ^ i.val * W.α = -1 := by
      have h := W.hβ i
      rw [h0, zero_pow (by norm_num)] at h
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h.symm
    have hpow := congrArg (fun x : K3 => x ^ 9) hsi
    rw [mul_pow] at hpow
    have hz9 : (W.ζ ^ i.val) ^ 9 = 1 := by
      rw [← pow_mul, show i.val * 9 = 9 * i.val by ring, pow_mul, W.hζ.pow_eq_one, one_pow]
    rw [hz9, one_mul, W.hα] at hpow
    norm_num at hpow
    exact hθne hpow
  intro p q hpq
  have h3 : W.ζ ^ p.1.val * W.α = W.ζ ^ q.1.val * W.α := by
    have hc := congrArg (fun x : K3 => x ^ 3) hpq
    rw [hroot3 p, hroot3 q] at hc
    exact add_left_cancel hc
  have hζeq : W.ζ ^ p.1.val = W.ζ ^ q.1.val := mul_right_cancel₀ hαne h3
  have hival : p.1.val = q.1.val :=
    W.hζ.pow_inj (ZMod.val_lt p.1) (ZMod.val_lt q.1) hζeq
  have hi : p.1 = q.1 := ZMod.val_injective 9 hival
  have hkeq : W.ω ^ p.2.val = W.ω ^ q.2.val := by
    unfold Wit.root at hpq
    rw [hi] at hpq
    exact mul_right_cancel₀ (hβne q.1) hpq
  have hkval : p.2.val = q.2.val :=
    W.hω.pow_inj (ZMod.val_lt p.2) (ZMod.val_lt q.2) hkeq
  have hk : p.2 = q.2 := ZMod.val_injective 3 hkval
  exact Prod.ext hi hk

/-- Action of `(s, e) ∈ C_9 ⋉ C_3^9` on the 27 labels `(i, k)`: rotate blocks by `s`, shift
inside block `i` by `e i`.  Matches `σ (ω^k β_i) = ω^{k + e_i} β_{i+s}`. -/
def Wact (s : ZMod 9) (e : ZMod 9 → ZMod 3) : Equiv.Perm (ZMod 9 × ZMod 3) where
  toFun p := (p.1 + s, p.2 + e p.1)
  invFun p := (p.1 - s, p.2 - e (p.1 - s))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- The group `W = C_3^9 ⋊ C_9`, realised as a set of permutations of the 27 roots. -/
def Wset : Set (Equiv.Perm (ZMod 9 × ZMod 3)) := {p | ∃ s e, p = Wact s e}

lemma Wact_mul (s t : ZMod 9) (e f : ZMod 9 → ZMod 3) :
    Wact s e * Wact t f = Wact (s + t) (fun i => f i + e (i + t)) := by
  ext p
  · simp [Wact, Equiv.Perm.mul_apply]
    abel
  · simp [Wact, Equiv.Perm.mul_apply]
    abel

lemma Wact_inv (s : ZMod 9) (e : ZMod 9 → ZMod 3) :
    (Wact s e)⁻¹ = Wact (-s) (fun i => -e (i - s)) := by
  ext p
  · simp [Wact]
    abel
  · simp [Wact]
    abel

lemma Wact_one : (1 : Equiv.Perm (ZMod 9 × ZMod 3)) = Wact 0 0 := by
  ext p <;> simp [Wact]

lemma Wact_eq_iff (s t : ZMod 9) (e f : ZMod 9 → ZMod 3) :
    Wact s e = Wact t f ↔ s = t ∧ e = f := by
  constructor
  · intro h
    have h00 := congrArg (fun p => p (0, 0)) h
    simp only [Wact, Equiv.coe_fn_mk, Prod.mk.injEq, zero_add] at h00
    refine ⟨h00.1, ?_⟩
    funext i
    have hi := congrArg (fun p => p (i, 0)) h
    simp only [Wact, Equiv.coe_fn_mk, Prod.mk.injEq, zero_add] at hi
    exact hi.2
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The subgroup `W` of the permutation group on the 27 labels. -/
noncomputable def Wsub : Subgroup (Equiv.Perm (ZMod 9 × ZMod 3)) where
  carrier := Wset
  one_mem' := ⟨0, 0, Wact_one⟩
  mul_mem' := by
    rintro _ _ ⟨s, e, rfl⟩ ⟨t, f, rfl⟩
    exact ⟨s + t, fun i => f i + e (i + t), Wact_mul s t e f⟩
  inv_mem' := by
    rintro _ ⟨s, e, rfl⟩
    exact ⟨-s, fun i => -e (i - s), Wact_inv s e⟩

lemma mem_Wsub_iff {p : Equiv.Perm (ZMod 9 × ZMod 3)} : p ∈ Wsub ↔ p ∈ Wset := Iff.rfl

lemma Wsub_card : Nat.card Wsub = 3 ^ 11 := by
  let F : ZMod 9 × (ZMod 9 → ZMod 3) → Wsub :=
    fun q => ⟨Wact q.1 q.2, ⟨q.1, q.2, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨s, e⟩ ⟨t, f⟩ h
      have h' : Wact s e = Wact t f := congrArg Subtype.val h
      have h'' := (Wact_eq_iff s t e f).mp h'
      exact Prod.ext h''.1 h''.2
    · rintro ⟨p, hp⟩
      rcases hp with ⟨s, e, hpe⟩
      refine ⟨(s, e), ?_⟩
      exact Subtype.ext hpe.symm
  have hcard : Nat.card Wsub = Nat.card (ZMod 9 × (ZMod 9 → ZMod 3)) :=
    (Nat.card_congr (Equiv.ofBijective F hF)).symm
  rw [hcard]
  simp [Nat.card_eq_fintype_card, Fintype.card_fun]

lemma Wsub_isPGroup : IsPGroup 3 Wsub := by
  have h : Nat.card Wsub ∣ 3 ^ 11 := ⟨1, by rw [Wsub_card, mul_one]⟩
  exact IsPGroup.of_card_dvd_pow h

/-- PROVED (finite check, the paper's “`s^3` and `(as)^3` do not commute”):
`W` contains `p, q` whose cubes do not commute. -/
theorem Wset_cubes_noncommute :
    ∃ p ∈ Wset, ∃ q ∈ Wset, p ^ 3 * q ^ 3 ≠ q ^ 3 * p ^ 3 := by
  refine ⟨Wact 1 (fun i => if i = 0 then 1 else 0), ⟨_, _, rfl⟩, Wact 1 0, ⟨_, _, rfl⟩, ?_⟩
  decide +kernel

/-- Characters of `W`: the block shift mod `3` and the sum of the internal shifts. -/
def chi1 (p : Equiv.Perm (ZMod 9 × ZMod 3)) : ZMod 3 :=
  ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) (p (0, 0)).1

/-- Sum of internal shifts. -/
def chi2 (p : Equiv.Perm (ZMod 9 × ZMod 3)) : ZMod 3 := ∑ i : ZMod 9, (p (i, 0)).2

lemma chi1_Wact (s : ZMod 9) (e : ZMod 9 → ZMod 3) :
    chi1 (Wact s e) = ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) s := by
  simp [chi1, Wact]

lemma chi2_Wact (s : ZMod 9) (e : ZMod 9 → ZMod 3) :
    chi2 (Wact s e) = ∑ i : ZMod 9, e i := by
  simp [chi2, Wact]

lemma chi2_Wact_add (s t : ZMod 9) (e f : ZMod 9 → ZMod 3) :
    (∑ i : ZMod 9, (fun i => f i + e (i + t)) i) =
      (∑ i : ZMod 9, e i) + (∑ i : ZMod 9, f i) := by
  rw [Finset.sum_add_distrib]
  have hs : (∑ i : ZMod 9, e (i + t)) = ∑ i : ZMod 9, e i :=
    Fintype.sum_equiv (Equiv.addRight t) (fun i => e (i + t)) e (fun i => rfl)
  rw [hs, add_comm]

lemma chi1_hom_mul (p q : Wsub) :
    chi1 (p * q : Equiv.Perm (ZMod 9 × ZMod 3)) =
      chi1 (p : Equiv.Perm (ZMod 9 × ZMod 3)) + chi1 (q : Equiv.Perm (ZMod 9 × ZMod 3)) := by
  rcases p.2 with ⟨s, e, hpe⟩
  rcases q.2 with ⟨t, f, hqf⟩
  rw [hpe, hqf]
  change chi1 (Wact s e * Wact t f) = chi1 (Wact s e) + chi1 (Wact t f)
  rw [Wact_mul, chi1_Wact, chi1_Wact, chi1_Wact]
  change ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) _ = _
  rw [map_add]

lemma chi2_hom_mul (p q : Wsub) :
    chi2 (p * q : Equiv.Perm (ZMod 9 × ZMod 3)) =
      chi2 (p : Equiv.Perm (ZMod 9 × ZMod 3)) + chi2 (q : Equiv.Perm (ZMod 9 × ZMod 3)) := by
  rcases p.2 with ⟨s, e, hpe⟩
  rcases q.2 with ⟨t, f, hqf⟩
  rw [hpe, hqf]
  change chi2 (Wact s e * Wact t f) = chi2 (Wact s e) + chi2 (Wact t f)
  rw [Wact_mul, chi2_Wact, chi2_Wact, chi2_Wact]
  exact chi2_Wact_add s t e f

def baseW (e : ZMod 9 → ZMod 3) : Wsub := ⟨Wact 0 e, ⟨0, e, rfl⟩⟩

def gW : Wsub := ⟨Wact 1 0, ⟨1, 0, rfl⟩⟩

lemma baseW_mul (e f : ZMod 9 → ZMod 3) : baseW e * baseW f = baseW (e + f) := by
  apply Subtype.ext
  change Wact 0 e * Wact 0 f = Wact 0 (e + f)
  rw [Wact_mul]
  apply (Wact_eq_iff _ _ _ _).mpr
  constructor
  · simp
  · funext i
    simp [add_comm]

lemma baseW_zero : baseW 0 = 1 := by
  apply Subtype.ext
  change Wact 0 0 = (1 : Equiv.Perm (ZMod 9 × ZMod 3))
  exact Wact_one.symm

lemma gW_pow (n : ℕ) : ((gW ^ n : Wsub) : Equiv.Perm (ZMod 9 × ZMod 3)) =
    Wact (n : ZMod 9) 0 := by
  induction n with
  | zero => simpa using Wact_one
  | succ n ih =>
      rw [pow_succ]
      change ((gW ^ n : Wsub) : Equiv.Perm (ZMod 9 × ZMod 3)) *
        (gW : Equiv.Perm (ZMod 9 × ZMod 3)) = _
      rw [ih]
      change Wact (n : ZMod 9) 0 * Wact 1 0 = _
      rw [Wact_mul]
      apply (Wact_eq_iff _ _ _ _).mpr
      constructor
      · push_cast
        ring
      · funext i
        simp

lemma elem_eq_gW_pow_base (s : ZMod 9) (e : ZMod 9 → ZMod 3) :
    (⟨Wact s e, ⟨s, e, rfl⟩⟩ : Wsub) = gW ^ s.val * baseW e := by
  apply Subtype.ext
  change Wact s e = ((gW ^ s.val : Wsub) : Equiv.Perm (ZMod 9 × ZMod 3)) * (baseW e : Equiv.Perm _)
  rw [gW_pow]
  change Wact s e = Wact (s.val : ZMod 9) 0 * Wact 0 e
  rw [Wact_mul]
  apply (Wact_eq_iff _ _ _ _).mpr
  constructor
  · simp [ZMod.natCast_zmod_val]
  · funext i
    simp

lemma gW_conj_base (e : ZMod 9 → ZMod 3) :
    gW * baseW e * gW⁻¹ = baseW (fun i => e (i - 1)) := by
  apply Subtype.ext
  change (Wact 1 0 * Wact 0 e) * (Wact 1 0)⁻¹ = Wact 0 (fun i => e (i - 1))
  rw [Wact_inv]
  change (Wact 1 0 * Wact 0 e) * Wact (-1) (fun i => -(0 : ZMod 9 → ZMod 3) (i - 1)) = _
  rw [Wact_mul]
  change Wact (1 + 0) (fun i => e i + (0 : ZMod 9 → ZMod 3) (i + 0)) *
    Wact (-1) (fun i => -(0 : ZMod 9 → ZMod 3) (i - 1)) = _
  rw [Wact_mul]
  apply (Wact_eq_iff _ _ _ _).mpr
  constructor
  · simp
  · funext i
    simp
    ring

lemma hom_Wsub_eq_combo (φ : Wsub →* Multiplicative (ZMod 3)) :
    ∃ a b : ZMod 3, ∀ x : Wsub,
      (φ x).toAdd = a * chi1 x.val + b * chi2 x.val := by
  let ψ : (ZMod 9 → ZMod 3) →+ ZMod 3 := {
    toFun := fun e => (φ (baseW e)).toAdd
    map_zero' := by
      have hb : baseW (0 : ZMod 9 → ZMod 3) = 1 := baseW_zero
      change (φ (baseW 0)).toAdd = 0
      rw [hb, map_one]
      simp
    map_add' := by
      intro e f
      have hw : baseW (e + f) = baseW e * baseW f := (baseW_mul e f).symm
      change (φ (baseW (e + f))).toAdd = (φ (baseW e)).toAdd + (φ (baseW f)).toAdd
      rw [hw, map_mul]
      simp
  }
  let L : (ZMod 9 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := ψ.toZModLinearMap 3
  have hLapp : ∀ e : ZMod 9 → ZMod 3, L e = (φ (baseW e)).toAdd := fun e => rfl
  let bvec : ZMod 9 → (ZMod 9 → ZMod 3) := fun i j => if j = i then 1 else 0
  have hdecomp : ∀ e : ZMod 9 → ZMod 3, e = ∑ i : ZMod 9, e i • bvec i := by
    intro e
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bvec]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : (j = i) = False := by
        simp [Ne.symm hij]
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hlin : ∀ e : ZMod 9 → ZMod 3, L e = ∑ i : ZMod 9, e i * L (bvec i) := by
    intro e
    conv_lhs => rw [hdecomp e]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    simp [smul_eq_mul]
  have hinv : ∀ e : ZMod 9 → ZMod 3, L (fun i => e (i - 1)) = L e := by
    intro e
    have hconj := congrArg φ (gW_conj_base e)
    rw [map_mul, map_mul, map_inv] at hconj
    have h2 : φ (baseW (fun i => e (i - 1))) = φ (baseW e) := by
      rw [← hconj]
      simp [mul_assoc, mul_comm, mul_left_comm]
    rw [hLapp, hLapp]
    exact congrArg Multiplicative.toAdd h2
  have hstep : ∀ i : ZMod 9, L (bvec (i + 1)) = L (bvec i) := by
    intro i
    have hvec : bvec (i + 1) = (fun j => bvec i (j - 1)) := by
      funext j
      simp only [bvec]
      have hiff : (j = i + 1) ↔ (j - 1 = i) := by
        rw [sub_eq_iff_eq_add]
      by_cases h : j = i + 1
      · have h' : j - 1 = i := hiff.mp h
        simp [h, h']
      · have h' : j - 1 ≠ i := fun hh => h (hiff.mpr hh)
        simp [h, h']
    rw [hvec]
    exact hinv (bvec i)
  have hconst : ∀ i : ZMod 9, L (bvec i) = L (bvec 0) := by
    intro i
    have hnat : ∀ n : ℕ, L (bvec (n : ZMod 9)) = L (bvec 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Nat.cast_succ]
          exact (hstep (n : ZMod 9)).trans ih
    simpa [ZMod.natCast_zmod_val] using hnat i.val
  have hbase : ∀ e : ZMod 9 → ZMod 3, L e = L (bvec 0) * ∑ i : ZMod 9, e i := by
    intro e
    rw [hlin e]
    calc
      (∑ i : ZMod 9, e i * L (bvec i)) = ∑ i : ZMod 9, e i * L (bvec 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hconst i]
      _ = (∑ i : ZMod 9, e i) * L (bvec 0) := by rw [Finset.sum_mul]
      _ = L (bvec 0) * (∑ i : ZMod 9, e i) := by rw [mul_comm]
  let a : ZMod 3 := (φ gW).toAdd
  let b : ZMod 3 := L (bvec 0)
  refine ⟨a, b, ?_⟩
  intro x
  rcases x with ⟨p, hp⟩
  rcases hp with ⟨s, e, hpe⟩
  subst p
  change (φ (⟨Wact s e, ⟨s, e, rfl⟩⟩ : Wsub)).toAdd =
    a * chi1 (Wact s e) + b * chi2 (Wact s e)
  rw [chi1_Wact, chi2_Wact]
  have hx : (⟨Wact s e, ⟨s, e, rfl⟩⟩ : Wsub) = gW ^ s.val * baseW e :=
    elem_eq_gW_pow_base s e
  rw [hx, map_mul]
  change (φ (gW ^ s.val)).toAdd + (φ (baseW e)).toAdd = _
  have hpow : (φ (gW ^ s.val)).toAdd = (s.val : ZMod 3) * a := by
    rw [map_pow, toAdd_pow]
    simp [a, nsmul_eq_mul]
  rw [hpow, ← hLapp e, hbase e]
  change (s.val : ZMod 3) * a + L (bvec 0) * ∑ i, e i =
    a * ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) s + L (bvec 0) * ∑ i, e i
  have hcast : (s.val : ZMod 3) = ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) s := by
    simp [ZMod.castHom_apply]
  rw [hcast]
  ring

lemma isPGroup_coatom_normal_index_three {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 3 G) {M : Subgroup G} (hM : IsCoatom M) :
    M.Normal ∧ M.index = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Group.IsNilpotent G := hG.isNilpotent
  have hnc : NormalizerCondition G := normalizerCondition_of_isNilpotent
  have hMnorm : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M hnc hM
  haveI : M.Normal := hMnorm
  let Q := G ⧸ M
  haveI hPQ : IsPGroup 3 Q := hG.to_quotient M
  haveI : Finite Q := inferInstance
  have hnt : Nontrivial Q := by
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ M := by
      by_contra h
      push_neg at h
      have hall : ∀ x : G, x ∈ M := h
      exact hM.1 ((Subgroup.eq_top_iff' M).mpr hall)
    refine ⟨1, (g : Q), ?_⟩
    intro hEq
    apply hg
    exact (QuotientGroup.eq_one_iff (N := M) (x := g)).mp hEq.symm
  haveI hSimple : IsSimpleGroup Q := by
    refine { exists_pair_ne := hnt.exists_pair_ne, eq_bot_or_eq_top_of_normal := ?_ }
    intro H hHnorm
    let K := H.comap (QuotientGroup.mk' M)
    have hMK : M ≤ K := QuotientGroup.le_comap_mk' M H
    have hKcases : K = M ∨ K = ⊤ := by
      by_cases htop : K = ⊤
      · exact Or.inr htop
      · left
        by_contra hne
        exact htop (hM.2 K (lt_of_le_of_ne hMK (Ne.symm hne)))
    have hsurj : Function.Surjective (QuotientGroup.mk' M) := QuotientGroup.mk'_surjective M
    rcases hKcases with hKM | hKtop
    · left
      have hbot : Subgroup.comap (QuotientGroup.mk' M) (⊥ : Subgroup Q) = M := by
        ext x
        simp [Subgroup.mem_comap]
      apply Subgroup.comap_injective hsurj
      change K = Subgroup.comap (QuotientGroup.mk' M) (⊥ : Subgroup Q)
      exact hKM.trans hbot.symm
    · right
      apply Subgroup.comap_injective hsurj
      change K = Subgroup.comap (QuotientGroup.mk' M) (⊤ : Subgroup Q)
      rw [hKtop, Subgroup.comap_top]
  haveI : Group.IsNilpotent Q := hPQ.isNilpotent
  have hcomm : ∀ a b : Q, a * b = b * a :=
    IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
  haveI : IsMulCommutative Q := IsMulCommutative.of_comm hcomm
  have hprime : (Nat.card Q).Prime :=
    (Group.is_simple_iff_prime_card (α := Q)).mp hSimple
  obtain ⟨n, hn⟩ := hPQ.exists_card_eq
  have hcard : Nat.card Q = 3 :=
    Nat.prime_eq_prime_of_dvd_pow hprime Nat.prime_three (by rw [hn])
  exact ⟨hMnorm, by rw [Subgroup.index_eq_card M, hcard]⟩

lemma exists_hom_ker_of_coatom {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 3 G) {M : Subgroup G} (hM : IsCoatom M) :
    ∃ φ : G →* Multiplicative (ZMod 3), ∀ x : G, φ x = 1 ↔ x ∈ M := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hMN := (isPGroup_coatom_normal_index_three hG hM).1
  have hMi := (isPGroup_coatom_normal_index_three hG hM).2
  haveI : M.Normal := hMN
  let Q := G ⧸ M
  have hcard : Nat.card Q = 3 := by
    rw [← Subgroup.index_eq_card M, hMi]
  have hcard3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    simp
  letI : IsCyclic Q := isCyclic_of_prime_card hcard
  letI : IsCyclic (Multiplicative (ZMod 3)) := isCyclic_of_prime_card hcard3
  let e : Q ≃* Multiplicative (ZMod 3) := mulEquivOfCyclicCardEq (hcard.trans hcard3.symm)
  let φ : G →* Multiplicative (ZMod 3) :=
    e.toMonoidHom.comp (QuotientGroup.mk' M)
  refine ⟨φ, ?_⟩
  intro x
  constructor
  · intro h
    have h1 : (QuotientGroup.mk' M x) = 1 := by
      apply e.injective
      calc
        e (QuotientGroup.mk' M x) = φ x := rfl
        _ = 1 := h
        _ = e 1 := by simp
    exact (QuotientGroup.eq_one_iff (N := M) (x := x)).mp h1
  · intro hx
    have h1 : (QuotientGroup.mk' M x) = 1 :=
      (QuotientGroup.eq_one_iff (N := M) (x := x)).mpr hx
    simp [φ, h1]

/-- PKG-6 (finite group theory, Frattini).  A subgroup of `W` on which the two characters
`chi1, chi2` are jointly onto `C_3 × C_3` is all of `W`.  (`W` is a finite 3-group;
`Hom(W, C_3) = C_3^2` is spanned by `chi1, chi2` because all base coordinates are
conjugate; a proper subgroup of a finite 3-group lies in a maximal, hence normal index-3,
subgroup, i.e. in the kernel of a nonzero homomorphism to `C_3`.) -/
theorem W_generated (H : Subgroup (Equiv.Perm (ZMod 9 × ZMod 3)))
    (hH : ∀ p ∈ H, p ∈ Wset) (hchi : ∀ a b : ZMod 3, ∃ p ∈ H, chi1 p = a ∧ chi2 p = b) :
    ∀ p ∈ Wset, p ∈ H := by
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨p0, hp0W, hp0H⟩
  haveI : Finite Wsub := Nat.finite_of_card_ne_zero (by rw [Wsub_card]; norm_num)
  haveI : Finite (Subgroup Wsub) := by infer_instance
  let K : Subgroup Wsub := H.comap Wsub.subtype
  have hKne : K ≠ ⊤ := by
    intro htop
    have hp0K : (⟨p0, hp0W⟩ : Wsub) ∈ K := by
      rw [htop]
      trivial
    exact hp0H (by
      change p0 ∈ H at hp0K
      exact hp0K)
  have hfin : ({M : Subgroup Wsub | K ≤ M ∧ M ≠ ⊤}).Finite := Set.toFinite _
  have hmemK : K ∈ ({M : Subgroup Wsub | K ≤ M ∧ M ≠ ⊤} : Set _) := ⟨le_rfl, hKne⟩
  obtain ⟨M, hKM, hMmax⟩ := Set.Finite.exists_le_maximal hfin hmemK
  have hMcoat : IsCoatom M := by
    refine ⟨hMmax.1.2, ?_⟩
    intro N hMNlt
    by_contra hNtop
    have hMN : M ≤ N := le_of_lt hMNlt
    have hNmem : K ≤ N ∧ N ≠ ⊤ := ⟨hKM.trans hMN, hNtop⟩
    exact (not_lt_of_ge (hMmax.2 hNmem hMN)) hMNlt
  obtain ⟨φ, hφker⟩ := exists_hom_ker_of_coatom Wsub_isPGroup hMcoat
  obtain ⟨a, b, hcombo⟩ := hom_Wsub_eq_combo φ
  have hnotzero : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨ha, hb⟩ := h
    obtain ⟨g, hg⟩ : ∃ g : Wsub, g ∉ M := by
      by_contra hnotmem
      push_neg at hnotmem
      exact hMcoat.1 ((Subgroup.eq_top_iff' M).mpr hnotmem)
    have hgφ : φ g ≠ 1 := fun h1 => hg ((hφker g).mp h1)
    have hc := hcombo g
    rw [ha, hb] at hc
    simp at hc
    apply hgφ
    have hhc := congrArg Multiplicative.ofAdd hc
    simpa using hhc
  have hφ_H : ∀ p (hp : p ∈ H), φ (⟨p, hH p hp⟩ : Wsub) = 1 := by
    intro p hp
    apply (hφker _).mpr
    exact hKM (by
      change (⟨p, hH p hp⟩ : Wsub).val ∈ H
      exact hp)
  rcases hnotzero with ha | hb
  · obtain ⟨p, hp, hc1, hc2⟩ := hchi 1 0
    have hphi := hφ_H p hp
    have hc := hcombo (⟨p, hH p hp⟩ : Wsub)
    rw [hphi, hc1, hc2] at hc
    simp at hc
    exact ha hc.symm
  · obtain ⟨p, hp, hc1, hc2⟩ := hchi 0 1
    have hphi := hφ_H p hp
    have hc := hcombo (⟨p, hH p hp⟩ : Wsub)
    rw [hphi, hc1, hc2] at hc
    simp at hc
    exact hb hc.symm

/-! ### The arithmetic of `D = Q_3(θ)` (§§7–9) -/

/-- Maximal unramified extension of `Q_3` inside `K3`: generated by roots of unity of order
prime to `3`. -/
noncomputable def Qur : IntermediateField ℚ_[3] K3 :=
  IntermediateField.adjoin ℚ_[3] {z : K3 | ∃ n : ℕ, 0 < n ∧ ¬ 3 ∣ n ∧ z ^ n = 1}

/-- `D = Q_3(θ)`. -/
noncomputable def Wit.D (W : Wit) : IntermediateField ℚ_[3] K3 :=
  IntermediateField.adjoin ℚ_[3] {W.θ}

lemma Wit.exists_sqrt_neg_59_D (W : Wit) :
    ∃ s ∈ W.D, s ^ 2 = -59 := by
  obtain ⟨sQ, hsQ⟩ := exists_sqrt_neg_59_Q3
  refine ⟨algebraMap ℚ_[3] K3 sQ, W.D.algebraMap_mem sQ, ?_⟩
  have h59 : algebraMap ℚ_[3] K3 (59 : ℚ_[3]) = (59 : K3) :=
    (map_ofNat (algebraMap ℚ_[3] K3) 59).symm
  calc
    (algebraMap ℚ_[3] K3 sQ) ^ 2 = algebraMap ℚ_[3] K3 (sQ ^ 2) := by rw [map_pow]
    _ = algebraMap ℚ_[3] K3 (-59 : ℚ_[3]) := by rw [hsQ]
    _ = -59 := by rw [map_neg, h59]

/-- `θ` viewed as an element of `D = Q_3(θ)`. -/
noncomputable def Wit.thetaD (W : Wit) : W.D :=
  ⟨W.θ, IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)⟩

lemma Wit.thetaD_cubic (W : Wit) :
    W.thetaD ^ 3 + 2 * W.thetaD - 1 = 0 := by
  apply Subtype.ext
  change (W.θ : K3) ^ 3 + 2 * W.θ - 1 = 0
  exact W.hθ

/-- The norm-one subring of `D = Q_3(θ)` (the integral elements for the standard norm). -/
noncomputable def Wit.DInt (W : Wit) : Subring W.D where
  carrier := {x | nrm (x : K3) ≤ 1}
  zero_mem' := by
    change nrm ((0 : W.D) : K3) ≤ 1
    rw [nrm_eq_norm]
    simp
  one_mem' := by
    change nrm ((1 : W.D) : K3) ≤ 1
    rw [nrm_eq_norm]
    norm_num
  add_mem' := by
    intro a b ha hb
    change nrm ((a : K3) + (b : K3)) ≤ 1
    change nrm (a : K3) ≤ 1 at ha
    change nrm (b : K3) ≤ 1 at hb
    rw [nrm_eq_norm] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  mul_mem' := by
    intro a b ha hb
    change nrm ((a : K3) * (b : K3)) ≤ 1
    change nrm (a : K3) ≤ 1 at ha
    change nrm (b : K3) ≤ 1 at hb
    rw [nrm_eq_norm] at ha hb ⊢
    rw [norm_mul]
    have ha0 : 0 ≤ ‖(b : K3)‖ := norm_nonneg _
    exact mul_le_one₀ ha ha0 hb
  neg_mem' := by
    intro a ha
    change nrm (-(a : K3)) ≤ 1
    change nrm (a : K3) ≤ 1 at ha
    rw [nrm_eq_norm] at ha ⊢
    rw [norm_neg]
    exact ha

/-- The maximal ideal of `DInt`: elements of norm strictly less than one. -/
noncomputable def Wit.DMax (W : Wit) : Ideal W.DInt where
  carrier := {x | nrm ((x : W.DInt) : K3) < 1}
  zero_mem' := by
    change nrm ((0 : W.DInt) : K3) < 1
    rw [nrm_eq_norm]
    norm_num
  add_mem' := by
    intro a b ha hb
    change nrm ((a : K3) + (b : K3)) < 1
    change nrm (a : K3) < 1 at ha
    change nrm (b : K3) < 1 at hb
    rw [nrm_eq_norm] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' := by
    intro a x hx
    change nrm ((a : K3) * (x : K3)) < 1
    have ha : nrm (a : K3) ≤ 1 := a.2
    change nrm (x : K3) < 1 at hx
    rw [nrm_eq_norm] at hx ha ⊢
    rw [norm_mul]
    have hx0 : 0 ≤ ‖(x : K3)‖ := norm_nonneg _
    calc
      ‖(a : K3)‖ * ‖(x : K3)‖ ≤ 1 * ‖(x : K3)‖ :=
        mul_le_mul_of_nonneg_right ha hx0
      _ = ‖(x : K3)‖ := one_mul _
      _ < 1 := hx

lemma Wit.mem_DMax_iff {W : Wit} {x : W.DInt} :
    x ∈ W.DMax ↔ nrm ((x : W.DInt) : K3) < 1 := Iff.rfl

lemma Wit.mem_DInt_iff {W : Wit} {x : W.DInt} :
    nrm ((x : W.DInt) : K3) ≤ 1 := x.2

noncomputable def Wit.DIntToK3 (W : Wit) : W.DInt →+* K3 :=
  (W.D.val).toRingHom.comp W.DInt.subtype

lemma Wit.DInt_coe_nat (W : Wit) (n : ℕ) :
    (((n : W.DInt) : W.D) : K3) = (n : K3) := by
  change Wit.DIntToK3 W (n : W.DInt) = (n : K3)
  exact map_natCast (Wit.DIntToK3 W) n

lemma Wit.nrm_algebraMap_Q3_le_one (W : Wit) (q : ℚ_[3]) (hq : ‖q‖ ≤ 1) :
    nrm (algebraMap ℚ_[3] K3 q) ≤ 1 := by
  change spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 q) ≤ 1
  rw [spectralNorm_extends]
  exact hq

noncomputable def Wit.z3DInt (W : Wit) (a : ℤ_[3]) : W.DInt :=
  ⟨algebraMap ℚ_[3] W.D (a : ℚ_[3]), by
    change spectralNorm ℚ_[3] K3
      (algebraMap ℚ_[3] K3 (a : ℚ_[3])) ≤ 1
    rw [spectralNorm_extends]
    exact a.2
  ⟩

lemma Wit.z3DInt_coe_WD (W : Wit) (a : ℤ_[3]) :
    ((W.z3DInt a : W.DInt) : W.D) = algebraMap ℤ_[3] W.D a := by
  change algebraMap ℚ_[3] W.D (a : ℚ_[3]) = algebraMap ℤ_[3] W.D a
  rw [IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] W.D a]
  rfl

lemma Wit.z3DInt_coe_K3 (W : Wit) (a : ℤ_[3]) :
    ((W.z3DInt a : W.DInt) : K3) = algebraMap ℚ_[3] K3 (a : ℚ_[3]) := rfl

lemma Wit.z3DInt_add (W : Wit) (a b : ℤ_[3]) :
    W.z3DInt (a + b) = W.z3DInt a + W.z3DInt b := by
  apply Subtype.ext
  change algebraMap ℤ_[3] W.D (a + b) =
    ((W.z3DInt a : W.DInt) : W.D) + ((W.z3DInt b : W.DInt) : W.D)
  rw [W.z3DInt_coe_WD, W.z3DInt_coe_WD, map_add]

lemma Wit.z3DInt_mul (W : Wit) (a b : ℤ_[3]) :
    W.z3DInt (a * b) = W.z3DInt a * W.z3DInt b := by
  apply Subtype.ext
  change algebraMap ℤ_[3] W.D (a * b) =
    ((W.z3DInt a : W.DInt) : W.D) * ((W.z3DInt b : W.DInt) : W.D)
  rw [W.z3DInt_coe_WD, W.z3DInt_coe_WD, map_mul]

lemma Wit.z3DInt_one (W : Wit) :
    W.z3DInt 1 = (1 : W.DInt) := by
  apply Subtype.ext
  rw [W.z3DInt_coe_WD]
  exact map_one (algebraMap ℤ_[3] W.D)

lemma Wit.z3DInt_zero (W : Wit) :
    W.z3DInt 0 = (0 : W.DInt) := by
  apply Subtype.ext
  rw [W.z3DInt_coe_WD]
  exact map_zero (algebraMap ℤ_[3] W.D)

lemma Wit.z3DInt_neg (W : Wit) (a : ℤ_[3]) :
    W.z3DInt (-a) = -W.z3DInt a := by
  apply Subtype.ext
  change algebraMap ℤ_[3] W.D (-a) = -((W.z3DInt a : W.DInt) : W.D)
  rw [W.z3DInt_coe_WD, map_neg]

lemma Wit.z3DInt_sub (W : Wit) (a b : ℤ_[3]) :
    W.z3DInt (a - b) = W.z3DInt a - W.z3DInt b := by
  rw [sub_eq_add_neg, W.z3DInt_add, W.z3DInt_neg, sub_eq_add_neg]

lemma Wit.z3DInt_natCast (W : Wit) (n : ℕ) :
    W.z3DInt (n : ℤ_[3]) = (n : W.DInt) := by
  apply Subtype.ext
  change algebraMap ℤ_[3] W.D (n : ℤ_[3]) = ((n : W.DInt) : W.D)
  rw [map_natCast]
  rfl

lemma Wit.DMax_isMaximal (W : Wit) : (W.DMax).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    have h1' : nrm (((1 : W.DInt) : W.D) : K3) < 1 := h1
    change nrm (1 : K3) < 1 at h1'
    rw [nrm_eq_norm, norm_one] at h1'
    norm_num at h1'
  · intro J x hle hx_not hxJ
    have hxle : nrm ((x : W.DInt) : K3) ≤ 1 := x.2
    have hxge : ¬ nrm ((x : W.DInt) : K3) < 1 := hx_not
    have hxnorm : nrm ((x : W.DInt) : K3) = 1 := by
      have : 1 ≤ nrm ((x : W.DInt) : K3) := le_of_not_gt hxge
      exact le_antisymm hxle this
    have hxne : ((x : W.DInt) : W.D) ≠ 0 := by
      intro hx0
      have hx0K : ((x : W.DInt) : K3) = 0 := congrArg (fun z : W.D => (z : K3)) hx0
      have hzero : nrm ((x : W.DInt) : K3) = 0 := by
        rw [hx0K, nrm_eq_norm]
        simp
      rw [hzero] at hxnorm
      norm_num at hxnorm
    have hxneK : ((x : W.DInt) : K3) ≠ 0 := by
      simpa using hxne
    let yD : W.D := ((x : W.DInt) : W.D)⁻¹
    have hyDnorm : nrm (yD : K3) ≤ 1 := by
      change nrm ((((x : W.DInt) : W.D) : K3)⁻¹) ≤ 1
      rw [nrm_eq_norm, norm_inv]
      have hxnormR : ‖(((x : W.DInt) : W.D) : K3)‖ = 1 := by
        rw [← nrm_eq_norm]
        exact hxnorm
      rw [hxnormR]
      norm_num
    let y : W.DInt := ⟨yD, hyDnorm⟩
    have hxy : x * y = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      change (((x : W.DInt) : W.D) : K3) * ((((x : W.DInt) : W.D)⁻¹) : K3) = 1
      exact mul_inv_cancel₀ hxneK
    rw [← hxy]
    exact J.mul_mem_right y hxJ

instance (W : Wit) : (W.DMax).IsMaximal := Wit.DMax_isMaximal W

/-- The residue field `W.DInt ⧸ W.DMax` of `D = Q_3(θ)`. -/
noncomputable abbrev Wit.resField (W : Wit) : Type := W.DInt ⧸ W.DMax

noncomputable instance (W : Wit) : Field (Wit.resField W) :=
  Ideal.Quotient.field W.DMax

lemma Wit.three_mem_DMax (W : Wit) : (3 : W.DInt) ∈ W.DMax := by
  change nrm (((3 : W.DInt) : W.D) : K3) < 1
  have h3eq : (((3 : W.DInt) : W.D) : K3) =
      algebraMap ℚ_[3] K3 (3 : ℚ_[3]) := by
    change (3 : K3) = (3 : K3)
    rfl
  rw [h3eq]
  rw [nrm_eq_norm]
  exact (show spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 (3 : ℚ_[3])) < 1 by
    rw [spectralNorm_extends]
    have h : ‖((3 : ℕ) : ℚ_[3])‖ < 1 := by
      rw [Padic.norm_natCast_lt_one_iff]
    simpa using h)

lemma Wit.resField_charP_three (W : Wit) : CharP (Wit.resField W) 3 := by
  have hzero : (3 : Wit.resField W) = 0 := by
    change (3 : W.DInt ⧸ W.DMax) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr W.three_mem_DMax
  exact (CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 3)).mpr hzero

instance (W : Wit) : CharP (Wit.resField W) 3 := W.resField_charP_three

noncomputable instance (W : Wit) : Algebra (ZMod 3) (Wit.resField W) :=
  ZMod.algebra (Wit.resField W) 3

lemma Wit.nrm_theta_le_one (W : Wit) : nrm W.θ ≤ 1 := by
  rw [nrm_eq_norm]
  have h2 : ‖(2 : K3)‖ = 1 := by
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
  by_contra hnot
  have hr : 1 < ‖W.θ‖ := lt_of_not_ge hnot
  have hθ3 : W.θ ^ 3 = 1 - 2 * W.θ := by linear_combination W.hθ
  have hmax : max (1 : ℝ) ‖W.θ‖ = ‖W.θ‖ := max_eq_right (le_of_lt hr)
  have hle : ‖W.θ‖ ^ 3 ≤ max (1 : ℝ) ‖W.θ‖ := by
    calc
      ‖W.θ‖ ^ 3 = ‖((W.θ ^ 3 : K3))‖ := by rw [norm_pow]
      _ = ‖(1 : K3) - 2 * W.θ‖ := by rw [hθ3]
      _ = ‖(1 : K3) + (-(2 * W.θ))‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖(1 : K3)‖ ‖(-(2 * W.θ))‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖(2 : K3) * W.θ‖ := by rw [norm_one, norm_neg]
      _ = max 1 (‖(2 : K3)‖ * ‖W.θ‖) := by rw [norm_mul]
      _ = max 1 ‖W.θ‖ := by rw [h2, one_mul]
  rw [hmax] at hle
  have hsq : 1 < ‖W.θ‖ ^ 2 := by nlinarith [hr]
  have hcube : ‖W.θ‖ < ‖W.θ‖ ^ 3 := by
    have hpos : 0 < ‖W.θ‖ := by linarith
    have hmul := mul_lt_mul_of_pos_left hsq hpos
    nlinarith [hmul, show ‖W.θ‖ ^ 3 = ‖W.θ‖ * ‖W.θ‖ ^ 2 by ring]
  linarith

lemma Wit.nrm_theta_eq_one (W : Wit) : nrm W.θ = 1 := by
  have hle := W.nrm_theta_le_one
  rw [nrm_eq_norm] at hle ⊢
  apply le_antisymm hle
  by_contra hnot
  have hrlt : ‖W.θ‖ < 1 := lt_of_not_ge hnot
  have hθsum : W.θ ^ 3 + 2 * W.θ = 1 := by linear_combination W.hθ
  have h2 : ‖(2 : K3)‖ = 1 := by
    rw [← nrm_eq_norm]
    exact nrm_two
  have hle1 : (1 : ℝ) ≤ max (‖W.θ‖ ^ 3) ‖W.θ‖ := by
    calc
      (1 : ℝ) = ‖(1 : K3)‖ := by rw [norm_one]
      _ = ‖W.θ ^ 3 + 2 * W.θ‖ := by rw [← hθsum]
      _ ≤ max ‖W.θ ^ 3‖ ‖(2 : K3) * W.θ‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _ = max (‖W.θ‖ ^ 3) ‖W.θ‖ := by rw [norm_pow, norm_mul, h2, one_mul]
  have hcube : ‖W.θ‖ ^ 3 < 1 :=
    pow_lt_one₀ (norm_nonneg _) hrlt (by norm_num : (3 : ℕ) ≠ 0)
  have hmax : max (‖W.θ‖ ^ 3) ‖W.θ‖ < 1 := max_lt hcube hrlt
  linarith

lemma Wit.nrm_one_add_theta_eq_one (W : Wit) : nrm (1 + W.θ) = 1 := by
  rw [nrm_eq_norm]
  have hθnorm : ‖W.θ‖ = 1 := by
    rw [← nrm_eq_norm]
    exact W.nrm_theta_eq_one
  apply le_antisymm
  · calc
      ‖(1 : K3) + W.θ‖ ≤ max ‖(1 : K3)‖ ‖W.θ‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [norm_one, hθnorm, max_self]
  · by_contra hnot
    have hu_lt : ‖(1 : K3) + W.θ‖ < 1 := lt_of_not_ge hnot
    let u : K3 := 1 + W.θ
    have hu_eq : u = 1 + W.θ := rfl
    have h4eq : (4 : K3) = u ^ 3 - 3 * u ^ 2 + 5 * u := by
      dsimp [u]
      linear_combination -W.hθ
    have h4norm : ‖(4 : K3)‖ = 1 := by
      rw [← nrm_eq_norm]
      exact nrm_four
    have h3norm : ‖(3 : K3)‖ < 1 := by
      rw [← nrm_eq_norm]
      exact nrm_three_lt_one
    have h5norm : ‖(5 : K3)‖ = 1 := by
      rw [← nrm_eq_norm]
      exact nrm_five
    have hu3 : ‖u ^ 3‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hu_lt (by norm_num : (3 : ℕ) ≠ 0)
    have hu2le : ‖u ^ 2‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (le_of_lt hu_lt)
    have hterm2 : ‖-(3 * u ^ 2)‖ < 1 := by
      rw [norm_neg, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h3norm hu2le
    have hterm3 : ‖5 * u‖ < 1 := by
      rw [norm_mul]
      have hu := hu_eq
      rw [hu_eq]
      change ‖(5 : K3)‖ * ‖u‖ < 1
      rw [h5norm, one_mul]
      exact hu_lt
    have hsum1 : ‖u ^ 3 + (-(3 * u ^ 2))‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu3 hterm2)
    have hsum2 : ‖(u ^ 3 + (-(3 * u ^ 2))) + 5 * u‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hsum1 hterm3)
    have h4lt : ‖(4 : K3)‖ < 1 := by
      rw [h4eq]
      simpa [sub_eq_add_neg, add_assoc] using hsum2
    linarith

/-- `θ` as an element of the integer subring `DInt`. -/
noncomputable def Wit.thetaInt (W : Wit) : W.DInt :=
  ⟨⟨W.θ, IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)⟩, W.nrm_theta_le_one⟩

/-- The residue class of `θ` in the residue field of `D`. -/
noncomputable def Wit.thetaRes (W : Wit) : Wit.resField W :=
  Ideal.Quotient.mk W.DMax W.thetaInt

/-- The integral representative of `θ^i (1 + θ)^j` in `DInt`. -/
noncomputable def Wit.aInt (W : Wit) (i j : ℕ) : W.DInt :=
  W.thetaInt ^ i * (1 + W.thetaInt) ^ j

lemma Wit.aInt_val (W : Wit) (i j : ℕ) :
    ((W.aInt i j : W.DInt) : K3) = W.θ ^ i * (1 + W.θ) ^ j := by
  simp [Wit.aInt, Wit.thetaInt, map_mul, map_pow, map_add, map_one]

lemma Wit.aRes_eq (W : Wit) (i j : ℕ) :
    Ideal.Quotient.mk W.DMax (W.aInt i j) =
      W.thetaRes ^ i * (1 + W.thetaRes) ^ j := by
  change Ideal.Quotient.mk W.DMax
    (W.thetaInt ^ i * (1 + W.thetaInt) ^ j) = _
  simp [Wit.thetaRes, map_mul, map_pow, map_add, map_one]

lemma Wit.nrm_a_eq_one (W : Wit) (i j : ℕ) :
    nrm (W.θ ^ i * (1 + W.θ) ^ j) = 1 := by
  rw [nrm_eq_norm, norm_mul, norm_pow, norm_pow]
  have hθ : ‖W.θ‖ = 1 := by
    rw [← nrm_eq_norm]
    exact W.nrm_theta_eq_one
  have h1θ : ‖1 + W.θ‖ = 1 := by
    rw [← nrm_eq_norm]
    exact W.nrm_one_add_theta_eq_one
  rw [hθ, h1θ]
  norm_num

lemma fixes_Qur {σ : Gal3} (hσ : σ ∈ Rsub) {z : K3} (hz : z ∈ Qur) : σ z = z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
      rcases hy with ⟨n, hn, hndvd, hy1⟩
      exact hσ.1.2 y n hn hy1
  | algebraMap q => exact σ.commutes q
  | add a b ha hb iha ihb => rw [map_add, iha, ihb]
  | inv a ha iha => rw [map_inv₀, iha]
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb]

lemma fixes_Qur_of_Vsub {σ : Gal3} (hσ : σ ∈ Vsub) {z : K3} (hz : z ∈ Qur) : σ z = z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
      rcases hy with ⟨n, hn, hndvd, hy1⟩
      exact (mem_Vsub.mp hσ).2 y n hn hy1
  | algebraMap q => exact σ.commutes q
  | add a b ha hb iha ihb => rw [map_add, iha, ihb]
  | inv a ha iha => rw [map_inv₀, iha]
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb]

lemma conj_mem_Vsub {g σ : Gal3} (hσ : σ ∈ Vsub) : g * σ * g⁻¹ ∈ Vsub := by
  rw [mem_Vsub] at hσ ⊢
  constructor
  · intro x hx
    have hy : g⁻¹ x ≠ 0 := by
      intro h0
      apply hx
      have h := congrArg (fun z => g z) h0
      simpa using h
    have hwild : nrm (σ (g⁻¹ x) / (g⁻¹ x) - 1) < 1 := hσ.1 (g⁻¹ x) hy
    have heq : (g * σ * g⁻¹) x / x - 1 =
        g (σ (g⁻¹ x) / (g⁻¹ x) - 1) := by
      change g (σ (g⁻¹ x)) / x - 1 =
        g (σ (g⁻¹ x) / (g⁻¹ x) - 1)
      have hx' : x = g (g⁻¹ x) := by simp
      rw [hx']
      simp [map_sub, map_div₀]
    rw [heq, nrm_sigma]
    exact hwild
  · intro z n hn hz
    have hz' : (g⁻¹ z) ^ n = 1 := by
      calc
        (g⁻¹ z) ^ n = g⁻¹ (z ^ n) := by rw [map_pow]
        _ = g⁻¹ 1 := by rw [hz]
        _ = 1 := map_one _
    have hfix := hσ.2 (g⁻¹ z) n hn hz'
    change g (σ (g⁻¹ z)) = z
    rw [hfix]
    simp

/-- Cube roots `c_θ = α^3` of `θ` and `c_1 = ∏ β_i` of `1 + θ`
(`∏_i (1 + ζ^i α) = 1 + α^9`). -/
noncomputable def Wit.cθ (W : Wit) : K3 := W.α ^ 3

/-- Cube root of `1 + θ`. -/
noncomputable def Wit.c1 (W : Wit) : K3 := ∏ i : ZMod 9, W.β i

lemma Wit.theta_ne_zero (W : Wit) : W.θ ≠ 0 := by
  intro h
  have hh := W.hθ
  rw [h] at hh
  norm_num at hh

lemma Wit.theta_ne_neg_one (W : Wit) : W.θ ≠ -1 := by
  intro h
  have hh := W.hθ
  rw [h] at hh
  norm_num at hh

lemma Wit.alpha_ne_zero (W : Wit) : W.α ≠ 0 := by
  intro h
  apply W.theta_ne_zero
  rw [← W.hα, h]
  simp

lemma Wit.cθ_ne_zero (W : Wit) : W.cθ ≠ 0 := by
  intro h
  apply W.alpha_ne_zero
  have h3 : W.α ^ 3 = 0 := by simpa [Wit.cθ] using h
  exact (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp h3

lemma Wit.beta_ne_zero (W : Wit) (i : ZMod 9) : W.β i ≠ 0 := by
  intro hβ0
  have h1 : W.ζ ^ i.val * W.α = -1 := by
    have h := W.hβ i
    rw [hβ0] at h
    have h0 : (0 : K3) = 1 + W.ζ ^ i.val * W.α := by simpa using h
    linear_combination -h0
  have hpow : (W.ζ ^ i.val * W.α) ^ 9 = W.θ := by
    rw [mul_pow, W.hα]
    have hζ9 : (W.ζ ^ i.val) ^ 9 = 1 := by
      rw [← pow_mul]
      have h : i.val * 9 = 9 * i.val := by ring
      rw [h, pow_mul, W.hζ.pow_eq_one, one_pow]
    rw [hζ9, one_mul]
  have hneg : (W.ζ ^ i.val * W.α) ^ 9 = (-1 : K3) ^ 9 := by rw [h1]
  rw [hpow] at hneg
  norm_num at hneg
  exact W.theta_ne_neg_one hneg

lemma Wit.c1_ne_zero (W : Wit) : W.c1 ≠ 0 := by
  change (∏ i : ZMod 9, W.β i) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => W.beta_ne_zero i)

lemma Wit.omega_pow_add (W : Wit) (x y : ZMod 3) :
    W.ω ^ (x + y).val = W.ω ^ x.val * W.ω ^ y.val := by
  rw [← pow_add]
  have hmod : (x + y).val ≡ x.val + y.val [MOD 3] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp [ZMod.natCast_zmod_val]
  exact pow_eq_pow_of_modEq hmod W.hω.pow_eq_one

lemma Wit.zeta_pow_add (W : Wit) (x y : ZMod 9) :
    W.ζ ^ (x + y).val = W.ζ ^ x.val * W.ζ ^ y.val := by
  rw [← pow_add]
  have hmod : (x + y).val ≡ x.val + y.val [MOD 9] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp [ZMod.natCast_zmod_val]
  exact pow_eq_pow_of_modEq hmod W.hζ.pow_eq_one

lemma Wit.omega_prod_val (W : Wit) {ι : Type*} (t : Finset ι) (f : ι → ZMod 3) :
    (∏ i ∈ t, W.ω ^ (f i).val) = W.ω ^ (∑ i ∈ t, f i).val := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      rw [← W.omega_pow_add (f a) (∑ i ∈ t, f i)]

lemma Wit.zeta_pow_eq_zmod (W : Wit) {a b : ℕ} (h : W.ζ ^ a = W.ζ ^ b) :
    (a : ZMod 9) = (b : ZMod 9) := by
  have ha : W.ζ ^ a = W.ζ ^ (a % 9) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq a 9).symm W.hζ.pow_eq_one
  have hb : W.ζ ^ b = W.ζ ^ (b % 9) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq b 9).symm W.hζ.pow_eq_one
  have hres : W.ζ ^ (a % 9) = W.ζ ^ (b % 9) := by
    rw [← ha, h, hb]
  have hmodval : a % 9 = b % 9 :=
    W.hζ.pow_inj (Nat.mod_lt a (by norm_num)) (Nat.mod_lt b (by norm_num)) hres
  exact (ZMod.natCast_eq_natCast_iff a b 9).mpr hmodval

lemma Wit.prod_one_add_zeta (W : Wit) :
    (∏ i : ZMod 9, (1 + W.ζ ^ i.val * W.α)) = 1 + W.α ^ 9 := by
  have hpoly := X_pow_sub_C_eq_prod (R := K3) W.hζ (α := W.α) (a := W.α ^ 9)
    (by norm_num : 0 < 9) rfl
  have heval := congrArg (Polynomial.eval (-1 : K3)) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_mul] at heval
  have hrange : (∏ i ∈ Finset.range 9, (-1 - W.ζ ^ i * W.α)) = -1 - W.α ^ 9 := by
    have h := heval.symm
    norm_num at h
    exact h
  have hZtoRange : (∏ i : ZMod 9, (1 + W.ζ ^ i.val * W.α)) =
      ∏ i ∈ Finset.range 9, (1 + W.ζ ^ i * W.α) := by
    refine Finset.prod_bij (s := Finset.univ) (t := Finset.range 9)
      (f := fun i : ZMod 9 => 1 + W.ζ ^ i.val * W.α)
      (g := fun i : ℕ => 1 + W.ζ ^ i * W.α)
      (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a _ b _ h
      exact ZMod.val_injective 9 h
    · intro b hb
      refine ⟨(b : ZMod 9), Finset.mem_univ _, ?_⟩
      exact ZMod.val_cast_of_lt (Finset.mem_range.mp hb)
    · intro a _
      rfl
  have hneg : (∏ i ∈ Finset.range 9, (1 + W.ζ ^ i * W.α)) =
      -∏ i ∈ Finset.range 9, (-1 - W.ζ ^ i * W.α) := by
    have hfac : ∀ i ∈ Finset.range 9,
        (1 + W.ζ ^ i * W.α) = -( -1 - W.ζ ^ i * W.α) := by
      intro i hi; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_neg, Finset.card_range]
    norm_num
  rw [hZtoRange, hneg, hrange]
  ring

lemma Wit.c1_pow_three (W : Wit) : W.c1 ^ 3 = 1 + W.θ := by
  have hc1 : W.c1 ^ 3 = ∏ i : ZMod 9, W.β i ^ 3 := by
    change (∏ i : ZMod 9, W.β i) ^ 3 = ∏ i : ZMod 9, W.β i ^ 3
    rw [Finset.prod_pow]
  have hprod : (∏ i : ZMod 9, W.β i ^ 3) =
      ∏ i : ZMod 9, (1 + W.ζ ^ i.val * W.α) := by
    apply Finset.prod_congr rfl
    intro i _
    exact W.hβ i
  rw [hc1, hprod, W.prod_one_add_zeta, ← W.hα]

/-- PKG-7 (bookkeeping).  The two characters of `ρ σ` are the cube-root characters:
`σ c_θ = ω^{chi1} c_θ`, `σ c_1 = ω^{chi2} c_1`. -/
theorem R_char_formulas (W : Wit) (ρ : Rsub →* Equiv.Perm (ZMod 9 × ZMod 3))
    (hρ : ∀ (σ : Rsub) p, (σ : Gal3) (W.root p) = W.root (ρ σ p)) (σ : Rsub) :
    (σ : Gal3) W.cθ = W.ω ^ (chi1 (ρ σ)).val * W.cθ ∧
    (σ : Gal3) W.c1 = W.ω ^ (chi2 (ρ σ)).val * W.c1 := by
  let p : Equiv.Perm (ZMod 9 × ZMod 3) := ρ σ
  let s : ZMod 9 := (p (0, 0)).1
  let e : ZMod 9 → ZMod 3 := fun j => (p (j, 0)).2
  have hσζ : (σ : Gal3) W.ζ = W.ζ :=
    σ.2.1.2 W.ζ 9 (by norm_num) W.hζ.pow_eq_one
  have hβ0 : (σ : Gal3) (W.β 0) =
      W.ω ^ (p (0, 0)).2.val * W.β (p (0, 0)).1 := by
    simpa [p, Wit.root] using hρ σ (0, 0)
  have hαeq : (σ : Gal3) W.α = W.ζ ^ s.val * W.α := by
    have hL : ((σ : Gal3) (W.β 0)) ^ 3 = 1 + (σ : Gal3) W.α := by
      rw [← map_pow, W.hβ 0]
      simp [hσζ]
    have hR : (W.ω ^ (p (0, 0)).2.val * W.β (p (0, 0)).1) ^ 3 =
        1 + W.ζ ^ s.val * W.α := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, W.hω.pow_eq_one, one_pow, one_mul,
        W.hβ (p (0, 0)).1]
    have hE : 1 + (σ : Gal3) W.α = 1 + W.ζ ^ s.val * W.α := by
      rw [← hL, hβ0, hR]
    exact add_left_cancel hE
  have hβj : ∀ j : ZMod 9, (σ : Gal3) (W.β j) =
      W.ω ^ (p (j, 0)).2.val * W.β (p (j, 0)).1 := by
    intro j
    simpa [p, Wit.root] using hρ σ (j, 0)
  have hcoord1 : ∀ j : ZMod 9, (p (j, 0)).1 = j + s := by
    intro j
    have hL : ((σ : Gal3) (W.β j)) ^ 3 =
        1 + W.ζ ^ j.val * (σ : Gal3) W.α := by
      rw [← map_pow, W.hβ j, map_add, map_one, map_mul, map_pow, hσζ]
    have hR : (W.ω ^ (p (j, 0)).2.val * W.β (p (j, 0)).1) ^ 3 =
        1 + W.ζ ^ (p (j, 0)).1.val * W.α := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, W.hω.pow_eq_one, one_pow, one_mul,
        W.hβ (p (j, 0)).1]
    have hE : 1 + W.ζ ^ j.val * (σ : Gal3) W.α =
        1 + W.ζ ^ (p (j, 0)).1.val * W.α := by
      rw [← hL, hβj j, hR]
    have hE' : W.ζ ^ j.val * (σ : Gal3) W.α =
        W.ζ ^ (p (j, 0)).1.val * W.α := add_left_cancel hE
    rw [hαeq] at hE'
    have hz : W.ζ ^ j.val * W.ζ ^ s.val = W.ζ ^ (p (j, 0)).1.val := by
      apply mul_right_cancel₀ W.alpha_ne_zero
      calc
        (W.ζ ^ j.val * W.ζ ^ s.val) * W.α =
            W.ζ ^ j.val * (W.ζ ^ s.val * W.α) := by ring
        _ = W.ζ ^ (p (j, 0)).1.val * W.α := hE'
    rw [← pow_add] at hz
    have hcast := W.zeta_pow_eq_zmod hz
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at hcast
    exact hcast.symm
  have hp_act : ∀ (j : ZMod 9) (k : ZMod 3), p (j, k) = (j + s, k + e j) := by
    intro j k
    have hroot_jk := hρ σ (j, k)
    have hL : (σ : Gal3) (W.root (j, k)) = W.root (j + s, k + e j) := by
      simp only [Wit.root]
      rw [map_mul]
      have hfix : (σ : Gal3) (W.ω ^ k.val) = W.ω ^ k.val := by
        apply σ.2.1.2 (W.ω ^ k.val) 3 (by norm_num)
        rw [← pow_mul, mul_comm, pow_mul, W.hω.pow_eq_one, one_pow]
      rw [hfix, hβj j, hcoord1 j]
      dsimp only [e]
      rw [W.omega_pow_add k (p (j, 0)).2]
      ring
    have hinj := W.root_injective (hL.symm.trans hroot_jk)
    exact hinj.symm
  have hp : p = Wact s e := by
    apply Equiv.ext
    rintro ⟨j, k⟩
    exact hp_act j k
  have hchi1 : chi1 p = ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) s := by
    rw [hp]
    simp [chi1, Wact, s]
  have hchi2 : chi2 p = ∑ j : ZMod 9, e j := by
    rw [hp]
    simp [chi2, Wact]
  have hα_cθ : (σ : Gal3) W.cθ = W.ω ^ s.val * W.cθ := by
    change (σ : Gal3) (W.α ^ 3) = _
    rw [map_pow, hαeq, mul_pow]
    congr 1
    rw [← pow_mul, show s.val * 3 = 3 * s.val by ring, pow_mul, W.hωζ.symm]
  have hβj' : ∀ j : ZMod 9, (σ : Gal3) (W.β j) =
      W.ω ^ (e j).val * W.β (j + s) := by
    intro j
    have h := hβj j
    rw [hcoord1 j] at h
    exact h
  have hωs : W.ω ^ s.val = W.ω ^ (chi1 p).val := by
    apply pow_eq_pow_of_modEq _ W.hω.pow_eq_one
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [ZMod.natCast_zmod_val]
    rw [hchi1]
    exact (ZMod.natCast_val s).symm
  have hσc1 : (σ : Gal3) W.c1 = W.ω ^ (chi2 p).val * W.c1 := by
    change (σ : Gal3) (∏ j : ZMod 9, W.β j) = _
    rw [map_prod]
    have hprod : (∏ j : ZMod 9, (σ : Gal3) (W.β j)) =
        ∏ j : ZMod 9, (W.ω ^ (e j).val * W.β (j + s)) := by
      apply Finset.prod_congr rfl
      intro j _
      exact hβj' j
    rw [hprod, Finset.prod_mul_distrib]
    have hωprod : (∏ j : ZMod 9, W.ω ^ (e j).val) = W.ω ^ (∑ j : ZMod 9, e j).val := by
      simpa using W.omega_prod_val Finset.univ e
    have hshift : (∏ j : ZMod 9, W.β (j + s)) = ∏ j : ZMod 9, W.β j := by
      simpa [add_comm] using (Equiv.prod_comp (Equiv.addRight s) W.β)
    rw [hωprod, hshift, ← hchi2]
    change W.ω ^ (chi2 p).val * (∏ j : ZMod 9, W.β j) = _
    rfl
  exact ⟨by rw [hα_cθ, hωs], by simpa [Wit.c1] using hσc1⟩


/-- PKG-9 (§7, injectivity).  `V` detects cube roots over a finite unramified field:
if `a ∈ D` is not a cube in `D` and `c^3 = a` then some `σ ∈ V` moves `c`.
Proof: `X^3 - a` irreducible over `D`; `D(μ_3)/D` is totally tamely ramified
(Eisenstein at `Φ_3(X+1)`); the Galois group of `D(μ_3, c)/D` is the affine group of `F_3`;
inertia maps onto the multipliers and is normal so contains the translations; the wild
part maps onto them (extension of automorphisms: `AlgEquiv.restrictNormalHom_surjective`). -/
theorem V_moves_noncube_radical (D : IntermediateField ℚ_[3] K3)
    [FiniteDimensional ℚ_[3] D] (hD : D ≤ Qur) {a c : K3} (ha : a ∈ D) (ha0 : a ≠ 0)
    (hnc : ∀ d ∈ D, d ^ 3 ≠ a) (hc : c ^ 3 = a) : ∃ σ ∈ Vsub, σ c ≠ c := sorry

/-- An arithmetic Frobenius lift. -/
def IsFrobLift (F : Gal3) : Prop :=
  (∀ x : K3, nrm x ≤ 1 → nrm (F x - x ^ 3) < 1) ∧
  (∀ (z : K3) (n : ℕ), z ^ (3 ^ n) = 1 → F z = z)

lemma IsFrobLift.map_rootOfUnity_prime_to_three {F : Gal3} (hF : IsFrobLift F)
    {z : K3} {n : ℕ} (hn : 0 < n) (hnd : ¬ 3 ∣ n) (hz : z ^ n = 1) :
    F z = z ^ 3 := by
  have hznorm : ‖z‖ = 1 := by
    have h : ‖z‖ ^ n = 1 := by
      rw [← norm_pow, hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  have hFzpow : (F z) ^ n = 1 := by
    rw [← map_pow, hz, map_one]
  have hz3pow : (z ^ 3) ^ n = 1 := by
    rw [← pow_mul, mul_comm 3 n, pow_mul, hz, one_pow]
  have hz3ne : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
  let w : K3 := F z / z ^ 3
  have hwpow : w ^ n = 1 := by
    dsimp [w]
    rw [div_pow, hFzpow, hz3pow, div_self one_ne_zero]
  have hz3norm : ‖z ^ 3‖ = 1 := by
    rw [norm_pow, hznorm, one_pow]
  have hclose : ‖w - 1‖ < 1 := by
    have hweq : w - 1 = (F z - z ^ 3) / z ^ 3 := by
      dsimp [w]
      field_simp [hz3ne]
    rw [hweq, norm_div, hz3norm]
    have hle : nrm z ≤ 1 := by
      rw [nrm_eq_norm, hznorm]
    have hlt : nrm (F z - z ^ 3) < 1 := hF.1 z hle
    rw [div_one]
    simpa [nrm_eq_norm] using hlt
  have hw1 : w = 1 := rootOfUnity_eq_one_of_norm_sub_one_lt_one hn hnd hwpow hclose
  dsimp [w] at hw1
  rw [div_eq_iff hz3ne] at hw1
  simpa using hw1

lemma IsFrobLift.maps_Qur {F : Gal3} (hF : IsFrobLift F) {z : K3} (hz : z ∈ Qur) :
    F z ∈ Qur := by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
      rcases hy with ⟨n, hn, hnd, hy1⟩
      have hFy : F y = y ^ 3 := hF.map_rootOfUnity_prime_to_three hn hnd hy1
      rw [hFy]
      exact IntermediateField.subset_adjoin ℚ_[3]
        {z : K3 | ∃ n : ℕ, 0 < n ∧ ¬ 3 ∣ n ∧ z ^ n = 1}
        ⟨n, hn, hnd, by
          rw [← pow_mul, mul_comm 3 n, pow_mul, hy1, one_pow]⟩
  | algebraMap q =>
      rw [F.commutes q]
      exact Qur.algebraMap_mem q
  | add a b ha hb iha ihb =>
      rw [map_add]
      exact Qur.add_mem iha ihb
  | inv a ha iha =>
      rw [map_inv₀]
      exact Qur.inv_mem iha
  | mul a b ha hb iha ihb =>
      rw [map_mul]
      exact Qur.mul_mem iha ihb

lemma Wit.F_theta_cubic (W : Wit) (F : Gal3) :
    (F W.θ) ^ 3 + 2 * F W.θ - 1 = 0 := by
  have h := congrArg F W.hθ
  have h2 : F (2 : K3) = 2 := map_ofNat F 2
  have h1 : F (1 : K3) = 1 := map_one F
  simpa [map_add, map_sub, map_mul, map_pow, h2, h1] using h

lemma Wit.theta_discriminant_identity (W : Wit) :
    (3 * W.θ ^ 2 + 2) ^ 2 * (-3 * W.θ ^ 2 - 8) = -59 := by
  linear_combination (-27 * W.θ ^ 3 - 54 * W.θ - 27) * W.hθ

lemma Wit.gp_ne_zero (W : Wit) : 3 * W.θ ^ 2 + 2 ≠ 0 := by
  intro h
  have hdisc := W.theta_discriminant_identity
  rw [h] at hdisc
  norm_num at hdisc

lemma Wit.root_cubic_eq_three (W : Wit) {s x : K3} (hs : s ^ 2 = -59)
    (hx : x ^ 3 + 2 * x - 1 = 0) :
    x = W.θ ∨ x = (-W.θ + s / (3 * W.θ ^ 2 + 2)) / 2 ∨
      x = (-W.θ - s / (3 * W.θ ^ 2 + 2)) / 2 := by
  let gp : K3 := 3 * W.θ ^ 2 + 2
  have hdisc := W.theta_discriminant_identity
  have hgp0 : gp ≠ 0 := by simpa [gp] using W.gp_ne_zero
  have hfactor : (x - W.θ) * (x ^ 2 + W.θ * x + (W.θ ^ 2 + 2)) = 0 := by
    linear_combination hx - W.hθ
  rcases mul_eq_zero.mp hfactor with hxθ | hquad
  · left
    exact sub_eq_zero.mp hxθ
  · let rp : K3 := (-W.θ + s / gp) / 2
    let rm : K3 := (-W.θ - s / gp) / 2
    have hsum : rp + rm = -W.θ := by
      dsimp [rp, rm]
      field_simp [hgp0]
      ring
    have hprod : rp * rm = W.θ ^ 2 + 2 := by
      dsimp [rp, rm, gp]
      have hdisc_pos : (3 * W.θ ^ 2 + 2) ^ 2 * (3 * W.θ ^ 2 + 8) = 59 := by
        linear_combination -hdisc
      have hgpsq : (3 * W.θ ^ 2 + 2) ^ 2 ≠ 0 :=
        pow_ne_zero 2 W.gp_ne_zero
      have hratio : s ^ 2 / (3 * W.θ ^ 2 + 2) ^ 2 = -3 * W.θ ^ 2 - 8 := by
        rw [div_eq_iff hgpsq, hs]
        linear_combination hdisc_pos
      rw [show (-W.θ + s / (3 * W.θ ^ 2 + 2)) / 2 *
          ((-W.θ - s / (3 * W.θ ^ 2 + 2)) / 2) =
          ((-W.θ) ^ 2 - (s / (3 * W.θ ^ 2 + 2)) ^ 2) / 4 by ring]
      rw [div_pow, hratio]
      ring
    have hquadfact : (x - rp) * (x - rm) = 0 := by
      have heq : (x - rp) * (x - rm) =
          x ^ 2 + W.θ * x + (W.θ ^ 2 + 2) := by
        calc
          (x - rp) * (x - rm) = x ^ 2 - (rp + rm) * x + rp * rm := by ring
          _ = x ^ 2 + W.θ * x + (W.θ ^ 2 + 2) := by rw [hsum, hprod]; ring
      rw [heq, hquad]
    rcases mul_eq_zero.mp hquadfact with hxp | hxm
    · right; left
      have hxrp := sub_eq_zero.mp hxp
      simpa [rp, gp] using hxrp
    · right; right
      have hxrm := sub_eq_zero.mp hxm
      simpa [rm, gp] using hxrm

lemma Wit.F_theta_mem_D (W : Wit) (F : Gal3) : F W.θ ∈ W.D := by
  obtain ⟨s, hsD, hs⟩ := W.exists_sqrt_neg_59_D
  have hθD : W.θ ∈ W.D :=
    IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)
  let θD : W.D := ⟨W.θ, hθD⟩
  let sD : W.D := ⟨s, hsD⟩
  let gpD : W.D := 3 * θD ^ 2 + 2
  have hgpD0 : gpD ≠ 0 := by
    intro h
    apply W.gp_ne_zero
    have hv := congrArg (fun z : W.D => (z : K3)) h
    have h3 : W.D.val (3 : W.D) = (3 : K3) := map_ofNat W.D.val 3
    have h2 : W.D.val (2 : W.D) = (2 : K3) := map_ofNat W.D.val 2
    change (W.D.val gpD) = 0 at hv
    simpa [gpD, θD, h3, h2, map_add, map_mul, map_pow] using hv
  let rpD : W.D := (-θD + sD / gpD) / 2
  let rmD : W.D := (-θD - sD / gpD) / 2
  have hcubic : (F W.θ) ^ 3 + 2 * F W.θ - 1 = 0 := W.F_theta_cubic F
  rcases W.root_cubic_eq_three hs hcubic with h | h | h
  · rwa [h] at *
  · rw [h]
    have hval : ((rpD : W.D) : K3) =
        (-W.θ + s / (3 * W.θ ^ 2 + 2)) / 2 := by
      change W.D.val rpD = _
      simp [rpD, θD, sD, gpD, map_add, map_sub, map_mul, map_pow, map_div₀,
        map_inv₀, map_ofNat, map_neg, map_one]
    rw [← hval]
    exact rpD.2
  · rw [h]
    have hval : ((rmD : W.D) : K3) =
        (-W.θ - s / (3 * W.θ ^ 2 + 2)) / 2 := by
      change W.D.val rmD = _
      simp [rmD, θD, sD, gpD, map_add, map_sub, map_mul, map_pow, map_div₀,
        map_inv₀, map_ofNat, map_neg, map_one]
    rw [← hval]
    exact rmD.2

lemma Wit.F_maps_D (W : Wit) (F : Gal3) {z : K3} (hz : z ∈ W.D) : F z ∈ W.D := by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
      have hyθ : y = W.θ := by simpa using hy
      rw [hyθ]
      exact W.F_theta_mem_D F
  | algebraMap q =>
      rw [F.commutes q]
      exact W.D.algebraMap_mem q
  | add a b ha hb iha ihb =>
      rw [map_add]
      exact W.D.add_mem iha ihb
  | inv a ha iha =>
      rw [map_inv₀]
      exact W.D.inv_mem iha
  | mul a b ha hb iha ihb =>
      rw [map_mul]
      exact W.D.mul_mem iha ihb

lemma Wit.F_maps_DInt (W : Wit) (F : Gal3) (x : W.DInt) :
    ∃ y : W.DInt, ((y : W.DInt) : K3) = F ((x : W.DInt) : K3) := by
  have hmem : F ((x : W.DInt) : K3) ∈ W.D := by
    apply W.F_maps_D F
    exact x.1.2
  let yD : W.D := ⟨F ((x : W.DInt) : K3), hmem⟩
  have hynorm : nrm (yD : K3) ≤ 1 := by
    change nrm (F ((x : W.DInt) : K3)) ≤ 1
    rw [nrm_sigma]
    exact x.2
  refine ⟨⟨yD, hynorm⟩, ?_⟩
  rfl

lemma Wit.F_preserves_quotient_eq (W : Wit) (F : Gal3) {a b : W.DInt}
    (hab : Ideal.Quotient.mk W.DMax a = Ideal.Quotient.mk W.DMax b)
    {ya yb : W.DInt}
    (hya : ((ya : W.DInt) : K3) = F ((a : W.DInt) : K3))
    (hyb : ((yb : W.DInt) : K3) = F ((b : W.DInt) : K3)) :
    Ideal.Quotient.mk W.DMax ya = Ideal.Quotient.mk W.DMax yb := by
  have hmem : a - b ∈ W.DMax := by
    have h0 : Ideal.Quotient.mk W.DMax (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hmemK : nrm (((a - b : W.DInt) : W.D) : K3) < 1 := hmem
  have hmemF : ya - yb ∈ W.DMax := by
    change nrm (((ya - yb : W.DInt) : W.D) : K3) < 1
    have hdiff : (((ya - yb : W.DInt) : W.D) : K3) =
        F (((a - b : W.DInt) : W.D) : K3) := by
      have hsub1 : (((ya - yb : W.DInt) : W.D) : K3) =
          ((ya : W.DInt) : K3) - ((yb : W.DInt) : K3) := by
        change Wit.DIntToK3 W (ya - yb) = Wit.DIntToK3 W ya - Wit.DIntToK3 W yb
        rw [map_sub]
      have hsub2 : (((a - b : W.DInt) : W.D) : K3) =
          ((a : W.DInt) : K3) - ((b : W.DInt) : K3) := by
        change Wit.DIntToK3 W (a - b) = Wit.DIntToK3 W a - Wit.DIntToK3 W b
        rw [map_sub]
      calc
        (((ya - yb : W.DInt) : W.D) : K3) =
            ((ya : W.DInt) : K3) - ((yb : W.DInt) : K3) := hsub1
        _ = F ((a : W.DInt) : K3) - F ((b : W.DInt) : K3) := by rw [hya, hyb]
        _ = F (((a : W.DInt) : K3) - ((b : W.DInt) : K3)) := by rw [map_sub]
        _ = F (((a - b : W.DInt) : W.D) : K3) := by rw [hsub2]
    rw [hdiff, nrm_sigma]
    exact hmemK
  have h0 : Ideal.Quotient.mk W.DMax (ya - yb) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmemF
  rwa [map_sub, sub_eq_zero] at h0

lemma Wit.natCast_mk_eq_algebraMap (W : Wit) (n : ℕ) :
    Ideal.Quotient.mk W.DMax (n : W.DInt) =
      algebraMap (ZMod 3) (Wit.resField W) (n : ZMod 3) := by
  rw [map_natCast, ← map_natCast (algebraMap (ZMod 3) (Wit.resField W)) n]

lemma Wit.z3DInt_mem_DMax_iff (W : Wit) (a : ℤ_[3]) :
    W.z3DInt a ∈ W.DMax ↔ ‖(a : ℚ_[3])‖ < 1 := by
  change nrm ((W.z3DInt a : W.DInt) : K3) < 1 ↔ ‖(a : ℚ_[3])‖ < 1
  rw [Wit.z3DInt_coe_K3]
  change spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 (a : ℚ_[3])) < 1 ↔ _
  rw [spectralNorm_extends]

lemma Wit.mk_z3DInt_eq (W : Wit) (a : ℤ_[3]) :
    Ideal.Quotient.mk W.DMax (W.z3DInt a) =
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod a) := by
  let n : ℕ := a.zmodRepr
  have hdiffZ : ‖a - (n : ℤ_[3])‖ < 1 := by
    simpa [n] using PadicInt.norm_sub_zmodRepr_lt_one a
  have hdiffQ : ‖((a - (n : ℤ_[3]) : ℤ_[3]) : ℚ_[3])‖ < 1 := by
    rw [← PadicInt.norm_def]
    exact hdiffZ
  have hmem : W.z3DInt (a - (n : ℤ_[3])) ∈ W.DMax :=
    (W.z3DInt_mem_DMax_iff _).mpr hdiffQ
  have hzero : Ideal.Quotient.mk W.DMax
      (W.z3DInt (a - (n : ℤ_[3]))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [W.z3DInt_sub, map_sub] at hzero
  have heq_mk : Ideal.Quotient.mk W.DMax (W.z3DInt a) =
      Ideal.Quotient.mk W.DMax (W.z3DInt (n : ℤ_[3])) :=
    sub_eq_zero.mp hzero
  rw [heq_mk, W.z3DInt_natCast, W.natCast_mk_eq_algebraMap n]
  congr 1

lemma Wit.F_mem_DMax (W : Wit) {F : Gal3}
    (hFD : ∀ x : W.DInt, ∃ y : W.DInt, ((y : W.DInt) : K3) = F ((x : W.DInt) : K3))
    {x : W.DInt} (hx : x ∈ W.DMax) :
    ∃ y : W.DInt, ((y : W.DInt) : K3) = F ((x : W.DInt) : K3) ∧ y ∈ W.DMax := by
  obtain ⟨y, hy⟩ := hFD x
  refine ⟨y, hy, ?_⟩
  change nrm ((x : W.DInt) : K3) < 1 at hx
  change nrm ((y : W.DInt) : K3) < 1
  rw [hy, nrm_sigma]
  exact hx

lemma Wit.res_of_F_theta (W : Wit) {F : Gal3} (hF : IsFrobLift F)
    {z : W.DInt} (hz : ((z : W.DInt) : K3) = F ((W.thetaInt : W.DInt) : K3)) :
    Ideal.Quotient.mk W.DMax z = W.thetaRes ^ 3 := by
  have hdiff : (((z - W.thetaInt ^ 3 : W.DInt) : W.D) : K3) =
      F W.θ - W.θ ^ 3 := by
    have hz' : ((z : W.DInt) : K3) = F W.θ := by
      simpa [Wit.thetaInt] using hz
    have hsub : (((z - W.thetaInt ^ 3 : W.DInt) : W.D) : K3) =
        ((z : W.DInt) : K3) - W.θ ^ 3 := by
      simp [Wit.thetaInt, map_sub, map_pow]
    rw [hsub, hz']
  have hθle : nrm W.θ ≤ 1 := le_of_eq W.nrm_theta_eq_one
  have hlt := hF.1 W.θ hθle
  have hmem : z - W.thetaInt ^ 3 ∈ W.DMax := by
    change nrm (((z - W.thetaInt ^ 3 : W.DInt) : W.D) : K3) < 1
    rw [hdiff]
    exact hlt
  have h0 : Ideal.Quotient.mk W.DMax (z - W.thetaInt ^ 3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_pow] at h0
  change Ideal.Quotient.mk W.DMax z - (Ideal.Quotient.mk W.DMax W.thetaInt) ^ 3 = 0 at h0
  change Ideal.Quotient.mk W.DMax z - W.thetaRes ^ 3 = 0 at h0
  exact sub_eq_zero.mp h0

/-- PKG-10 (§8, extension of automorphisms).  A Frobenius lift fixing all `3`-power roots of
unity exists (total ramification of `Q_3(μ_{3^∞})` + linear disjointness from the unramified
tower).  TEMPLATE: `proofs/mo-336218.lean` (`Mo336218.padic_cyclotomic_frobenius`, the
`p = 2` case, 665 lines, accepted by the lefttosolve checker; keep its `-- Source:` credit). -/
theorem exists_frobLift : ∃ F : Gal3, IsFrobLift F := sorry

lemma fixesRootsOfUnity_conj {g σ : Gal3} (hσ : FixesRootsOfUnity σ) :
    FixesRootsOfUnity (g * σ * g⁻¹) := by
  intro z n hn hz
  have hz' : (g⁻¹ z) ^ n = 1 := by
    calc
      (g⁻¹ z) ^ n = g⁻¹ (z ^ n) := by rw [map_pow]
      _ = g⁻¹ 1 := by rw [hz]
      _ = 1 := map_one _
  have hfix := hσ (g⁻¹ z) n hn hz'
  change g (σ (g⁻¹ z)) = z
  rw [hfix]
  simp

lemma isWild_conj_of_frob {F σ : Gal3} (hF : IsFrobLift F) (hσ : IsWild σ) :
    IsWild (F * σ * F⁻¹) := by
  intro x hx
  let y : K3 := F⁻¹ x
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx
    have h := congrArg (fun z => F z) h0
    simpa [y] using h
  let e : K3 := σ y / y - 1
  have he_lt : ‖e‖ < 1 := by
    have h := hσ y hy0
    rw [nrm_eq_norm] at h
    exact h
  have hσy : σ y = y * (1 + e) := by
    dsimp [e]
    field_simp [hy0]
    ring
  have h1e_le : ‖(1 : K3) + e‖ ≤ 1 := by
    calc
      ‖(1 : K3) + e‖ ≤ max ‖(1 : K3)‖ ‖e‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (by simp) (le_of_lt he_lt)
  have h3_lt : ‖(3 : K3)‖ < 1 := by
    rw [← nrm_eq_norm]
    exact nrm_three_lt_one
  have h3_le : ‖(3 : K3)‖ ≤ 1 := le_of_lt h3_lt
  have hterm1 : ‖(3 : K3) * e‖ < 1 := by
    rw [norm_mul]
    calc
      ‖(3 : K3)‖ * ‖e‖ ≤ 1 * ‖e‖ :=
        mul_le_mul_of_nonneg_right h3_le (norm_nonneg e)
      _ = ‖e‖ := one_mul _
      _ < 1 := he_lt
  have hterm2 : ‖(3 : K3) * e ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    have he2 : ‖e‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg e) he_lt (by norm_num)
    calc
      ‖(3 : K3)‖ * ‖e‖ ^ 2 ≤ 1 * ‖e‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h3_le (pow_nonneg (norm_nonneg e) _)
      _ = ‖e‖ ^ 2 := one_mul _
      _ < 1 := he2
  have hterm3 : ‖e ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg e) he_lt (by norm_num)
  have hpoly : ‖(1 + e) ^ 3 - 1‖ < 1 := by
    have h12 : ‖(3 : K3) * e + (3 : K3) * e ^ 2‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hterm1 hterm2)
    have h123 : ‖(3 : K3) * e + (3 : K3) * e ^ 2 + e ^ 3‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h12 hterm3)
    have heq : (1 + e) ^ 3 - 1 = (3 : K3) * e + (3 : K3) * e ^ 2 + e ^ 3 := by ring
    rwa [heq]
  have hFe_lt : ‖F (1 + e) - 1‖ < 1 := by
    have hF1 := hF.1 (1 + e) h1e_le
    rw [nrm_eq_norm] at hF1
    have heq : F (1 + e) - 1 = (F (1 + e) - (1 + e) ^ 3) + ((1 + e) ^ 3 - 1) := by ring
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hF1 hpoly)
  have hratio : (F * σ * F⁻¹) x / x = F (1 + e) := by
    change F (σ (F⁻¹ x)) / x = F (1 + e)
    change F (σ y) / x = F (1 + e)
    rw [hσy, map_mul]
    have hFy : F y = x := by
      dsimp [y]
      simp
    rw [hFy]
    field_simp [hx]
  rw [nrm_eq_norm, hratio]
  exact hFe_lt

lemma fixes_prime_to_three_radical {τ : Gal3} (hw : IsWild τ)
    (hro : FixesRootsOfUnity τ) {b : ℚ_[3]} (hb0 : b ≠ 0) {m : ℕ} (hm : 0 < m)
    (hnd : ¬ 3 ∣ m) {x : K3} (hx : x ^ m = algebraMap ℚ_[3] K3 b) : τ x = x := by
  have hbK0 : algebraMap ℚ_[3] K3 b ≠ 0 := by
    intro h0
    apply hb0
    exact (algebraMap ℚ_[3] K3).injective (by simpa using h0)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hx
    exact hb0 ((algebraMap ℚ_[3] K3).injective (by simpa using hx.symm))
  have hratio_pow : (τ x / x) ^ m = 1 := by
    rw [div_pow, ← map_pow, hx, τ.commutes b]
    exact div_self hbK0
  have hclose : ‖τ x / x - 1‖ < 1 := by
    have h := hw x hx0
    rw [nrm_eq_norm] at h
    exact h
  have hratio := rootOfUnity_eq_one_of_norm_sub_one_lt_one hm hnd hratio_pow hclose
  have hxeq : τ x = x := (div_eq_one_iff_eq hx0).mp hratio
  exact hxeq

lemma fixes_three_power_radical_comm {F σ : Gal3}
    (hF3 : ∀ (z : K3) (k : ℕ), z ^ (3 ^ k) = 1 → F z = z)
    (hσro : FixesRootsOfUnity σ)
    {b : ℚ_[3]} (hb0 : b ≠ 0) {k : ℕ} {x : K3}
    (hx : x ^ (3 ^ k) = algebraMap ℚ_[3] K3 b) :
    (F * σ * F⁻¹ * σ⁻¹) x = x := by
  let N : ℕ := 3 ^ k
  have hNpos : 0 < N := pow_pos (by norm_num) k
  have hbK0 : algebraMap ℚ_[3] K3 b ≠ 0 := by
    intro h0
    apply hb0
    exact (algebraMap ℚ_[3] K3).injective (by simpa using h0)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hNpos.ne'] at hx
    exact hb0 ((algebraMap ℚ_[3] K3).injective (by simpa using hx.symm))
  have hF3N : ∀ z : K3, z ^ N = 1 → F z = z := by
    intro z hz
    exact hF3 z k hz
  have hFinv3N : ∀ z : K3, z ^ N = 1 → F⁻¹ z = z := by
    intro z hz
    have h := congrArg (fun w => F⁻¹ w) (hF3 z k hz)
    simpa using h.symm
  have hσN : ∀ z : K3, z ^ N = 1 → σ z = z := by
    intro z hz
    exact hσro z N hNpos hz
  let ζ : K3 := σ⁻¹ x / x
  have hσinvxN : (σ⁻¹ x) ^ N = x ^ N := by
    calc
      (σ⁻¹ x) ^ N = σ⁻¹ (x ^ N) := by rw [map_pow]
      _ = σ⁻¹ (algebraMap ℚ_[3] K3 b) := by rw [hx]
      _ = algebraMap ℚ_[3] K3 b := (σ⁻¹).commutes b
      _ = x ^ N := hx.symm
  have hζN : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [div_pow]
    change (σ⁻¹ x) ^ N / x ^ N = 1
    rw [hσinvxN, div_self (pow_ne_zero N hx0)]
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0] at hζN
    rw [zero_pow hNpos.ne'] at hζN
    exact zero_ne_one hζN
  have hζσ : σ ζ = ζ := hσN ζ hζN
  have hζF : F ζ = ζ := hF3N ζ hζN
  have hζFinv : F⁻¹ ζ = ζ := hFinv3N ζ hζN
  have hσinvx : σ⁻¹ x = ζ * x := by
    dsimp [ζ]
    field_simp [hx0]
  have hσx : σ x = ζ⁻¹ * x := by
    have h := congrArg (fun w => σ w) hσinvx
    rw [show σ (σ⁻¹ x) = x by simp, map_mul, hζσ] at h
    have h2 : ζ * σ x = x := h.symm
    calc
      σ x = ζ⁻¹ * (ζ * σ x) := by field_simp [hζ0]
      _ = ζ⁻¹ * x := by rw [h2]
  let θ : K3 := F x / x
  have hFxN : (F x) ^ N = x ^ N := by
    calc
      (F x) ^ N = F (x ^ N) := by rw [map_pow]
      _ = F (algebraMap ℚ_[3] K3 b) := by rw [hx]
      _ = algebraMap ℚ_[3] K3 b := F.commutes b
      _ = x ^ N := hx.symm
  have hθN : θ ^ N = 1 := by
    dsimp [θ]
    rw [div_pow, hFxN, div_self (pow_ne_zero N hx0)]
  have hθF : F θ = θ := hF3N θ hθN
  have hθσ : σ θ = θ := hσN θ hθN
  have hθ0 : θ ≠ 0 := by
    intro h0
    rw [h0] at hθN
    rw [zero_pow hNpos.ne'] at hθN
    exact zero_ne_one hθN
  have hFxθ : F x = θ * x := by
    dsimp [θ]
    field_simp [hx0]
  have hFinvx : F⁻¹ x = θ⁻¹ * x := by
    have hFx : F (θ⁻¹ * x) = x := by
      calc
        F (θ⁻¹ * x) = F (θ⁻¹) * F x := by rw [map_mul]
        _ = θ⁻¹ * (θ * x) := by rw [map_inv₀, hθF, hFxθ]
        _ = x := by field_simp [hθ0]
    apply F.injective
    rw [show F (F⁻¹ x) = x by simp, hFx]
  have hσFinvx : σ (F⁻¹ x) = ζ⁻¹ * F⁻¹ x := by
    rw [hFinvx]
    calc
      σ (θ⁻¹ * x) = σ (θ⁻¹) * σ x := by rw [map_mul]
      _ = θ⁻¹ * (ζ⁻¹ * x) := by rw [map_inv₀, hθσ, hσx]
      _ = ζ⁻¹ * (θ⁻¹ * x) := by ring
  have hfin : (F * σ * F⁻¹ * σ⁻¹) x = x := by
    change F (σ (F⁻¹ (σ⁻¹ x))) = x
    rw [hσinvx, map_mul, hζFinv]
    rw [map_mul, hζσ, hσFinvx]
    have hcancel : ζ * (ζ⁻¹ * F⁻¹ x) = F⁻¹ x := by field_simp [hζ0]
    rw [hcancel]
    simp
  exact hfin

/-- PKG-11 (§8).  `[F, V] ⊆ R` for a Frobenius lift fixing the `3`-power roots of unity:
both act by translations on `3`-power radicals of rational local elements and `V` fixes
prime-to-`3` radicals by tameness. -/
theorem comm_mem_R {F : Gal3} (hF : IsFrobLift F) {σ : Gal3} (hσ : σ ∈ Vsub) :
    F * σ * F⁻¹ * σ⁻¹ ∈ Rsub := by
  rw [mem_Rsub]
  have hσV : InV σ := mem_Vsub.mp hσ
  let τ : Gal3 := F * σ * F⁻¹ * σ⁻¹
  have hτwild : IsWild τ := by
    have hconj := isWild_conj_of_frob hF hσV.1
    have hinv := isWild_inv hσV.1
    dsimp [τ]
    exact isWild_mul hconj hinv
  have hτro : FixesRootsOfUnity τ := by
    have hconj := fixesRootsOfUnity_conj (g := F) hσV.2
    have hinv := fixesRootsOfUnity_inv hσV.2
    dsimp [τ]
    exact fixesRootsOfUnity_mul hconj hinv
  have hτrad : FixesRadicals τ := by
    intro b hb0 n hn x hx
    let q : ℕ := ordProj[3] n
    let m : ℕ := ordCompl[3] n
    have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
    have hm0 : 0 < m := Nat.ordCompl_pos 3 hn.ne'
    have hq0 : 0 < q := by
      dsimp [q]
      exact Nat.ordProj_pos n 3
    have hnd : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 3) hn.ne'
    have hcop : Nat.Coprime q m := by
      have hbase : Nat.Coprime 3 (ordCompl[3] n) :=
        Nat.coprime_ordCompl (by norm_num : Nat.Prime 3) hn.ne'
      dsimp [q, m]
      by_cases hk : n.factorization 3 = 0
      · simp [hk]
      · have hkpos : 0 < n.factorization 3 := Nat.pos_of_ne_zero hk
        rw [Nat.coprime_pow_left_iff hkpos]
        exact hbase
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at hx
      exact hb0 ((algebraMap ℚ_[3] K3).injective (by simpa using hx.symm))
    have hF3 : ∀ (z : K3) (k : ℕ), z ^ (3 ^ k) = 1 → F z = z :=
      fun z k hz => hF.2 z k hz
    have hy : (x ^ m) ^ (3 ^ n.factorization 3) = algebraMap ℚ_[3] K3 b := by
      have hqeq : 3 ^ n.factorization 3 = q := rfl
      rw [hqeq, ← pow_mul, mul_comm m q, hqm, hx]
    have hyfix : τ (x ^ m) = x ^ m := by
      exact fixes_three_power_radical_comm hF3 hσV.2 hb0 hy
    have hz : (x ^ q) ^ m = algebraMap ℚ_[3] K3 b := by
      rw [← pow_mul, hqm, hx]
    have hzfix : τ (x ^ q) = x ^ q := by
      exact fixes_prime_to_three_radical hτwild hτro hb0 hm0 hnd hz
    have hratioq : (τ x / x) ^ q = 1 := by
      rw [div_pow, ← map_pow, hzfix, div_self (pow_ne_zero q hx0)]
    have hratiom : (τ x / x) ^ m = 1 := by
      rw [div_pow, ← map_pow, hyfix, div_self (pow_ne_zero m hx0)]
    have hratio1 : τ x / x = 1 := by
      exact (pow_eq_one_iff_of_coprime hcop).mp ⟨hratioq, hratiom⟩
    exact (div_eq_one_iff_eq hx0).mp hratio1
  change InR τ
  exact ⟨⟨hτwild, hτro⟩, hτrad⟩

/-- Exact reduction of `θ^26` modulo `θ^3 + 2θ - 1 = 0`. -/
lemma theta_pow_26_eq {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 3 + 2 * θ - 1 = 0) :
    θ ^ 26 = 1 + 6 * θ + 9 * (-233 + 1082 * θ - 1255 * θ ^ 2) := by
  linear_combination (
    -2096 + 5552 * θ - 191 * θ ^ 2 - 2478 * θ ^ 3 + 596 * θ ^ 4 + 1001 * θ ^ 5 -
    476 * θ ^ 6 - 356 * θ ^ 7 + 289 * θ ^ 8 + 102 * θ ^ 9 - 152 * θ ^ 10 - 15 * θ ^ 11 +
    72 * θ ^ 12 - 8 * θ ^ 13 - 31 * θ ^ 14 + 10 * θ ^ 15 + 12 * θ ^ 16 - 7 * θ ^ 17 -
    4 * θ ^ 18 + 4 * θ ^ 19 + θ ^ 20 - 2 * θ ^ 21 + θ ^ 23) * hθ

/-- Exact reduction of `(1 + θ)^26` modulo `θ^3 + 2θ - 1 = 0`. -/
lemma one_add_theta_pow_26_eq {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 3 + 2 * θ - 1 = 0) :
    (1 + θ) ^ 26 = 7 + 6 * θ + 3 * θ ^ 2 +
      9 * (-8070 + 11756 * θ + 22334 * θ ^ 2) := by
  linear_combination (
    -72624 - 39464 * θ + 121756 * θ ^ 2 + 168288 * θ ^ 3 + 282162 * θ ^ 4 +
    620300 * θ ^ 5 + 1178658 * θ ^ 6 + 1981678 * θ ^ 7 + 3021381 * θ ^ 8 +
    4096870 * θ ^ 9 + 4863683 * θ ^ 10 + 5022587 * θ ^ 11 + 4484344 * θ ^ 12 +
    3431771 * θ ^ 13 + 2228429 * θ ^ 14 + 1215042 * θ ^ 15 + 550120 * θ ^ 16 +
    204119 * θ ^ 17 + 61005 * θ ^ 18 + 14330 * θ ^ 19 + 2549 * θ ^ 20 +
    323 * θ ^ 21 + 26 * θ ^ 22 + θ ^ 23) * hθ

lemma Wit.thetaInt_cubic (W : Wit) :
    W.thetaInt ^ 3 + 2 * W.thetaInt - 1 = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change W.θ ^ 3 + 2 * W.θ - 1 = 0
  exact W.hθ

lemma Wit.thetaRes_cubic (W : Wit) :
    W.thetaRes ^ 3 + 2 * W.thetaRes - 1 = 0 := by
  have h := congrArg (Ideal.Quotient.mk W.DMax) (Wit.thetaInt_cubic W)
  simpa [Wit.thetaRes, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using h

lemma eval_cubic_mod3 (x : ZMod 3) :
    (Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X -
      Polynomial.C 1 : (ZMod 3)[X]).eval x =
      x ^ 3 + 2 * x - 1 := by
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

lemma cubic_Q3_irreducible :
    Irreducible (Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X -
      Polynomial.C 1 : (ℚ_[3])[X]) := by
  let PZ : (ℤ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ℤ_[3]) * Polynomial.X - Polynomial.C 1
  let P : (ℚ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X - Polynomial.C 1
  have hmap : PZ.map (algebraMap ℤ_[3] ℚ_[3]) = P := by
    simp [PZ, P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_ofNat]
  have hdeg : P.natDegree ∈ Finset.Icc 1 3 := by
    have hpdeg : P.natDegree = 3 := by
      dsimp [P]
      compute_degree!
    rw [hpdeg]
    decide
  have hPZmonic : PZ.Monic := by
    dsimp [PZ]
    rw [show Polynomial.X ^ 3 + Polynomial.C (2 : ℤ_[3]) * Polynomial.X -
        Polynomial.C 1 =
        Polynomial.X ^ 3 + (Polynomial.C (2 : ℤ_[3]) * Polynomial.X -
          Polynomial.C 1) by ring]
    apply Polynomial.monic_X_pow_add
    compute_degree!
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot hdeg
  intro x hx
  have hxeq : x ^ 3 + 2 * x - 1 = 0 := by
    simpa [P, IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using hx
  have hxint : IsIntegral ℤ_[3] x := by
    refine ⟨PZ, hPZmonic, ?_⟩
    change Polynomial.eval₂ (algebraMap ℤ_[3] ℚ_[3]) x PZ = 0
    rw [Polynomial.eval₂_eq_eval_map, hmap]
    simpa [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxint
  have hzQ : (z : ℚ_[3]) = x := hz
  have hrelZ : z ^ 3 + 2 * z - 1 = 0 := by
    apply PadicInt.ext
    change ((z : ℚ_[3]) ^ 3 + 2 * (z : ℚ_[3]) - 1) = 0
    rw [hzQ]
    exact hxeq
  have hrel3 : (PadicInt.toZMod z) ^ 3 + 2 * PadicInt.toZMod z - 1 = 0 := by
    have := congrArg (PadicInt.toZMod (p := 3)) hrelZ
    simpa [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using this
  let t : ZMod 3 := PadicInt.toZMod z
  have ht3 : t ^ 3 = t := ZMod.pow_card t
  have htrel : t ^ 3 + 2 * t - 1 = 0 := hrel3
  rw [ht3] at htrel
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hone : (1 : ZMod 3) = 0 := by
    linear_combination -htrel + t * h3
  exact absurd hone one_ne_zero

lemma cubic_Q3_monic :
    (Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X -
      Polynomial.C 1 : (ℚ_[3])[X]).Monic := by
  rw [show Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X -
        Polynomial.C 1 =
        Polynomial.X ^ 3 + (Polynomial.C (2 : ℚ_[3]) * Polynomial.X -
          Polynomial.C 1) by ring]
  apply Polynomial.monic_X_pow_add
  compute_degree!

lemma Wit.minpoly_thetaD (W : Wit) :
    minpoly ℚ_[3] W.thetaD =
      Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X - Polynomial.C 1 := by
  let P : (ℚ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X - Polynomial.C 1
  have hroot : Polynomial.aeval W.thetaD P = 0 := by
    have h := W.thetaD_cubic
    simpa [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using h
  have h := minpoly.eq_of_irreducible_of_monic cubic_Q3_irreducible hroot cubic_Q3_monic
  simpa [P] using h.symm

lemma Wit.minpoly_theta (W : Wit) :
    minpoly ℚ_[3] W.θ =
      Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X - Polynomial.C 1 := by
  have h := IntermediateField.minpoly_eq W.thetaD
  have h' : minpoly ℚ_[3] W.thetaD =
      minpoly ℚ_[3] W.θ := by
    simpa [Wit.thetaD] using h
  rw [← h']
  exact W.minpoly_thetaD

lemma Wit.finrank_D (W : Wit) : Module.finrank ℚ_[3] W.D = 3 := by
  let P : (ℚ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X - Polynomial.C 1
  have hθ_int : IsIntegral ℚ_[3] W.θ := by
    refine ⟨P, cubic_Q3_monic, ?_⟩
    simpa [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using W.hθ
  have hfin := IntermediateField.adjoin.finrank hθ_int
  -- hfin : finrank Q3 (Q3⟮θ⟯) = (minpoly Q3 θ).natDegree
  have hmin := W.minpoly_theta
  have hdeg : (minpoly ℚ_[3] W.θ).natDegree = 3 := by
    rw [hmin]
    compute_degree!
  calc
    Module.finrank ℚ_[3] W.D = Module.finrank ℚ_[3] (ℚ_[3]⟮W.θ⟯) := rfl
    _ = (minpoly ℚ_[3] W.θ).natDegree := hfin
    _ = 3 := hdeg

noncomputable def Wit.powerBasis_D (W : Wit) : PowerBasis ℚ_[3] W.D :=
  IntermediateField.adjoin.powerBasis (K := ℚ_[3]) (x := W.θ) (by
    let P : (ℚ_[3])[X] :=
      Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X - Polynomial.C 1
    refine ⟨P, cubic_Q3_monic, ?_⟩
    simpa [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using W.hθ)

lemma Wit.powerBasis_D_gen (W : Wit) : W.powerBasis_D.gen = W.thetaD := by
  apply Subtype.ext
  change ((IntermediateField.AdjoinSimple.gen ℚ_[3] W.θ : W.D) : K3) = W.θ
  rfl

lemma Wit.powerBasis_D_dim (W : Wit) : W.powerBasis_D.dim = 3 := by
  change (minpoly ℚ_[3] W.θ).natDegree = 3
  rw [W.minpoly_theta]
  compute_degree!

noncomputable def Wit.basis_D3 (W : Wit) : Basis (Fin 3) ℚ_[3] W.D :=
  W.powerBasis_D.basis.reindex (finCongr W.powerBasis_D_dim)

lemma Wit.basis_D3_apply (W : Wit) (i : Fin 3) :
    W.basis_D3 i = W.thetaD ^ (i : ℕ) := by
  rw [Wit.basis_D3, Basis.reindex_apply, PowerBasis.basis_eq_pow, W.powerBasis_D_gen]
  rfl

noncomputable def Wit.powerBasis_D3 (W : Wit) : PowerBasis ℚ_[3] W.D where
  gen := W.thetaD
  dim := 3
  basis := W.basis_D3
  basis_eq_pow i := W.basis_D3_apply i

instance Wit.instFiniteDimensionalD (W : Wit) : FiniteDimensional ℚ_[3] W.D := by
  have hθint : IsIntegral ℚ_[3] W.θ := by
    have hne : minpoly ℚ_[3] W.θ ≠ 0 := by
      rw [W.minpoly_theta]
      exact cubic_Q3_monic.ne_zero
    exact minpoly.ne_zero_iff.mp hne
  exact IntermediateField.adjoin.finiteDimensional hθint

lemma Wit.thetaD_sq_cubic (W : Wit) :
    (W.thetaD ^ 2) ^ 3 + 4 * (W.thetaD ^ 2) ^ 2 + 4 * (W.thetaD ^ 2) - 1 = 0 := by
  linear_combination (W.thetaD ^ 3 + 2 * W.thetaD + 1) * W.thetaD_cubic

lemma Wit.minpoly_thetaD_sq (W : Wit) :
    minpoly ℚ_[3] (W.thetaD ^ 2) =
      Polynomial.X ^ 3 + Polynomial.C (4 : ℚ_[3]) * Polynomial.X ^ 2 +
        Polynomial.C (4 : ℚ_[3]) * Polynomial.X - Polynomial.C 1 := by
  let Q : (ℚ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (4 : ℚ_[3]) * Polynomial.X ^ 2 +
      Polynomial.C (4 : ℚ_[3]) * Polynomial.X - Polynomial.C 1
  have hEq : (ℚ_[3])⟮W.θ ^ 2⟯ = W.D := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hθD : W.θ ∈ W.D :=
        IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)
      simpa [pow_two] using W.D.mul_mem hθD hθD
    · change IntermediateField.adjoin ℚ_[3] {W.θ} ≤ (ℚ_[3])⟮W.θ ^ 2⟯
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hxθ : x = W.θ := by simpa using hx
      subst x
      let y : K3 := W.θ ^ 2
      have hpoly : W.θ = y ^ 2 + 2 * y := by
        have hlin : W.θ ^ 3 + 2 * W.θ = 1 := by
          linear_combination W.hθ
        dsimp [y]
        calc
          W.θ = W.θ * 1 := by ring
          _ = W.θ * (W.θ ^ 3 + 2 * W.θ) := by rw [← hlin]
          _ = (W.θ ^ 2) ^ 2 + 2 * (W.θ ^ 2) := by ring
      change W.θ ∈ (ℚ_[3])⟮y⟯
      rw [hpoly]
      let K : IntermediateField ℚ_[3] K3 := (ℚ_[3])⟮y⟯
      have hmem : y ∈ K :=
        IntermediateField.mem_adjoin_simple_self ℚ_[3] y
      have hmem2 : (2 : K3) ∈ K := by
        have := IntermediateField.algebraMap_mem K (2 : ℚ_[3])
        simpa using this
      have hp : y ^ 2 ∈ K := by
        simpa [pow_two] using K.mul_mem hmem hmem
      have hm : 2 * y ∈ K := K.mul_mem hmem2 hmem
      exact K.add_mem hp hm
  have hy_alg : IsAlgebraic ℚ_[3] (W.θ ^ 2) :=
    Algebra.IsAlgebraic.isAlgebraic (W.θ ^ 2)
  have hy_int : IsIntegral ℚ_[3] (W.θ ^ 2) := isAlgebraic_iff_isIntegral.mp hy_alg
  have hfin : Module.finrank ℚ_[3] (ℚ_[3])⟮W.θ ^ 2⟯ = 3 := by
    rw [hEq]
    exact W.finrank_D
  have hdeg : (minpoly ℚ_[3] (W.θ ^ 2)).natDegree = 3 := by
    have h := IntermediateField.adjoin.finrank hy_int
    rw [hfin] at h
    exact h.symm
  have hroot : Polynomial.aeval (W.thetaD ^ 2) Q = 0 := by
    have h := W.thetaD_sq_cubic
    simpa [Q, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using h
  have hQmonic : Q.Monic := by
    dsimp [Q]
    rw [show Polynomial.X ^ 3 + Polynomial.C (4 : ℚ_[3]) * Polynomial.X ^ 2 +
          Polynomial.C (4 : ℚ_[3]) * Polynomial.X - Polynomial.C 1 =
        Polynomial.X ^ 3 + (Polynomial.C (4 : ℚ_[3]) * Polynomial.X ^ 2 +
          Polynomial.C (4 : ℚ_[3]) * Polynomial.X - Polynomial.C 1) by ring]
    apply Polynomial.monic_X_pow_add
    compute_degree!
  have hminD : minpoly ℚ_[3] (W.thetaD ^ 2) = Q := by
    have hminK : minpoly ℚ_[3] (W.θ ^ 2) = Q := by
      have hdvd : minpoly ℚ_[3] (W.θ ^ 2) ∣ Q :=
        minpoly.dvd ℚ_[3] (W.θ ^ 2) (by
          simpa [Q, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using
            (by
              have hθ2 : (W.θ ^ 2) ^ 3 + 4 * (W.θ ^ 2) ^ 2 +
                  4 * (W.θ ^ 2) - 1 = 0 := by
                linear_combination (W.θ ^ 3 + 2 * W.θ + 1) * W.hθ
              exact hθ2))
      have hQdeg : Q.natDegree = 3 := by
        dsimp [Q]
        compute_degree!
      have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (p := minpoly ℚ_[3] (W.θ ^ 2)) (q := Q)
        (minpoly.monic hy_int) hQmonic hdvd (by rw [hdeg, hQdeg])
      exact heq.symm
    have hminEq : minpoly ℚ_[3] (W.thetaD ^ 2) =
        minpoly ℚ_[3] ((W.thetaD ^ 2 : W.D) : K3) :=
      IntermediateField.minpoly_eq (W.thetaD ^ 2)
    have hval : ((W.thetaD ^ 2 : W.D) : K3) = W.θ ^ 2 := by
      simp [Wit.thetaD]
    rw [hminEq, hval, hminK]
  simpa [Q] using hminD

lemma Wit.trace_one (W : Wit) :
    Algebra.trace ℚ_[3] W.D (1 : W.D) = (3 : ℚ_[3]) := by
  simpa [W.finrank_D] using
    (Algebra.trace_algebraMap (R := ℚ_[3]) (S := W.D) (1 : ℚ_[3]))

lemma Wit.trace_thetaD (W : Wit) :
    Algebra.trace ℚ_[3] W.D W.thetaD = 0 := by
  have h := PowerBasis.trace_gen_eq_nextCoeff_minpoly W.powerBasis_D
  rw [W.powerBasis_D_gen, W.minpoly_thetaD] at h
  let P : (ℚ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X - Polynomial.C 1
  have hdeg : P.natDegree = 3 := by
    dsimp [P]
    compute_degree!
  have hnext : P.nextCoeff = 0 := by
    rw [Polynomial.nextCoeff, if_neg (by omega : P.natDegree ≠ 0), hdeg]
    change P.coeff 2 = 0
    dsimp [P]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have h' : Algebra.trace ℚ_[3] W.D W.thetaD = -P.nextCoeff := by
    simpa [P] using h
  rw [hnext] at h'
  simpa using h'

lemma Wit.trace_thetaD_sq (W : Wit) :
    Algebra.trace ℚ_[3] W.D (W.thetaD ^ 2) = -4 := by
  let Q : (ℚ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (4 : ℚ_[3]) * Polynomial.X ^ 2 +
      Polynomial.C (4 : ℚ_[3]) * Polynomial.X - Polynomial.C 1
  let P : (ℚ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ℚ_[3]) * Polynomial.X - Polynomial.C 1
  have hθ_int : IsIntegral ℚ_[3] W.θ := by
    refine ⟨P, cubic_Q3_monic, ?_⟩
    simpa [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using W.hθ
  haveI : FiniteDimensional ℚ_[3] W.D :=
    IntermediateField.adjoin.finiteDimensional hθ_int
  let x : W.D := W.thetaD ^ 2
  let Kx : IntermediateField ℚ_[3] W.D := (ℚ_[3])⟮x⟯
  have hxmin : minpoly ℚ_[3] x = Q := by
    change minpoly ℚ_[3] (W.thetaD ^ 2) = Q
    rw [W.minpoly_thetaD_sq]
  have hx_int : IsIntegral ℚ_[3] x := by
    have hroot : Polynomial.aeval x Q = 0 := by
      rw [← hxmin]
      exact minpoly.aeval ℚ_[3] x
    have hQmonic : Q.Monic := by
      rw [← hxmin]
      exact minpoly.monic
        (show IsIntegral ℚ_[3] x from
          isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x))
    exact ⟨Q, hQmonic, hroot⟩
  have hfinKx : Module.finrank ℚ_[3] Kx = 3 := by
    have hrank := IntermediateField.adjoin.finrank hx_int
    have hdeg : (minpoly ℚ_[3] x).natDegree = 3 := by
      rw [hxmin]
      dsimp [Q]
      compute_degree!
    calc
      Module.finrank ℚ_[3] Kx = Module.finrank ℚ_[3] (ℚ_[3])⟮x⟯ := rfl
      _ = (minpoly ℚ_[3] x).natDegree := hrank
      _ = 3 := hdeg
  have hfactor : Module.finrank Kx W.D = 1 := by
    have htower := Module.finrank_mul_finrank (F := ℚ_[3]) (K := Kx) (A := W.D)
    rw [hfinKx, W.finrank_D] at htower
    omega
  have htrace := trace_eq_finrank_mul_minpoly_nextCoeff (K := ℚ_[3]) (L := W.D) x
  rw [hfactor, hxmin] at htrace
  have hnext : Q.nextCoeff = 4 := by
    have hQdeg : Q.natDegree = 3 := by
      dsimp [Q]
      compute_degree!
    rw [Polynomial.nextCoeff, if_neg (by omega : Q.natDegree ≠ 0), hQdeg]
    change Q.coeff 2 = 4
    dsimp [Q]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  rw [hnext] at htrace
  simpa [x] using htrace

lemma Wit.trace_thetaD_cube (W : Wit) :
    Algebra.trace ℚ_[3] W.D (W.thetaD ^ 3) = 3 := by
  have hrel : W.thetaD ^ 3 = 1 - 2 * W.thetaD := by
    linear_combination W.thetaD_cubic
  calc
    Algebra.trace ℚ_[3] W.D (W.thetaD ^ 3) =
        Algebra.trace ℚ_[3] W.D (1 - 2 * W.thetaD) := by rw [hrel]
    _ = Algebra.trace ℚ_[3] W.D (1 : W.D) -
        2 * Algebra.trace ℚ_[3] W.D W.thetaD := by
      have hsmul : (2 : W.D) * W.thetaD = (2 : ℚ_[3]) • W.thetaD := by
        rw [Algebra.smul_def]
        norm_num [map_ofNat]
      rw [map_sub, hsmul, map_smul, smul_eq_mul]
    _ = 3 := by
      rw [W.trace_one, W.trace_thetaD]
      norm_num

lemma Wit.trace_thetaD_fourth (W : Wit) :
    Algebra.trace ℚ_[3] W.D (W.thetaD ^ 4) = 8 := by
  have hrel : W.thetaD ^ 4 = W.thetaD - 2 * W.thetaD ^ 2 := by
    linear_combination W.thetaD * W.thetaD_cubic
  calc
    Algebra.trace ℚ_[3] W.D (W.thetaD ^ 4) =
        Algebra.trace ℚ_[3] W.D (W.thetaD - 2 * W.thetaD ^ 2) := by rw [hrel]
    _ = Algebra.trace ℚ_[3] W.D W.thetaD -
        2 * Algebra.trace ℚ_[3] W.D (W.thetaD ^ 2) := by
      have hsmul : (2 : W.D) * W.thetaD ^ 2 = (2 : ℚ_[3]) • (W.thetaD ^ 2) := by
        rw [Algebra.smul_def]
        norm_num [map_ofNat]
      rw [map_sub, hsmul, map_smul, smul_eq_mul]
    _ = 8 := by
      rw [W.trace_thetaD, W.trace_thetaD_sq]
      norm_num

lemma Wit.discr_basis_D3 (W : Wit) :
    Algebra.discr ℚ_[3] W.basis_D3 = -59 := by
  rw [Algebra.discr_def]
  have hmat : Algebra.traceMatrix ℚ_[3] W.basis_D3 =
      !![(3 : ℚ_[3]), 0, -4; 0, -4, 3; -4, 3, 8] := by
    have h11 : W.thetaD * W.thetaD = W.thetaD ^ 2 := by ring
    have h12 : W.thetaD * W.thetaD ^ 2 = W.thetaD ^ 3 := by ring
    have h21 : W.thetaD ^ 2 * W.thetaD = W.thetaD ^ 3 := by ring
    have h22 : W.thetaD ^ 2 * W.thetaD ^ 2 = W.thetaD ^ 4 := by ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.traceMatrix_apply, Wit.basis_D3_apply, h11, h12, h21, h22,
        W.trace_one, W.trace_thetaD, W.trace_thetaD_sq,
        W.trace_thetaD_cube, W.trace_thetaD_fourth]
  rw [hmat]
  simp [Matrix.det_fin_three]
  norm_num

lemma Wit.discr_powerBasis_D3 (W : Wit) :
    Algebra.discr ℚ_[3] W.powerBasis_D3.basis = -59 :=
  W.discr_basis_D3

lemma neg59_padicInt_isUnit : IsUnit (-59 : ℤ_[3]) := by
  rw [PadicInt.isUnit_iff]
  change ‖((-59 : ℤ) : ℤ_[3])‖ = 1
  rw [PadicInt.norm_intCast_eq_one_iff]
  norm_num

lemma Wit.isIntegral_mem_adjoin_thetaD (W : Wit) {z : W.D}
    (hz : IsIntegral ℤ_[3] z) :
    z ∈ Algebra.adjoin ℤ_[3] ({W.thetaD} : Set W.D) := by
  let PZ : (ℤ_[3])[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ℤ_[3]) * Polynomial.X - Polynomial.C 1
  have hPZmonic : PZ.Monic := by
    dsimp [PZ]
    rw [show Polynomial.X ^ 3 + Polynomial.C (2 : ℤ_[3]) * Polynomial.X -
          Polynomial.C 1 =
          Polynomial.X ^ 3 + (Polynomial.C (2 : ℤ_[3]) * Polynomial.X -
            Polynomial.C 1) by ring]
    apply Polynomial.monic_X_pow_add
    compute_degree!
  have hgen_int : IsIntegral ℤ_[3] W.powerBasis_D3.gen := by
    change IsIntegral ℤ_[3] W.thetaD
    refine ⟨PZ, hPZmonic, ?_⟩
    change Polynomial.eval₂ (algebraMap ℤ_[3] W.D) W.thetaD PZ = 0
    simpa [PZ, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using W.thetaD_cubic
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin
    (R := ℤ_[3]) (K := ℚ_[3]) (L := W.D) (B := W.powerBasis_D3)
    hgen_int hz
  have hgen_eq : W.powerBasis_D3.gen = W.thetaD := rfl
  rw [W.discr_powerBasis_D3, hgen_eq] at hmem
  obtain ⟨u, hu⟩ := neg59_padicInt_isUnit
  let vZ : ℤ_[3] := (↑u⁻¹ : ℤ_[3])
  have hvZ : vZ * (-59 : ℤ_[3]) = 1 := by
    dsimp [vZ]
    rw [← hu]
    simpa using u.inv_mul
  have hmap59 : algebraMap ℚ_[3] W.D (-59 : ℚ_[3]) =
      algebraMap ℤ_[3] W.D (-59 : ℤ_[3]) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] W.D (-59 : ℤ_[3])]
    congr 1
  let S : Subalgebra ℤ_[3] W.D := Algebra.adjoin ℤ_[3] ({W.thetaD} : Set W.D)
  have hvZ_mem : algebraMap ℤ_[3] W.D vZ ∈ S := S.algebraMap_mem vZ
  have hmul : algebraMap ℤ_[3] W.D vZ * ((-59 : ℚ_[3]) • z) ∈ S :=
    S.mul_mem hvZ_mem hmem
  have heq : algebraMap ℤ_[3] W.D vZ * ((-59 : ℚ_[3]) • z) = z := by
    rw [Algebra.smul_def, hmap59, ← mul_assoc, ← map_mul, hvZ, map_one, one_mul]
  rwa [heq] at hmul

lemma Wit.isIntegral_z3_of_DInt (W : Wit) (x : W.DInt) :
    IsIntegral ℤ_[3] ((x : W.DInt) : W.D) := by
  let xD : W.D := x
  have hxnorm : nrm (xD : K3) ≤ 1 := x.2
  have hx_intQ : IsIntegral ℚ_[3] xD :=
    isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic xD)
  let p : (ℚ_[3])[X] := minpoly ℚ_[3] xD
  have hpmonic : p.Monic := minpoly.monic hx_intQ
  have hspecNorm : spectralNorm ℚ_[3] W.D xD ≤ 1 := by
    rw [spectralNorm.eq_of_tower (K := ℚ_[3]) (E := W.D) (L := K3) xD]
    change nrm (xD : K3) ≤ 1
    exact hxnorm
  have hspec : spectralValue p ≤ 1 := by
    simpa [p, spectralNorm] using hspecNorm
  have hcoeff : ∀ n : ℕ, ‖p.coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff hpmonic).mp hspec
  have hlifts : p ∈ Polynomial.lifts (algebraMap ℤ_[3] ℚ_[3]) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hcoeff n⟩, rfl⟩
  obtain ⟨q, hqmap, hqdeg, hqmonic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlifts hpmonic
  have hcomm : (algebraMap ℚ_[3] W.D).comp (algebraMap ℤ_[3] ℚ_[3]) =
      algebraMap ℤ_[3] W.D := by
    ext a
    exact congrArg (fun z : W.D => (z : K3))
      (IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] W.D a).symm
  have hqeval : Polynomial.aeval xD q = 0 := by
    rw [Polynomial.aeval_eq_aeval_map hcomm q xD, hqmap]
    exact minpoly.aeval ℚ_[3] xD
  refine ⟨q, hqmonic, ?_⟩
  simpa [Polynomial.aeval_def, xD] using hqeval

lemma Wit.DInt_mem_adjoin_thetaD (W : Wit) (x : W.DInt) :
    ((x : W.DInt) : W.D) ∈ Algebra.adjoin ℤ_[3] ({W.thetaD} : Set W.D) :=
  W.isIntegral_mem_adjoin_thetaD (W.isIntegral_z3_of_DInt x)

lemma Wit.adjoin_thetaD_repr (W : Wit) {z : W.D}
    (hz : z ∈ Algebra.adjoin ℤ_[3] ({W.thetaD} : Set W.D)) :
    ∃ a b c : ℤ_[3],
      z = algebraMap ℤ_[3] W.D a +
          algebraMap ℤ_[3] W.D b * W.thetaD +
          algebraMap ℤ_[3] W.D c * W.thetaD ^ 2 := by
  let P : W.D → Prop := fun z =>
    ∃ a b c : ℤ_[3],
      z = algebraMap ℤ_[3] W.D a +
          algebraMap ℤ_[3] W.D b * W.thetaD +
          algebraMap ℤ_[3] W.D c * W.thetaD ^ 2
  change P z
  refine Algebra.adjoin_induction (p := fun x _ => P x) ?mem ?alg ?add ?mul hz
  · intro x hx
    have hxθ : x = W.thetaD := by simpa using hx
    subst x
    refine ⟨0, 1, 0, ?_⟩
    simp
  · intro r
    refine ⟨r, 0, 0, ?_⟩
    simp
  · intro x y _ _ hx hy
    rcases hx with ⟨a, b, c, rfl⟩
    rcases hy with ⟨d, e, f, rfl⟩
    refine ⟨a + d, b + e, c + f, ?_⟩
    simp only [map_add]
    ring
  · intro x y _ _ hx hy
    rcases hx with ⟨a, b, c, rfl⟩
    rcases hy with ⟨d, e, f, rfl⟩
    refine ⟨a * d + b * f + c * e,
      a * e + b * d - 2 * (b * f + c * e) + c * f,
      a * f + b * e + c * d - 2 * c * f, ?_⟩
    simp only [map_add, map_mul, map_sub, map_ofNat]
    linear_combination
      (algebraMap ℤ_[3] W.D b * algebraMap ℤ_[3] W.D f +
        algebraMap ℤ_[3] W.D c * algebraMap ℤ_[3] W.D e +
        algebraMap ℤ_[3] W.D c * algebraMap ℤ_[3] W.D f * W.thetaD) *
      W.thetaD_cubic

lemma Wit.adjoin_thetaD_repr_DInt (W : Wit) {x : W.DInt}
    (hx : ((x : W.DInt) : W.D) ∈ Algebra.adjoin ℤ_[3] ({W.thetaD} : Set W.D)) :
    ∃ a b c : ℤ_[3],
      x = W.z3DInt a + W.z3DInt b * W.thetaInt +
        W.z3DInt c * W.thetaInt ^ 2 := by
  obtain ⟨a, b, c, heq⟩ := W.adjoin_thetaD_repr hx
  refine ⟨a, b, c, ?_⟩
  apply Subtype.ext
  change ((x : W.DInt) : W.D) =
    ((W.z3DInt a + W.z3DInt b * W.thetaInt +
      W.z3DInt c * W.thetaInt ^ 2 : W.DInt) : W.D)
  rw [heq]
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow,
    Wit.z3DInt_coe_WD]
  have hθ : ((W.thetaInt : W.DInt) : W.D) = W.thetaD := rfl
  rw [hθ]

lemma cubic_mod3_irreducible :
    Irreducible (Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X -
      Polynomial.C 1 : (ZMod 3)[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have h : (Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X -
        Polynomial.C 1 : (ZMod 3)[X]).natDegree = 3 := by
      compute_degree!
    rw [h]
    norm_num
  · intro x hx
    rw [Polynomial.IsRoot.def, eval_cubic_mod3] at hx
    fin_cases x <;> exact absurd hx (by decide)

lemma cubic_mod3_monic :
    (Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X -
      Polynomial.C 1 : (ZMod 3)[X]).Monic := by
  rw [show Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X - Polynomial.C 1 =
      Polynomial.X ^ 3 + (Polynomial.C 2 * Polynomial.X - Polynomial.C 1) by ring]
  apply Polynomial.monic_X_pow_add
  compute_degree!

lemma theta_linear_independent {F : Type*} [Field F] [Algebra (ZMod 3) F]
    {θ : F} (hθ : θ ^ 3 + 2 * θ - 1 = 0) :
    ∀ a b c : ZMod 3,
      algebraMap (ZMod 3) F a + algebraMap (ZMod 3) F b * θ +
        algebraMap (ZMod 3) F c * θ ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c hrel
  let P : (ZMod 3)[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X - Polynomial.C 1
  have hProot : Polynomial.aeval θ P = 0 := by
    simpa [P, map_ofNat] using hθ
  have hmin : minpoly (ZMod 3) θ = P :=
    (minpoly.eq_of_irreducible_of_monic cubic_mod3_irreducible hProot cubic_mod3_monic).symm
  let q : (ZMod 3)[X] :=
    Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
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
    Polynomial.eq_zero_of_dvd_of_natDegree_lt
      (by simpa [hmin] using hdvd) (by rw [hdegP]; exact hdegq)
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun p => p.coeff 0) hq0
    simpa [q] using this
  · have := congrArg (fun p => p.coeff 1) hq0
    simpa [q] using this
  · have := congrArg (fun p => p.coeff 2) hq0
    simpa [q] using this

lemma Wit.thetaRes_linear_independent (W : Wit) :
    ∀ a b c : ZMod 3,
      algebraMap (ZMod 3) (Wit.resField W) a +
          algebraMap (ZMod 3) (Wit.resField W) b * W.thetaRes +
          algebraMap (ZMod 3) (Wit.resField W) c * W.thetaRes ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  exact theta_linear_independent W.thetaRes_cubic

lemma Wit.thetaRes_minpoly (W : Wit) :
    minpoly (ZMod 3) W.thetaRes =
      Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X - Polynomial.C 1 := by
  let P : (ZMod 3)[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X - Polynomial.C 1
  have hroot : Polynomial.aeval W.thetaRes P = 0 := by
    have h := W.thetaRes_cubic
    simpa [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using h
  exact (minpoly.eq_of_irreducible_of_monic cubic_mod3_irreducible hroot cubic_mod3_monic).symm

lemma Wit.residue_pow_26_of_not_mem_DMax (W : Wit) {u : W.DInt}
    (hu : u ∉ W.DMax) :
    (Ideal.Quotient.mk W.DMax u) ^ 26 = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let P : (ZMod 3)[X] :=
    Polynomial.X ^ 3 + Polynomial.C (2 : ZMod 3) * Polynomial.X - Polynomial.C 1
  have hPdeg : P.natDegree = 3 := by
    dsimp [P]
    compute_degree!
  have hPirr : Irreducible P := by
    simpa [P] using cubic_mod3_irreducible
  haveI : Fact (Irreducible P) := ⟨hPirr⟩
  let A := AdjoinRoot P
  have hPtheta : P.eval₂ (algebraMap (ZMod 3) (Wit.resField W)) W.thetaRes = 0 := by
    have hroot : Polynomial.aeval W.thetaRes P = 0 := by
      have h := W.thetaRes_cubic
      simpa [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using h
    simpa [Polynomial.aeval_def] using hroot
  let f : A →+* Wit.resField W :=
    AdjoinRoot.lift (algebraMap (ZMod 3) (Wit.resField W)) W.thetaRes hPtheta
  have hf_root : f (AdjoinRoot.root P) = W.thetaRes := by
    dsimp [f]
    rw [AdjoinRoot.lift_root]
  have hf_alg : ∀ r : ZMod 3,
      f (algebraMap (ZMod 3) A r) =
        algebraMap (ZMod 3) (Wit.resField W) r := by
    intro r
    dsimp [f]
    rw [show algebraMap (ZMod 3) A r = AdjoinRoot.of P r by
      exact congrFun (congrArg DFunLike.coe (AdjoinRoot.algebraMap_eq (f := P))) r]
    rw [AdjoinRoot.lift_of]
  obtain ⟨a, b, c, hxeq⟩ :=
    W.adjoin_thetaD_repr_DInt (W.DInt_mem_adjoin_thetaD u)
  let y : Wit.resField W :=
    algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod a) +
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod b) * W.thetaRes +
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod c) * W.thetaRes ^ 2
  have hmk_eq : Ideal.Quotient.mk W.DMax u = y := by
    rw [hxeq]
    simp [y, map_add, map_mul, map_pow, Wit.thetaRes, W.mk_z3DInt_eq]
  have hyne : y ≠ 0 := by
    intro hy0
    apply hu
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_eq, hy0]
  let z : A :=
    algebraMap (ZMod 3) A (PadicInt.toZMod a) +
      algebraMap (ZMod 3) A (PadicInt.toZMod b) * AdjoinRoot.root P +
      algebraMap (ZMod 3) A (PadicInt.toZMod c) * (AdjoinRoot.root P) ^ 2
  have hzmap : f z = y := by
    dsimp [z, y]
    simp only [map_add, map_mul, map_pow]
    rw [hf_alg, hf_alg, hf_alg, hf_root]
  have hzne : z ≠ 0 := by
    intro hz0
    apply hyne
    rw [← hzmap, hz0, map_zero]
  let pb := AdjoinRoot.powerBasis' (g := P) cubic_mod3_monic
  haveI : Module.Finite (ZMod 3) A := pb.finite
  haveI : Fintype A :=
    Fintype.ofEquiv (Fin P.natDegree → ZMod 3) pb.basis.equivFun.toEquiv.symm
  have hfinA : Module.finrank (ZMod 3) A = 3 := by
    have hdim : pb.dim = 3 := by
      change P.natDegree = 3
      exact hPdeg
    rw [PowerBasis.finrank pb, hdim]
  have hcardA : Fintype.card A = 27 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := A), ZMod.card, hfinA]
    norm_num
  have hpowA : z ^ 26 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one z hzne
    rw [hcardA] at h
    simpa using h
  have hpowY : y ^ 26 = 1 := by
    have := congrArg f hpowA
    simpa [map_pow, hzmap] using this
  rw [hmk_eq]
  exact hpowY

lemma Wit.exists_three_mul_of_adjoin_DMax (W : Wit) {x : W.DInt}
    (hxR : ((x : W.DInt) : W.D) ∈ Algebra.adjoin ℤ_[3] ({W.thetaD} : Set W.D))
    (hxMax : x ∈ W.DMax) :
    ∃ v : W.DInt, x = (3 : W.DInt) * v := by
  obtain ⟨a, b, c, hxeq⟩ := W.adjoin_thetaD_repr_DInt hxR
  have hxzero : Ideal.Quotient.mk W.DMax x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hxMax
  have hmk :
      Ideal.Quotient.mk W.DMax (W.z3DInt a) +
          Ideal.Quotient.mk W.DMax (W.z3DInt b) *
            Ideal.Quotient.mk W.DMax W.thetaInt +
          Ideal.Quotient.mk W.DMax (W.z3DInt c) *
            (Ideal.Quotient.mk W.DMax W.thetaInt) ^ 2 = 0 := by
    rw [hxeq] at hxzero
    simpa [map_add, map_mul, map_pow] using hxzero
  rw [W.mk_z3DInt_eq a, W.mk_z3DInt_eq b, W.mk_z3DInt_eq c] at hmk
  change algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod a) +
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod b) * W.thetaRes +
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod c) *
        W.thetaRes ^ 2 = 0 at hmk
  obtain ⟨ha0, hb0, hc0⟩ :=
    W.thetaRes_linear_independent _ _ _ hmk
  have hdiv : ∀ u : ℤ_[3], PadicInt.toZMod u = 0 →
      ∃ u' : ℤ_[3], u = 3 * u' := by
    intro u hu
    have hmem : u ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := by
      change PadicInt.toZMod u = 0
      exact hu
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at hmem
    have hdvd : (3 : ℤ_[3]) ∣ u := by
      simpa using (Ideal.mem_span_singleton.mp hmem)
    rcases hdvd with ⟨u', hu'⟩
    exact ⟨u', hu'⟩
  obtain ⟨a', ha'⟩ := hdiv a ha0
  obtain ⟨b', hb'⟩ := hdiv b hb0
  obtain ⟨c', hc'⟩ := hdiv c hc0
  let v : W.DInt :=
    W.z3DInt a' + W.z3DInt b' * W.thetaInt + W.z3DInt c' * W.thetaInt ^ 2
  refine ⟨v, ?_⟩
  have h3eq : W.z3DInt (3 : ℤ_[3]) = (3 : W.DInt) := by
    simpa using W.z3DInt_natCast 3
  rw [hxeq, ha', hb', hc',
    W.z3DInt_mul, W.z3DInt_mul, W.z3DInt_mul, h3eq]
  dsimp [v]
  ring

/-- In a residue field of characteristic `3` with basis `1, θ, θ²`, the `l`-values of
`θ` and `1 + θ` are independent modulo constants. -/
lemma mod3_l_independent_of_basis {F : Type*} [Field F] [Algebra (ZMod 3) F] {θ : F}
    (hind : ∀ a b c : ZMod 3,
      algebraMap (ZMod 3) F a + algebraMap (ZMod 3) F b * θ +
        algebraMap (ZMod 3) F c * θ ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (i j : ZMod 3)
    (h : ∃ c : ZMod 3,
      algebraMap (ZMod 3) F c =
        algebraMap (ZMod 3) F (2 * j) +
          algebraMap (ZMod 3) F (2 * i + 2 * j) * θ +
          algebraMap (ZMod 3) F j * θ ^ 2) :
    i = 0 ∧ j = 0 := by
  obtain ⟨c, hc⟩ := h
  have hzero : algebraMap (ZMod 3) F (2 * j - c) +
      algebraMap (ZMod 3) F (2 * i + 2 * j) * θ +
      algebraMap (ZMod 3) F j * θ ^ 2 = 0 := by
    rw [map_sub, hc]
    ring
  obtain ⟨-, hb, hj⟩ := hind _ _ _ hzero
  have hi : (2 : ZMod 3) * i = 0 := by
    have := hb
    rw [hj] at this
    simpa using this
  exact ⟨(mul_eq_zero.mp hi).resolve_left (by decide), hj⟩

lemma Wit.mod3_l_independent_resField (W : Wit) (i j : ZMod 3)
    (h : ∃ c : ZMod 3,
      algebraMap (ZMod 3) (Wit.resField W) c =
        algebraMap (ZMod 3) (Wit.resField W) (2 * j) +
          algebraMap (ZMod 3) (Wit.resField W) (2 * i + 2 * j) * W.thetaRes +
          algebraMap (ZMod 3) (Wit.resField W) j * W.thetaRes ^ 2) :
    i = 0 ∧ j = 0 := by
  exact mod3_l_independent_of_basis W.thetaRes_linear_independent i j h

/-- The value `l(θ) = (θ^26 - 1) / 3` represented integrally in `W.DInt`. -/
noncomputable def Wit.lThetaInt (W : Wit) : W.DInt :=
  2 * W.thetaInt + 3 * (-233 + 1082 * W.thetaInt - 1255 * W.thetaInt ^ 2)

lemma Wit.three_mul_lThetaInt (W : Wit) :
    3 * W.lThetaInt = W.thetaInt ^ 26 - 1 := by
  rw [show W.thetaInt ^ 26 = 1 + 6 * W.thetaInt +
      9 * (-233 + 1082 * W.thetaInt - 1255 * W.thetaInt ^ 2) from
      theta_pow_26_eq W.thetaInt_cubic]
  dsimp [Wit.lThetaInt]
  ring

/-- The value `l(1 + θ) = ((1 + θ)^26 - 1) / 3` represented integrally in `W.DInt`. -/
noncomputable def Wit.lOnePlusThetaInt (W : Wit) : W.DInt :=
  2 + 2 * W.thetaInt + W.thetaInt ^ 2 +
    3 * (-8070 + 11756 * W.thetaInt + 22334 * W.thetaInt ^ 2)

lemma Wit.three_mul_lOnePlusThetaInt (W : Wit) :
    3 * W.lOnePlusThetaInt = (1 + W.thetaInt) ^ 26 - 1 := by
  rw [show (1 + W.thetaInt) ^ 26 = 7 + 6 * W.thetaInt + 3 * W.thetaInt ^ 2 +
      9 * (-8070 + 11756 * W.thetaInt + 22334 * W.thetaInt ^ 2) from
      one_add_theta_pow_26_eq W.thetaInt_cubic]
  dsimp [Wit.lOnePlusThetaInt]
  ring

lemma Wit.three_eq_zero_res (W : Wit) : (3 : Wit.resField W) = 0 := by
  change (3 : W.DInt ⧸ W.DMax) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr W.three_mem_DMax

lemma Wit.lThetaRes_eq (W : Wit) :
    Ideal.Quotient.mk W.DMax W.lThetaInt = 2 * W.thetaRes := by
  have h3mk : (Ideal.Quotient.mk W.DMax) (3 : W.DInt) = 0 := by
    rw [map_ofNat]
    exact W.three_eq_zero_res
  have h2mk : (Ideal.Quotient.mk W.DMax) (2 : W.DInt) = 2 := map_ofNat _ 2
  dsimp [Wit.lThetaInt, Wit.thetaRes]
  simp [h2mk, h3mk]

lemma Wit.lOnePlusThetaRes_eq (W : Wit) :
    Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt =
      2 + 2 * W.thetaRes + W.thetaRes ^ 2 := by
  have h3mk : (Ideal.Quotient.mk W.DMax) (3 : W.DInt) = 0 := by
    rw [map_ofNat]
    exact W.three_eq_zero_res
  have h2mk : (Ideal.Quotient.mk W.DMax) (2 : W.DInt) = 2 := map_ofNat _ 2
  dsimp [Wit.lOnePlusThetaInt, Wit.thetaRes]
  simp [h2mk, h3mk]

lemma Wit.lTheta_lOneRes_independent (W : Wit) (a b : ZMod 3)
    (h : ∃ c : ZMod 3,
      algebraMap (ZMod 3) (Wit.resField W) c =
        algebraMap (ZMod 3) (Wit.resField W) a *
            Ideal.Quotient.mk W.DMax W.lThetaInt +
          algebraMap (ZMod 3) (Wit.resField W) b *
            Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt) :
    a = 0 ∧ b = 0 := by
  obtain ⟨c, hc⟩ := h
  apply W.mod3_l_independent_resField a b
  refine ⟨c, ?_⟩
  rw [hc, W.lThetaRes_eq, W.lOnePlusThetaRes_eq]
  simp only [map_add, map_mul, map_ofNat, map_one]
  ring

lemma Wit.res_of_F_lThetaInt (W : Wit) {F : Gal3} (hF : IsFrobLift F)
    (hFD : ∀ x : W.DInt, ∃ y : W.DInt, ((y : W.DInt) : K3) = F ((x : W.DInt) : K3))
    {zTheta : W.DInt} (hzTheta : ((zTheta : W.DInt) : K3) = F ((W.thetaInt : W.DInt) : K3))
    {y : W.DInt} (hy : ((y : W.DInt) : K3) = F ((W.lThetaInt : W.DInt) : K3)) :
    Ideal.Quotient.mk W.DMax y =
      (Ideal.Quotient.mk W.DMax W.lThetaInt) ^ 3 := by
  let S : W.DInt := -233 + 1082 * W.thetaInt - 1255 * W.thetaInt ^ 2
  obtain ⟨w, hw⟩ := hFD S
  have hy_eq : y = 2 * zTheta + 3 * w := by
    apply Subtype.ext
    apply Subtype.ext
    have hl : ((W.lThetaInt : W.DInt) : K3) =
        2 * ((W.thetaInt : W.DInt) : K3) + 3 * ((S : W.DInt) : K3) := by
      have hcoe2 : (((2 : W.DInt) : W.D) : K3) = (2 : K3) := by
        change ((((2 : ℕ) : W.DInt) : W.D) : K3) = ((2 : ℕ) : K3)
        exact W.DInt_coe_nat 2
      have hcoe3 : (((3 : W.DInt) : W.D) : K3) = (3 : K3) := by
        change ((((3 : ℕ) : W.DInt) : W.D) : K3) = ((3 : ℕ) : K3)
        exact W.DInt_coe_nat 3
      dsimp [Wit.lThetaInt, S]
      rw [hcoe2, hcoe3]
    have hyK : ((y : W.DInt) : K3) =
        2 * ((zTheta : W.DInt) : K3) + 3 * ((w : W.DInt) : K3) := by
      calc
        ((y : W.DInt) : K3) = F ((W.lThetaInt : W.DInt) : K3) := hy
        _ = F (2 * ((W.thetaInt : W.DInt) : K3) +
            3 * ((S : W.DInt) : K3)) := by rw [hl]
        _ = 2 * F ((W.thetaInt : W.DInt) : K3) +
            3 * F ((S : W.DInt) : K3) := by
              simp [map_add, map_mul, map_ofNat]
        _ = 2 * ((zTheta : W.DInt) : K3) + 3 * ((w : W.DInt) : K3) := by
              rw [hzTheta, hw]
    exact hyK
  have hzres : Ideal.Quotient.mk W.DMax zTheta = W.thetaRes ^ 3 :=
    W.res_of_F_theta hF hzTheta
  have h3 := W.three_eq_zero_res
  have h8 : (8 : Wit.resField W) = 2 := by
    calc
      (8 : Wit.resField W) = 2 + 2 * 3 := by norm_num
      _ = 2 := by rw [h3]; ring
  have h2cube : (2 : Wit.resField W) ^ 3 = 2 := by
    calc
      (2 : Wit.resField W) ^ 3 = 8 := by norm_num
      _ = 2 := h8
  rw [hy_eq]
  calc
    Ideal.Quotient.mk W.DMax (2 * zTheta + 3 * w) =
        2 * W.thetaRes ^ 3 + 3 * Ideal.Quotient.mk W.DMax w := by
          simp [map_add, map_mul, map_ofNat, hzres]
    _ = 2 * W.thetaRes ^ 3 := by rw [h3]; ring
    _ = (2 * W.thetaRes) ^ 3 := by
          rw [mul_pow, h2cube]
    _ = (Ideal.Quotient.mk W.DMax W.lThetaInt) ^ 3 := by
          rw [W.lThetaRes_eq]

lemma char3_cube_quad_expansion (R : Type*) [CommRing R] [CharP R 3] (x : R) :
    (2 + 2 * x + x ^ 2) ^ 3 = 2 + 2 * x ^ 3 + x ^ 6 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  have h8 : (8 : R) = 2 := by
    calc
      (8 : R) = 2 + 2 * 3 := by norm_num
      _ = 2 := by rw [h3]; ring
  have h2cube : (2 : R) ^ 3 = 2 := by
    calc
      (2 : R) ^ 3 = 8 := by norm_num
      _ = 2 := h8
  calc
    (2 + 2 * x + x ^ 2) ^ 3 = (2 + (2 * x + x ^ 2)) ^ 3 := by ring
    _ = 2 ^ 3 + (2 * x + x ^ 2) ^ 3 := add_pow_char ..
    _ = 2 ^ 3 + ((2 * x) ^ 3 + (x ^ 2) ^ 3) := by rw [add_pow_char]
    _ = 2 + 2 * x ^ 3 + x ^ 6 := by
      rw [h2cube, mul_pow, h2cube]
      rw [show (x ^ 2) ^ 3 = x ^ 6 by rw [← pow_mul]]
      rw [add_assoc]

lemma ZMod3_cube (x : ZMod 3) : x ^ 3 = x := by
  exact ZMod.pow_card (p := 3) x

lemma char3_add_cube {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact add_pow_char ..

lemma Wit.res_of_F_lOnePlusThetaInt (W : Wit) {F : Gal3} (hF : IsFrobLift F)
    (hFD : ∀ x : W.DInt, ∃ y : W.DInt, ((y : W.DInt) : K3) = F ((x : W.DInt) : K3))
    {zTheta : W.DInt} (hzTheta : ((zTheta : W.DInt) : K3) = F ((W.thetaInt : W.DInt) : K3))
    {y : W.DInt} (hy : ((y : W.DInt) : K3) = F ((W.lOnePlusThetaInt : W.DInt) : K3)) :
    Ideal.Quotient.mk W.DMax y =
      (Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt) ^ 3 := by
  let S : W.DInt := -8070 + 11756 * W.thetaInt + 22334 * W.thetaInt ^ 2
  obtain ⟨w, hw⟩ := hFD S
  have hcoe2 : (((2 : W.DInt) : W.D) : K3) = (2 : K3) := by
    change ((((2 : ℕ) : W.DInt) : W.D) : K3) = ((2 : ℕ) : K3)
    exact W.DInt_coe_nat 2
  have hcoe3 : (((3 : W.DInt) : W.D) : K3) = (3 : K3) := by
    change ((((3 : ℕ) : W.DInt) : W.D) : K3) = ((3 : ℕ) : K3)
    exact W.DInt_coe_nat 3
  have hy_eq : y = 2 + 2 * zTheta + zTheta ^ 2 + 3 * w := by
    apply Subtype.ext
    apply Subtype.ext
    have hl : ((W.lOnePlusThetaInt : W.DInt) : K3) =
        2 + 2 * ((W.thetaInt : W.DInt) : K3) +
          ((W.thetaInt : W.DInt) : K3) ^ 2 + 3 * ((S : W.DInt) : K3) := by
      dsimp [Wit.lOnePlusThetaInt, S]
      rw [hcoe2, hcoe3]
    have hyK : ((y : W.DInt) : K3) =
        2 + 2 * ((zTheta : W.DInt) : K3) +
          ((zTheta : W.DInt) : K3) ^ 2 + 3 * ((w : W.DInt) : K3) := by
      calc
        ((y : W.DInt) : K3) = F ((W.lOnePlusThetaInt : W.DInt) : K3) := hy
        _ = F (2 + 2 * ((W.thetaInt : W.DInt) : K3) +
              ((W.thetaInt : W.DInt) : K3) ^ 2 + 3 * ((S : W.DInt) : K3)) := by rw [hl]
        _ = 2 + 2 * F ((W.thetaInt : W.DInt) : K3) +
              (F ((W.thetaInt : W.DInt) : K3)) ^ 2 + 3 * F ((S : W.DInt) : K3) := by
                simp [map_add, map_mul, map_pow, map_ofNat]
        _ = 2 + 2 * ((zTheta : W.DInt) : K3) +
              ((zTheta : W.DInt) : K3) ^ 2 + 3 * ((w : W.DInt) : K3) := by
                rw [hzTheta, hw]
    exact hyK
  have hzres : Ideal.Quotient.mk W.DMax zTheta = W.thetaRes ^ 3 :=
    W.res_of_F_theta hF hzTheta
  have h3 := W.three_eq_zero_res
  rw [hy_eq]
  calc
    Ideal.Quotient.mk W.DMax (2 + 2 * zTheta + zTheta ^ 2 + 3 * w) =
        2 + 2 * W.thetaRes ^ 3 + (W.thetaRes ^ 3) ^ 2 +
          3 * Ideal.Quotient.mk W.DMax w := by
          simp [map_add, map_mul, map_pow, map_ofNat, hzres]
    _ = 2 + 2 * W.thetaRes ^ 3 + (W.thetaRes ^ 3) ^ 2 := by
          have hzero : (3 : Wit.resField W) * Ideal.Quotient.mk W.DMax w = 0 := by
            rw [h3, zero_mul]
          rw [hzero, add_zero]
    _ = 2 + 2 * W.thetaRes ^ 3 + W.thetaRes ^ 6 := by
          rw [show (W.thetaRes ^ 3) ^ 2 = W.thetaRes ^ 6 by
            rw [← pow_mul]]
    _ = (2 + 2 * W.thetaRes + W.thetaRes ^ 2) ^ 3 := by
          exact (char3_cube_quad_expansion (Wit.resField W) W.thetaRes).symm
    _ = (Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt) ^ 3 := by
          exact congrArg (fun z : Wit.resField W => z ^ 3) (W.lOnePlusThetaRes_eq).symm

lemma Wit.thetaRes_pow_26 (W : Wit) : W.thetaRes ^ 26 = 1 := by
  have h3 : (3 : Wit.resField W) = 0 := W.three_eq_zero_res
  have h6 : (6 : Wit.resField W) = 0 := by
    calc
      (6 : Wit.resField W) = 2 * 3 := by norm_num
      _ = 0 := by rw [h3, mul_zero]
  have h9 : (9 : Wit.resField W) = 0 := by
    calc
      (9 : Wit.resField W) = 3 * 3 := by norm_num
      _ = 0 := by rw [h3, mul_zero]
  have h := theta_pow_26_eq (R := Wit.resField W) W.thetaRes_cubic
  rw [h]
  simp [h6, h9]

lemma nrm_three_eq : nrm (3 : K3) = (1 / 3 : ℝ) := by
  calc
    nrm (3 : K3) = ‖((3 : ℕ) : ℚ_[3])‖ := by
      change nrm ((3 : ℕ) : K3) = _
      exact nrm_natCast 3
    _ = ‖(3 : ℚ_[3])‖ := by norm_num
    _ = (1 / 3 : ℝ) := by
      simpa using (Padic.norm_p (p := 3))

lemma Wit.DMax_eq_span_three (W : Wit) :
    W.DMax = Ideal.span {(3 : W.DInt)} := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_span_singleton]
    obtain ⟨v, hv⟩ := W.exists_three_mul_of_adjoin_DMax
      (W.DInt_mem_adjoin_thetaD x) hx
    exact ⟨v, hv⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact W.three_mem_DMax

lemma Wit.nrm_le_third_of_mem_DMax (W : Wit) {x : W.DInt} (hx : x ∈ W.DMax) :
    nrm ((x : W.DInt) : K3) ≤ (1 / 3 : ℝ) := by
  obtain ⟨v, hv⟩ := W.exists_three_mul_of_adjoin_DMax
    (W.DInt_mem_adjoin_thetaD x) hx
  have hxK : ((x : W.DInt) : K3) = (3 : K3) * ((v : W.DInt) : K3) := by
    have h := congrArg (fun z : W.DInt => ((z : W.DInt) : K3)) hv
    have h3coe : (((3 : W.DInt) : W.D) : K3) = (3 : K3) := W.DInt_coe_nat 3
    simpa [map_mul, map_ofNat, h3coe] using h
  have hvnorm : ‖((v : W.DInt) : K3)‖ ≤ 1 := by
    rw [← nrm_eq_norm]
    exact v.2
  have h3norm : ‖(3 : K3)‖ = (1 / 3 : ℝ) := by
    rw [← nrm_eq_norm, nrm_three_eq]
  rw [hxK, nrm_eq_norm, norm_mul, h3norm]
  calc
    (1 / 3 : ℝ) * ‖((v : W.DInt) : K3)‖ ≤ (1 / 3 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hvnorm (by norm_num)
    _ = (1 / 3 : ℝ) := by norm_num

lemma Wit.cube_sub_one_mem_norm (W : Wit) {y : W.DInt} (hy : y ∈ W.DMax) :
    ((1 + y) ^ 3 - 1 : W.DInt) ∈ W.DMax ∧
      nrm ((((1 + y) ^ 3 - 1 : W.DInt) : W.DInt) : K3) ≤
        (1 / 3 : ℝ) * nrm ((y : W.DInt) : K3) := by
  let y1 : W.DInt := (1 + y) ^ 3 - 1
  let f : W.DInt := 3 + 3 * y + y ^ 2
  have hfac : y1 = y * f := by
    dsimp [y1, f]
    ring
  have hf_mem : f ∈ W.DMax := by
    dsimp [f]
    have h3 : (3 : W.DInt) ∈ W.DMax := W.three_mem_DMax
    have h3y : (3 : W.DInt) * y ∈ W.DMax :=
      W.DMax.mul_mem_right y h3
    have hy2 : y ^ 2 ∈ W.DMax := by
      rw [pow_two]
      exact W.DMax.mul_mem_right y hy
    exact W.DMax.add_mem (W.DMax.add_mem h3 h3y) hy2
  have hy1_mem : y1 ∈ W.DMax := by
    rw [hfac]
    exact W.DMax.mul_mem_right f hy
  have hf_norm : nrm ((f : W.DInt) : K3) ≤ (1 / 3 : ℝ) :=
    W.nrm_le_third_of_mem_DMax hf_mem
  have hy1K : ((y1 : W.DInt) : K3) =
      ((y : W.DInt) : K3) * ((f : W.DInt) : K3) := by
    have h := congrArg (fun z : W.DInt => ((z : W.DInt) : K3)) hfac
    change Wit.DIntToK3 W y1 = Wit.DIntToK3 W (y * f) at h
    rw [map_mul] at h
    exact h
  refine ⟨?_, ?_⟩
  · simpa [y1] using hy1_mem
  · change nrm ((y1 : W.DInt) : K3) ≤
      (1 / 3 : ℝ) * nrm ((y : W.DInt) : K3)
    rw [hy1K, nrm_eq_norm, norm_mul]
    have hfnormQ : ‖((f : W.DInt) : K3)‖ ≤ (1 / 3 : ℝ) := by
      rw [← nrm_eq_norm]
      exact hf_norm
    have hynormQ : ‖((y : W.DInt) : K3)‖ = nrm ((y : W.DInt) : K3) :=
      nrm_eq_norm _
    rw [hynormQ]
    calc
      nrm ((y : W.DInt) : K3) * ‖((f : W.DInt) : K3)‖ ≤
          nrm ((y : W.DInt) : K3) * (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hfnormQ (by rw [nrm_eq_norm]; exact norm_nonneg _)
      _ = (1 / 3 : ℝ) * nrm ((y : W.DInt) : K3) := by ring

lemma Wit.pow27_sub_one_mem_norm (W : Wit) {y : W.DInt} (hy : y ∈ W.DMax) :
    ((1 + y) ^ 27 - 1 : W.DInt) ∈ W.DMax ∧
      nrm ((((1 + y) ^ 27 - 1 : W.DInt) : W.DInt) : K3) ≤
        (1 / 27 : ℝ) * nrm ((y : W.DInt) : K3) := by
  let y1 : W.DInt := (1 + y) ^ 3 - 1
  have h1mem : y1 ∈ W.DMax := by
    have := (W.cube_sub_one_mem_norm hy).1
    simpa [y1] using this
  have h1norm : nrm ((y1 : W.DInt) : K3) ≤
      (1 / 3 : ℝ) * nrm ((y : W.DInt) : K3) := by
    have := (W.cube_sub_one_mem_norm hy).2
    simpa [y1] using this
  let y2 : W.DInt := (1 + y1) ^ 3 - 1
  have h2mem : y2 ∈ W.DMax := by
    have := (W.cube_sub_one_mem_norm h1mem).1
    simpa [y2] using this
  have h2norm : nrm ((y2 : W.DInt) : K3) ≤
      (1 / 3 : ℝ) * nrm ((y1 : W.DInt) : K3) := by
    have := (W.cube_sub_one_mem_norm h1mem).2
    simpa [y2] using this
  let y3 : W.DInt := (1 + y2) ^ 3 - 1
  have h3mem : y3 ∈ W.DMax := by
    have := (W.cube_sub_one_mem_norm h2mem).1
    simpa [y3] using this
  have h3norm : nrm ((y3 : W.DInt) : K3) ≤
      (1 / 3 : ℝ) * nrm ((y2 : W.DInt) : K3) := by
    have := (W.cube_sub_one_mem_norm h2mem).2
    simpa [y3] using this
  have e1 : 1 + y1 = (1 + y) ^ 3 := by
    dsimp [y1]
    ring
  have e2 : 1 + y2 = (1 + y) ^ 9 := by
    calc
      1 + y2 = (1 + y1) ^ 3 := by dsimp [y2]; ring
      _ = ((1 + y) ^ 3) ^ 3 := by rw [e1]
      _ = (1 + y) ^ 9 := by rw [← pow_mul]
  have e3 : 1 + y3 = (1 + y) ^ 27 := by
    calc
      1 + y3 = (1 + y2) ^ 3 := by dsimp [y3]; ring
      _ = ((1 + y) ^ 9) ^ 3 := by rw [e2]
      _ = (1 + y) ^ 27 := by rw [← pow_mul]
  have hy3eq : ((1 + y) ^ 27 - 1 : W.DInt) = y3 := by
    linear_combination e3
  refine ⟨?_, ?_⟩
  · rw [hy3eq]
    exact h3mem
  · rw [hy3eq]
    calc
      nrm ((y3 : W.DInt) : K3) ≤
          (1 / 3 : ℝ) * nrm ((y2 : W.DInt) : K3) := h3norm
      _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) * nrm ((y1 : W.DInt) : K3)) :=
        mul_le_mul_of_nonneg_left h2norm (by norm_num)
      _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) *
            ((1 / 3 : ℝ) * nrm ((y : W.DInt) : K3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1norm (by norm_num))
          (by norm_num)
      _ = (1 / 27 : ℝ) * nrm ((y : W.DInt) : K3) := by ring

lemma Wit.thetaRes_not_algebraMap (W : Wit) (c : ZMod 3) :
    W.thetaRes ≠ algebraMap (ZMod 3) (Wit.resField W) c := by
  intro h
  have hrel : algebraMap (ZMod 3) (Wit.resField W) (-c) +
      algebraMap (ZMod 3) (Wit.resField W) (1 : ZMod 3) * W.thetaRes +
      algebraMap (ZMod 3) (Wit.resField W) (0 : ZMod 3) * W.thetaRes ^ 2 = 0 := by
    rw [h]
    simp only [map_neg, map_one, map_zero, one_mul, zero_mul, add_zero]
    ring
  have hb := (W.thetaRes_linear_independent (-c) 1 0 hrel).2.1
  exact one_ne_zero hb

lemma Wit.exists_root_unity_D (W : Wit) :
    ∃ ζ : W.D, ζ ^ 26 = 1 ∧
      ∃ ζInt : W.DInt, ((ζInt : W.DInt) : W.D) = ζ ∧
        Ideal.Quotient.mk W.DMax ζInt = W.thetaRes := by
  let zInt : ℕ → W.DInt := fun n => W.thetaInt ^ (27 ^ n)
  have hzInt_succ : ∀ n, zInt (n + 1) = zInt n ^ 27 := by
    intro n
    dsimp [zInt]
    rw [show (27 : ℕ) ^ (n + 1) = 27 ^ n * 27 by rw [pow_succ], pow_mul]
  let y : ℕ → W.DInt := fun n => zInt n ^ 26 - 1
  have hy_bounds : ∀ n, y n ∈ W.DMax ∧
      nrm ((y n : W.DInt) : K3) ≤ (1 / 3 : ℝ) * (1 / 27 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
        have hzero : Ideal.Quotient.mk W.DMax (y 0) = 0 := by
          dsimp [y, zInt]
          change Ideal.Quotient.mk W.DMax ((W.thetaInt ^ 1) ^ 26 - 1) = 0
          rw [pow_one, map_sub, map_pow, map_one]
          change (Ideal.Quotient.mk W.DMax W.thetaInt) ^ 26 - 1 = 0
          rw [show Ideal.Quotient.mk W.DMax W.thetaInt = W.thetaRes from rfl,
            W.thetaRes_pow_26, sub_self]
        have hmem0 : y 0 ∈ W.DMax := Ideal.Quotient.eq_zero_iff_mem.mp hzero
        refine ⟨hmem0, ?_⟩
        simpa using W.nrm_le_third_of_mem_DMax hmem0
    | succ n ih =>
        have hsucc_eq : y (n + 1) = (1 + y n) ^ 27 - 1 := by
          change zInt (n + 1) ^ 26 - 1 = (1 + y n) ^ 27 - 1
          rw [hzInt_succ n]
          calc
            (zInt n ^ 27) ^ 26 - 1 = zInt n ^ (27 * 26) - 1 := by rw [pow_mul]
            _ = zInt n ^ (26 * 27) - 1 := by
              rw [show 27 * 26 = 26 * 27 by norm_num]
            _ = (zInt n ^ 26) ^ 27 - 1 := by rw [pow_mul]
            _ = (1 + y n) ^ 27 - 1 := by
              have h2 : zInt n ^ 26 = 1 + y n := by
                dsimp [y]
                ring
              rw [h2]
        have hpow := W.pow27_sub_one_mem_norm ih.1
        refine ⟨?_, ?_⟩
        · rw [hsucc_eq]
          exact hpow.1
        · rw [hsucc_eq]
          calc
            nrm ((((1 + y n) ^ 27 - 1 : W.DInt) : W.DInt) : K3) ≤
                (1 / 27 : ℝ) * nrm ((y n : W.DInt) : K3) := hpow.2
            _ ≤ (1 / 27 : ℝ) * ((1 / 3 : ℝ) * (1 / 27 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left ih.2 (by norm_num)
            _ = (1 / 3 : ℝ) * (1 / 27 : ℝ) ^ (n + 1) := by
              rw [pow_succ]
              ring
  let nf : NormedField W.D := spectralNorm.normedField ℚ_[3] W.D
  letI : NormedField W.D := nf
  letI : MetricSpace W.D := nf.toMetricSpace
  letI : PseudoMetricSpace W.D := nf.toMetricSpace.toPseudoMetricSpace
  letI : UniformSpace W.D := nf.toMetricSpace.toUniformSpace
  letI : TopologicalSpace W.D := nf.toMetricSpace.toUniformSpace.toTopologicalSpace
  haveI : CompleteSpace W.D := spectralNorm.completeSpace (K := ℚ_[3]) (L := W.D)
  let z : ℕ → W.D := fun n => ((zInt n : W.DInt) : W.D)
  have hnormD (x : W.D) : ‖x‖ = nrm (x : K3) := by
    change spectralNorm ℚ_[3] W.D x = nrm (x : K3)
    rw [spectralNorm.eq_of_tower (K := ℚ_[3]) (E := W.D) (L := K3) x]
    rfl
  have hzK (n : ℕ) : ((z n : W.D) : K3) = W.θ ^ (27 ^ n) := by
    dsimp [z, zInt]
    change Wit.DIntToK3 W (W.thetaInt ^ (27 ^ n)) = W.θ ^ (27 ^ n)
    rw [map_pow]
    change (((W.thetaInt : W.DInt) : K3)) ^ (27 ^ n) = W.θ ^ (27 ^ n)
    have hθIntK : ((W.thetaInt : W.DInt) : K3) = W.θ := rfl
    rw [hθIntK]
  have hθnorm : ‖W.θ‖ = 1 := by
    rw [← nrm_eq_norm]
    exact W.nrm_theta_eq_one
  have hznorm (n : ℕ) : ‖z n‖ = 1 := by
    rw [hnormD (z n), nrm_eq_norm, hzK n, norm_pow, hθnorm, one_pow]
  have hdiffD (n : ℕ) : zInt (n + 1) - zInt n = zInt n * y n := by
    rw [hzInt_succ n]
    dsimp [y]
    ring
  have hdiffW (n : ℕ) : z (n + 1) - z n =
      z n * ((y n : W.DInt) : W.D) := by
    apply Subtype.ext
    change (((zInt (n + 1) : W.DInt) : W.D) : K3) -
        (((zInt n : W.DInt) : W.D) : K3) =
      (((zInt n : W.DInt) : W.D) : K3) *
        (((y n : W.DInt) : W.D) : K3)
    have h := congrArg (fun u : W.DInt => ((u : W.DInt) : K3)) (hdiffD n)
    change Wit.DIntToK3 W (zInt (n + 1) - zInt n) =
      Wit.DIntToK3 W (zInt n * y n) at h
    rw [map_sub, map_mul] at h
    exact h
  have hdist_le (n : ℕ) :
      dist (z n) (z (n + 1)) ≤ (1 / 3 : ℝ) * (1 / 27 : ℝ) ^ n := by
    rw [NormedField.dist_eq, show -z n + z (n + 1) = z (n + 1) - z n by ring,
      hdiffW n, norm_mul, hznorm n, one_mul, hnormD]
    exact (hy_bounds n).2
  have hcauchy : CauchySeq z :=
    cauchySeq_of_le_geometric (f := z) (C := (1 / 3 : ℝ)) (r := (1 / 27 : ℝ))
      (by norm_num) hdist_le
  obtain ⟨ζ, hζlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hseq_eq : (fun n => (z n) ^ 27) = fun n => z (n + 1) := by
    funext n
    apply Subtype.ext
    change (((z n : W.D) : K3)) ^ 27 = ((z (n + 1) : W.D) : K3)
    rw [hzK n, hzK (n + 1), ← pow_mul, pow_succ]
  have hpow27 : ζ ^ 27 = ζ := by
    have hpowt : Filter.Tendsto (fun n => (z n) ^ 27) Filter.atTop (nhds (ζ ^ 27)) :=
      hζlim.pow 27
    have hshift : Filter.Tendsto (fun n => z (n + 1)) Filter.atTop (nhds ζ) :=
      hζlim.comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hpowt (by rwa [hseq_eq])
  have hdist_bound : dist (z 0) ζ ≤
      (1 / 3 : ℝ) * (1 / 27 : ℝ) ^ 0 / (1 - 1 / 27) :=
    dist_le_of_le_geometric_of_tendsto (f := z) (C := (1 / 3 : ℝ)) (r := (1 / 27 : ℝ))
      (by norm_num) hdist_le hζlim 0
  have hdist0_lt : dist (z 0) ζ < 1 := by
    refine lt_of_le_of_lt hdist_bound ?_
    norm_num
  have hnorm_neg : nrm (((-z 0 + ζ : W.D) : K3)) < 1 := by
    have h := hdist0_lt
    rw [NormedField.dist_eq, hnormD] at h
    exact h
  have hz0K : ((z 0 : W.D) : K3) = W.θ := by
    rw [hzK 0, show (27 : ℕ) ^ 0 = 1 by norm_num, pow_one]
  have hdiff_theta_norm : ‖(ζ : K3) - W.θ‖ < 1 := by
    rw [← nrm_eq_norm]
    have hval : (((-z 0 + ζ : W.D) : K3)) = (ζ : K3) - W.θ := by
      change -((z 0 : K3)) + ((ζ : W.D) : K3) = (ζ : K3) - W.θ
      rw [hz0K]
      ring
    rw [← hval]
    exact hnorm_neg
  have hζ_le : nrm (ζ : K3) ≤ 1 := by
    rw [nrm_eq_norm]
    have hζeq' : ((ζ : K3) - W.θ) + W.θ = (ζ : K3) := by ring
    calc
      ‖(ζ : K3)‖ = ‖((ζ : K3) - W.θ) + W.θ‖ := by rw [hζeq']
      _ ≤ max ‖(ζ : K3) - W.θ‖ ‖W.θ‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (le_of_lt hdiff_theta_norm) (le_of_eq hθnorm)
  let ζInt : W.DInt := ⟨ζ, hζ_le⟩
  have hnrm_diff : nrm ((((ζInt - W.thetaInt : W.DInt) : W.D) : K3)) < 1 := by
    have hval : ((((ζInt - W.thetaInt : W.DInt) : W.D) : K3)) =
        (ζ : K3) - W.θ := by
      change (((ζInt - W.thetaInt : W.DInt) : W.D) : K3) = _
      have hsub : (((ζInt - W.thetaInt : W.DInt) : W.D) : K3) =
          (((ζInt : W.DInt) : W.D) : K3) -
            (((W.thetaInt : W.DInt) : W.D) : K3) := by
        change Wit.DIntToK3 W (ζInt - W.thetaInt) =
          Wit.DIntToK3 W ζInt - Wit.DIntToK3 W W.thetaInt
        rw [map_sub]
      rw [hsub]
      rfl
    rw [hval, nrm_eq_norm]
    exact hdiff_theta_norm
  have hζInt_max : ζInt - W.thetaInt ∈ W.DMax := by
    change nrm ((((ζInt - W.thetaInt : W.DInt) : W.D) : K3)) < 1
    exact hnrm_diff
  have hquot : Ideal.Quotient.mk W.DMax ζInt = W.thetaRes := by
    have hzero : Ideal.Quotient.mk W.DMax (ζInt - W.thetaInt) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hζInt_max
    rw [map_sub] at hzero
    have htheta : Ideal.Quotient.mk W.DMax W.thetaInt = W.thetaRes := rfl
    rw [htheta] at hzero
    exact sub_eq_zero.mp hzero
  have hthetaRes_ne : W.thetaRes ≠ 0 := by
    intro h0
    have h := W.thetaRes_cubic
    rw [h0] at h
    norm_num at h
  have hζInt_ne : ζInt ≠ 0 := by
    intro h0
    have hmk0 : Ideal.Quotient.mk W.DMax ζInt = 0 := by rw [h0, map_zero]
    rw [hquot] at hmk0
    exact hthetaRes_ne hmk0
  have hζne : ζ ≠ 0 := by
    intro h0
    apply hζInt_ne
    apply Subtype.ext
    exact h0
  have hpow26 : ζ ^ 26 = 1 := by
    rw [show (27 : ℕ) = 26 + 1 by norm_num, pow_succ] at hpow27
    have h' : ζ ^ 26 * ζ = 1 * ζ := by simpa using hpow27
    exact mul_right_cancel₀ hζne h'
  exact ⟨ζ, hpow26, ζInt, rfl, hquot⟩

theorem Wit.D_le_Qur (W : Wit) : W.D ≤ Qur := by
  obtain ⟨ζ, hζpow, ζInt, hζInt_coe, hζInt_quot⟩ := W.exists_root_unity_D
  let ζK : K3 := (ζ : K3)
  have hζK_pow : ζK ^ 26 = 1 := by
    dsimp [ζK]
    have h := congrArg (fun x : W.D => (x : K3)) hζpow
    simpa [map_pow, map_one] using h
  have hζQur : ζK ∈ Qur :=
    IntermediateField.subset_adjoin ℚ_[3]
      {z : K3 | ∃ n : ℕ, 0 < n ∧ ¬ 3 ∣ n ∧ z ^ n = 1}
      ⟨26, by norm_num, by norm_num, hζK_pow⟩
  let E : IntermediateField ℚ_[3] K3 := (ℚ_[3])⟮ζK⟯
  have hE_le_D : E ≤ W.D := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ζ.2
  have hζ_not_Q3 : ζK ∉ Set.range (algebraMap ℚ_[3] K3) := by
    rintro ⟨q, hq⟩
    have hqpow : q ^ 26 = 1 := by
      apply (algebraMap ℚ_[3] K3).injective
      rw [map_pow, map_one, hq, hζK_pow]
    let fZ : (ℤ_[3])[X] := Polynomial.X ^ 26 - Polynomial.C 1
    have hfmonic : fZ.Monic := by
      dsimp [fZ]
      exact Polynomial.monic_X_pow_sub_C (1 : ℤ_[3]) (by norm_num)
    have hq_int : IsIntegral ℤ_[3] q := by
      refine ⟨fZ, hfmonic, ?_⟩
      change Polynomial.eval₂ (algebraMap ℤ_[3] ℚ_[3]) q fZ = 0
      dsimp [fZ]
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, hqpow]
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have hζInt_eq_z3 : ζInt = W.z3DInt a := by
      apply Subtype.ext
      apply Subtype.ext
      change (((ζInt : W.DInt) : W.D) : K3) =
        (((W.z3DInt a : W.DInt) : W.D) : K3)
      rw [hζInt_coe]
      change ζK = ((W.z3DInt a : W.DInt) : K3)
      rw [Wit.z3DInt_coe_K3]
      have hha : algebraMap ℚ_[3] K3 (a : ℚ_[3]) = ζK := by
        have h1 : (a : ℚ_[3]) = algebraMap ℤ_[3] ℚ_[3] a := rfl
        rw [h1, ha, hq]
      exact hha.symm
    have hquot_a : Ideal.Quotient.mk W.DMax (W.z3DInt a) = W.thetaRes := by
      rw [← hζInt_eq_z3]
      exact hζInt_quot
    rw [W.mk_z3DInt_eq a] at hquot_a
    exact W.thetaRes_not_algebraMap (PadicInt.toZMod a) hquot_a.symm
  have hζ_int_K : IsIntegral ℚ_[3] ζK :=
    isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic ζK)
  have hdeg_ge2_K : 2 ≤ (minpoly ℚ_[3] ζK).natDegree :=
    (minpoly.two_le_natDegree_iff hζ_int_K).mpr hζ_not_Q3
  have hfin_eq : Module.finrank ℚ_[3] E = (minpoly ℚ_[3] ζK).natDegree := by
    have h := IntermediateField.adjoin.finrank hζ_int_K
    calc
      Module.finrank ℚ_[3] E = Module.finrank ℚ_[3] (ℚ_[3])⟮ζK⟯ := rfl
      _ = (minpoly ℚ_[3] ζK).natDegree := h
  have hdvd : (minpoly ℚ_[3] ζK).natDegree ∣ 3 := by
    have h := IntermediateField.finrank_dvd_of_le_right (K := ℚ_[3]) hE_le_D
    rw [W.finrank_D] at h
    rwa [hfin_eq] at h
  have hdeg_K : (minpoly ℚ_[3] ζK).natDegree = 3 :=
    (Nat.dvd_prime_two_le (by norm_num : Nat.Prime 3) hdeg_ge2_K).mp hdvd
  have hfin_E : Module.finrank ℚ_[3] E = 3 := by
    rw [hfin_eq, hdeg_K]
  have hE_eq_D : E = W.D := by
    apply IntermediateField.eq_of_le_of_finrank_eq (K := ℚ_[3]) hE_le_D
    rw [hfin_E, W.finrank_D]
  have hE_le_Qur : E ≤ Qur := by
    rw [show E = (ℚ_[3])⟮ζK⟯ from rfl, IntermediateField.adjoin_simple_le_iff]
    exact hζQur
  rw [← hE_eq_D]
  exact hE_le_Qur

/-- PKG-12 (§8, combination of PKG-9/10/11).  If `R` fixes a cube root `c` of `a ∈ D^×`
then `F a / a` is a cube in `D`. -/
theorem frob_ratio_cube (W : Wit) {F : Gal3} (hF : IsFrobLift F) {a c : K3}
    (ha : a ∈ W.D) (ha0 : a ≠ 0) (hc : c ^ 3 = a) (hR : ∀ σ ∈ Rsub, σ c = c) :
    ∃ d ∈ W.D, d ^ 3 = F a / a := by
  let b : K3 := F a / a
  have hFaD : F a ∈ W.D := W.F_maps_D F ha
  have hbD : b ∈ W.D := W.D.div_mem hFaD ha
  have hFa0 : F a ≠ 0 := by
    intro h0
    exact ha0 (F.injective (by simpa using h0))
  have hb0 : b ≠ 0 := div_ne_zero hFa0 ha0
  by_contra hnot
  have hnc : ∀ d ∈ W.D, d ^ 3 ≠ b := by
    intro d hd h3
    exact hnot ⟨d, hd, h3⟩
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at hc
    exact ha0 hc.symm
  let c' : K3 := F c / c
  have hc'3 : c' ^ 3 = b := by
    dsimp [c', b]
    rw [div_pow, ← map_pow, hc]
  obtain ⟨σ, hσV, hσmove⟩ := V_moves_noncube_radical (D := W.D)
    (Wit.D_le_Qur W) hbD hb0 hnc hc'3
  have hfixc' : ∀ τ : Gal3, τ ∈ Vsub → τ c' = c' := by
    intro τ hτ
    have hτa : τ a = a := fixes_Qur_of_Vsub hτ (Wit.D_le_Qur W ha)
    let ζ : K3 := τ c / c
    have hζ3 : ζ ^ 3 = 1 := by
      dsimp [ζ]
      rw [div_pow, ← map_pow, hc, hτa, div_self ha0]
    have hζ0 : ζ ≠ 0 := by
      intro h0
      rw [h0] at hζ3
      norm_num at hζ3
    have hτc : τ c = ζ * c := by
      dsimp [ζ]
      field_simp [hc0]
    have hτfixζ : τ ζ = ζ := (mem_Vsub.mp hτ).2 ζ 3 (by norm_num) hζ3
    let σ0 : Gal3 := F⁻¹ * τ * F
    have hσ0V : σ0 ∈ Vsub := by
      have h := conj_mem_Vsub (g := F⁻¹) hτ
      simpa [σ0] using h
    have hσ0a : σ0 a = a := fixes_Qur_of_Vsub hσ0V (Wit.D_le_Qur W ha)
    let u : K3 := σ0 c / c
    have hu3 : u ^ 3 = 1 := by
      dsimp [u]
      rw [div_pow, ← map_pow, hc, hσ0a, div_self ha0]
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0] at hu3
      norm_num at hu3
    have hτfixu : τ u = u := (mem_Vsub.mp hτ).2 u 3 (by norm_num) hu3
    have hσ0c : σ0 c = u * c := by
      dsimp [u]
      field_simp [hc0]
    have hFu : F u = u := hF.2 u 1 (by simpa using hu3)
    have hτFc : τ (F c) = u * F c := by
      have h1 : F (σ0 c) = τ (F c) := by
        change F ((F⁻¹ * τ * F) c) = τ (F c)
        simp
      have h2 : F (σ0 c) = F (u * c) := by rw [hσ0c]
      calc
        τ (F c) = F (σ0 c) := h1.symm
        _ = F (u * c) := h2
        _ = F u * F c := by rw [map_mul]
        _ = u * F c := by rw [hFu]
    have hσ0inv_c : σ0⁻¹ c = u⁻¹ * c := by
      have hσ0inv_u : σ0⁻¹ u = u :=
        (mem_Vsub.mp (Vsub.inv_mem hσ0V)).2 u 3 (by norm_num) hu3
      have h2 : c = u * σ0⁻¹ c := by
        calc
          c = σ0⁻¹ (σ0 c) := by simp
          _ = σ0⁻¹ (u * c) := by rw [hσ0c]
          _ = σ0⁻¹ u * σ0⁻¹ c := by rw [map_mul]
          _ = u * σ0⁻¹ c := by rw [hσ0inv_u]
      calc
        σ0⁻¹ c = u⁻¹ * (u * σ0⁻¹ c) := by field_simp [hu0]
        _ = u⁻¹ * c := by rw [← h2]
    let r : Gal3 := F * σ0 * F⁻¹ * σ0⁻¹
    have hrR : r ∈ Rsub := comm_mem_R hF hσ0V
    have hrc : r c = c := hR r hrR
    have hr_eq : r = τ * σ0⁻¹ := by
      dsimp [r, σ0]
      group
    have hrc_expand : r c = u⁻¹ * ζ * c := by
      rw [hr_eq]
      change τ (σ0⁻¹ c) = u⁻¹ * ζ * c
      rw [hσ0inv_c, map_mul, map_inv₀, hτfixu, hτc]
      ring
    have hratio : u⁻¹ * ζ = 1 := by
      apply mul_right_cancel₀ hc0
      calc
        (u⁻¹ * ζ) * c = r c := by rw [hrc_expand]
        _ = c := hrc
        _ = 1 * c := by rw [one_mul]
    have hζeq : ζ = u := by
      have h := congrArg (fun x => u * x) hratio
      simpa [hu0, mul_assoc] using h
    have hτc' : τ c' = c' := by
      dsimp [c']
      rw [map_div₀, hτFc, hτc, hζeq]
      rw [mul_div_mul_left _ _ hu0]
    exact hτc'
  exact hσmove (hfixc' σ hσV)

/-- PKG-7 (moderate, bookkeeping).  `R` acts on the 27 roots through a homomorphism
`ρ : R → Perm (labels)` landing in `W` (`R` fixes `θ ∈ Q_3^{ur}` and all roots of unity,
so `σ α = ζ^s α`, `σ β_i = ω^{e_i} β_{i+s}`). -/
theorem R_acts_in_Wset (W : Wit) : ∃ ρ : Rsub →* Equiv.Perm (ZMod 9 × ZMod 3),
    (∀ (σ : Rsub) p, (σ : Gal3) (W.root p) = W.root (ρ σ p)) ∧ ∀ σ, ρ σ ∈ Wset := by
  classical
  have hθD : W.θ ∈ W.D := IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)
  have hθQur : W.θ ∈ Qur := Wit.D_le_Qur W hθD
  have hs_ex : ∀ σ : Rsub, ∃ s : ZMod 9,
      W.ζ ^ s.val = (σ : Gal3) W.α / W.α := by
    intro σ
    have hθfix : (σ : Gal3) W.θ = W.θ := fixes_Qur σ.2 hθQur
    have h9 : ((σ : Gal3) W.α / W.α) ^ 9 = 1 := by
      rw [div_pow, ← map_pow, W.hα, hθfix]
      exact div_self W.theta_ne_zero
    obtain ⟨i, hi, hieq⟩ := W.hζ.eq_pow_of_pow_eq_one h9
    refine ⟨(i : ZMod 9), ?_⟩
    rw [ZMod.val_cast_of_lt hi, hieq]
  let sOf : Rsub → ZMod 9 := fun σ => Classical.choose (hs_ex σ)
  have hsOf : ∀ σ : Rsub, W.ζ ^ (sOf σ).val = (σ : Gal3) W.α / W.α :=
    fun σ => Classical.choose_spec (hs_ex σ)
  have hαact : ∀ σ : Rsub, (σ : Gal3) W.α = W.ζ ^ (sOf σ).val * W.α := by
    intro σ
    have h := hsOf σ
    rw [h]
    field_simp [W.alpha_ne_zero]
  have hσζ : ∀ σ : Rsub, (σ : Gal3) W.ζ = W.ζ := fun σ =>
    σ.2.1.2 W.ζ 9 (by norm_num) W.hζ.pow_eq_one
  have he_ex : ∀ (σ : Rsub) (i : ZMod 9), ∃ e : ZMod 3,
      W.ω ^ e.val = (σ : Gal3) (W.β i) / W.β (i + sOf σ) := by
    intro σ i
    have hβ3 : ((σ : Gal3) (W.β i)) ^ 3 =
        1 + W.ζ ^ (i + sOf σ).val * W.α := by
      rw [← map_pow, W.hβ i, map_add, map_one, map_mul, map_pow, hσζ σ, hαact σ]
      congr 1
      rw [W.zeta_pow_add i (sOf σ)]
      ring
    have hratio3 : ((σ : Gal3) (W.β i) / W.β (i + sOf σ)) ^ 3 = 1 := by
      rw [div_pow, hβ3, ← W.hβ (i + sOf σ),
        div_self (pow_ne_zero 3 (W.beta_ne_zero _))]
    obtain ⟨e, he, heeq⟩ := W.hω.eq_pow_of_pow_eq_one hratio3
    refine ⟨(e : ZMod 3), ?_⟩
    rw [ZMod.val_cast_of_lt he, heeq]
  let eOf : Rsub → ZMod 9 → ZMod 3 := fun σ i => Classical.choose (he_ex σ i)
  have heOf : ∀ (σ : Rsub) (i : ZMod 9),
      W.ω ^ (eOf σ i).val = (σ : Gal3) (W.β i) / W.β (i + sOf σ) :=
    fun σ i => Classical.choose_spec (he_ex σ i)
  have hβact : ∀ (σ : Rsub) (i : ZMod 9),
      (σ : Gal3) (W.β i) = W.ω ^ (eOf σ i).val * W.β (i + sOf σ) := by
    intro σ i
    have h := heOf σ i
    rw [h]
    field_simp [W.beta_ne_zero (i + sOf σ)]
  let pOf : Rsub → Equiv.Perm (ZMod 9 × ZMod 3) := fun σ => Wact (sOf σ) (eOf σ)
  have hρ : ∀ (σ : Rsub) (q : ZMod 9 × ZMod 3),
      (σ : Gal3) (W.root q) = W.root (pOf σ q) := by
    intro σ q
    rcases q with ⟨i, k⟩
    have hfixω : (σ : Gal3) (W.ω ^ k.val) = W.ω ^ k.val := by
      apply σ.2.1.2 (W.ω ^ k.val) 3 (by norm_num)
      rw [← pow_mul, mul_comm, pow_mul, W.hω.pow_eq_one, one_pow]
    have hωeq : W.ω ^ (k.val + (eOf σ i).val) =
        W.ω ^ (k + eOf σ i).val := by
      rw [pow_add, ← W.omega_pow_add k (eOf σ i)]
    change (σ : Gal3) (W.ω ^ k.val * W.β i) =
      W.ω ^ (k + eOf σ i).val * W.β (i + sOf σ)
    rw [map_mul, hfixω, hβact σ i, ← mul_assoc, ← pow_add, hωeq]
  have perm_ext_root : ∀ p q : Equiv.Perm (ZMod 9 × ZMod 3),
      (∀ x, W.root (p x) = W.root (q x)) → p = q := by
    intro p q h
    apply Equiv.ext
    intro x
    exact W.root_injective (h x)
  let ρ : Rsub →* Equiv.Perm (ZMod 9 × ZMod 3) := {
    toFun := pOf
    map_one' := by
      apply perm_ext_root
      intro x
      have h := hρ 1 x
      simpa using h.symm
    map_mul' := by
      intro σ τ
      apply perm_ext_root
      intro x
      have hσ := hρ σ (pOf τ x)
      have hτ := hρ τ x
      have hστ := hρ (σ * τ) x
      calc
        W.root (pOf (σ * τ) x) = ((σ * τ : Rsub) : Gal3) (W.root x) := hστ.symm
        _ = (σ : Gal3) ((τ : Gal3) (W.root x)) := rfl
        _ = (σ : Gal3) (W.root (pOf τ x)) := by rw [hτ]
        _ = W.root (pOf σ (pOf τ x)) := hσ
        _ = W.root ((pOf σ * pOf τ) x) := rfl
  }
  refine ⟨ρ, ?_, ?_⟩
  · intro σ q
    exact hρ σ q
  · intro σ
    exact ⟨sOf σ, eOf σ, rfl⟩
lemma Wit.oneAddThetaRes_pow_26 (W : Wit) : (1 + W.thetaRes) ^ 26 = 1 := by
  have h3 : (3 : Wit.resField W) = 0 := W.three_eq_zero_res
  have h6 : (6 : Wit.resField W) = 0 := by
    calc
      (6 : Wit.resField W) = 2 * 3 := by norm_num
      _ = 0 := by rw [h3, mul_zero]
  have h9 : (9 : Wit.resField W) = 0 := by
    calc
      (9 : Wit.resField W) = 3 * 3 := by norm_num
      _ = 0 := by rw [h3, mul_zero]
  have h7 : (7 : Wit.resField W) = 1 := by
    calc
      (7 : Wit.resField W) = 1 + 6 := by norm_num
      _ = 1 := by rw [h6, add_zero]
  have h := one_add_theta_pow_26_eq (R := Wit.resField W) W.thetaRes_cubic
  rw [h]
  simp [h3, h6, h7, h9]

lemma Wit.thetaRes_pow_mul_26 (W : Wit) (i j : ℕ) :
    (W.thetaRes ^ i * (1 + W.thetaRes) ^ j) ^ 26 = 1 := by
  rw [mul_pow]
  have hi : (W.thetaRes ^ i) ^ 26 = 1 := by
    rw [← pow_mul, mul_comm i 26, pow_mul, W.thetaRes_pow_26, one_pow]
  have hj : ((1 + W.thetaRes) ^ j) ^ 26 = 1 := by
    rw [← pow_mul, mul_comm j 26, pow_mul, W.oneAddThetaRes_pow_26, one_pow]
  rw [hi, hj, mul_one]

/-- Cocycle rule for representatives of `l(u) = (u^26 - 1)/3`. -/
lemma l_mul_cocycle {R : Type*} [CommRing R] {u v lu lv : R}
    (hu : 3 * lu = u ^ 26 - 1) (hv : 3 * lv = v ^ 26 - 1) :
    3 * (u ^ 26 * lv + lu) = (u * v) ^ 26 - 1 := by
  rw [mul_pow]
  calc
    3 * (u ^ 26 * lv + lu) = u ^ 26 * (3 * lv) + 3 * lu := by ring
    _ = u ^ 26 * (v ^ 26 - 1) + (u ^ 26 - 1) := by rw [hv, hu]
    _ = u ^ 26 * v ^ 26 - 1 := by ring

/-- Cube-killing: if `3 * lu = u^26 - 1`, then
`lu * (u^52 + u^26 + 1)` represents `l(u^3)`. -/
lemma l_cube_mul {R : Type*} [CommRing R] {u lu : R}
    (hu : 3 * lu = u ^ 26 - 1) :
    3 * (lu * (u ^ 52 + u ^ 26 + 1)) = (u ^ 3) ^ 26 - 1 := by
  have h52 : u ^ 52 = (u ^ 26) ^ 2 := by
    rw [show 52 = 26 * 2 by norm_num, pow_mul]
  have hpow : (u ^ 3) ^ 26 = (u ^ 26) ^ 3 := by
    rw [← pow_mul, ← pow_mul, show 3 * 26 = 26 * 3 by norm_num]
  rw [hpow]
  calc
    3 * (lu * (u ^ 52 + u ^ 26 + 1)) =
        (3 * lu) * (u ^ 52 + u ^ 26 + 1) := by ring
    _ = (u ^ 26 - 1) * (u ^ 52 + u ^ 26 + 1) := by rw [hu]
    _ = (u ^ 26) ^ 3 - 1 := by rw [h52]; ring

/-- Modulo `3`, the `l`-value of a cube vanishes. -/
lemma l_cube_res_zero {R : Type*} [CommRing R] {u lu : R}
    (h3 : (3 : R) = 0) (hu : 3 * lu = u ^ 26 - 1) (hu26 : u ^ 26 = 1) :
    lu * (u ^ 52 + u ^ 26 + 1) = 0 := by
  have h52 : u ^ 52 = (u ^ 26) ^ 2 := by
    rw [show 52 = 26 * 2 by norm_num, pow_mul]
  rw [h52, hu26]
  have hones : (1 : R) + 1 + 1 = 0 := by
    rw [show (1 : R) + 1 + 1 = 3 by norm_num, h3]
  rw [one_pow, hones, mul_zero]

noncomputable def Wit.lThetaPowInt (W : Wit) : ℕ → W.DInt
  | 0 => 0
  | n + 1 => W.thetaInt ^ 26 * W.lThetaPowInt n + W.lThetaInt

lemma Wit.three_mul_lThetaPowInt (W : Wit) (n : ℕ) :
    3 * W.lThetaPowInt n = (W.thetaInt ^ n) ^ 26 - 1 := by
  induction n with
  | zero =>
      simp [Wit.lThetaPowInt]
  | succ n ih =>
      change 3 * (W.thetaInt ^ 26 * W.lThetaPowInt n + W.lThetaInt) =
        (W.thetaInt ^ (n + 1)) ^ 26 - 1
      have hc := l_mul_cocycle (u := W.thetaInt) (v := W.thetaInt ^ n)
        (lu := W.lThetaInt) (lv := W.lThetaPowInt n) W.three_mul_lThetaInt ih
      simpa [pow_succ'] using hc

noncomputable def Wit.lOnePlusPowInt (W : Wit) : ℕ → W.DInt
  | 0 => 0
  | n + 1 => (1 + W.thetaInt) ^ 26 * W.lOnePlusPowInt n + W.lOnePlusThetaInt

lemma Wit.three_mul_lOnePlusPowInt (W : Wit) (n : ℕ) :
    3 * W.lOnePlusPowInt n = ((1 + W.thetaInt) ^ n) ^ 26 - 1 := by
  induction n with
  | zero =>
      simp [Wit.lOnePlusPowInt]
  | succ n ih =>
      change 3 * ((1 + W.thetaInt) ^ 26 * W.lOnePlusPowInt n +
          W.lOnePlusThetaInt) = ((1 + W.thetaInt) ^ (n + 1)) ^ 26 - 1
      have hc := l_mul_cocycle (u := 1 + W.thetaInt) (v := (1 + W.thetaInt) ^ n)
        (lu := W.lOnePlusThetaInt) (lv := W.lOnePlusPowInt n)
        W.three_mul_lOnePlusThetaInt ih
      simpa [pow_succ'] using hc

noncomputable def Wit.lAInt (W : Wit) (i j : ℕ) : W.DInt :=
  (W.thetaInt ^ i) ^ 26 * W.lOnePlusPowInt j + W.lThetaPowInt i

lemma Wit.three_mul_lAInt (W : Wit) (i j : ℕ) :
    3 * W.lAInt i j =
      (W.thetaInt ^ i * (1 + W.thetaInt) ^ j) ^ 26 - 1 := by
  dsimp [Wit.lAInt]
  exact l_mul_cocycle (u := W.thetaInt ^ i) (v := (1 + W.thetaInt) ^ j)
    (lu := W.lThetaPowInt i) (lv := W.lOnePlusPowInt j)
    (W.three_mul_lThetaPowInt i) (W.three_mul_lOnePlusPowInt j)

lemma Wit.thetaRes_pow_pow_26 (W : Wit) (n : ℕ) :
    (W.thetaRes ^ n) ^ 26 = 1 := by
  rw [← pow_mul, mul_comm n 26, pow_mul, W.thetaRes_pow_26, one_pow]

lemma Wit.lThetaPowInt_res (W : Wit) (n : ℕ) :
    Ideal.Quotient.mk W.DMax (W.lThetaPowInt n) =
      algebraMap (ZMod 3) (Wit.resField W) (n : ZMod 3) *
        Ideal.Quotient.mk W.DMax W.lThetaInt := by
  induction n with
  | zero =>
      simp [Wit.lThetaPowInt]
  | succ n ih =>
      change Ideal.Quotient.mk W.DMax
        (W.thetaInt ^ 26 * W.lThetaPowInt n + W.lThetaInt) = _
      rw [map_add, map_mul, map_pow]
      have hθres : Ideal.Quotient.mk W.DMax W.thetaInt = W.thetaRes := rfl
      rw [hθres, W.thetaRes_pow_26, one_mul, ih]
      have hcast : ((n + 1 : ℕ) : ZMod 3) = (n : ZMod 3) + 1 := by
        push_cast
        ring
      rw [hcast, map_add, add_mul, map_one, one_mul]

lemma Wit.lOnePlusPowInt_res (W : Wit) (n : ℕ) :
    Ideal.Quotient.mk W.DMax (W.lOnePlusPowInt n) =
      algebraMap (ZMod 3) (Wit.resField W) (n : ZMod 3) *
        Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt := by
  induction n with
  | zero =>
      simp [Wit.lOnePlusPowInt]
  | succ n ih =>
      change Ideal.Quotient.mk W.DMax
        ((1 + W.thetaInt) ^ 26 * W.lOnePlusPowInt n + W.lOnePlusThetaInt) = _
      rw [map_add, map_mul, map_pow]
      have hbase : Ideal.Quotient.mk W.DMax (1 + W.thetaInt) =
          1 + W.thetaRes := by
        simp [Wit.thetaRes, map_add, map_one]
      rw [hbase, W.oneAddThetaRes_pow_26, one_mul, ih]
      have hcast : ((n + 1 : ℕ) : ZMod 3) = (n : ZMod 3) + 1 := by
        push_cast
        ring
      rw [hcast, map_add, add_mul, map_one, one_mul]

lemma Wit.lAInt_res (W : Wit) (i j : ℕ) :
    Ideal.Quotient.mk W.DMax (W.lAInt i j) =
      algebraMap (ZMod 3) (Wit.resField W) (i : ZMod 3) *
          Ideal.Quotient.mk W.DMax W.lThetaInt +
        algebraMap (ZMod 3) (Wit.resField W) (j : ZMod 3) *
          Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt := by
  change Ideal.Quotient.mk W.DMax
    ((W.thetaInt ^ i) ^ 26 * W.lOnePlusPowInt j + W.lThetaPowInt i) = _
  rw [map_add, map_mul, map_pow]
  have hθi : Ideal.Quotient.mk W.DMax (W.thetaInt ^ i) = W.thetaRes ^ i := by
    simp [Wit.thetaRes, map_pow]
  rw [hθi, W.thetaRes_pow_pow_26, one_mul, W.lOnePlusPowInt_res, W.lThetaPowInt_res]
  ring

lemma Wit.res_of_F_lAInt (W : Wit) {F : Gal3} (hF : IsFrobLift F) (i j : ℕ)
    {zTheta lTheta lOne lAEle : W.DInt}
    (hzTheta : ((zTheta : W.DInt) : K3) = F ((W.thetaInt : W.DInt) : K3))
    (hlTheta : ((lTheta : W.DInt) : K3) = F ((W.lThetaInt : W.DInt) : K3))
    (hlOne : ((lOne : W.DInt) : K3) = F ((W.lOnePlusThetaInt : W.DInt) : K3))
    (hlA : ((lAEle : W.DInt) : K3) = F ((W.lAInt i j : W.DInt) : K3)) :
    Ideal.Quotient.mk W.DMax lAEle =
      (Ideal.Quotient.mk W.DMax (W.lAInt i j)) ^ 3 := by
  let R : W.DInt := (i : W.DInt) * W.lThetaInt + (j : W.DInt) * W.lOnePlusThetaInt
  have hquot : Ideal.Quotient.mk W.DMax (W.lAInt i j) =
      Ideal.Quotient.mk W.DMax R := by
    rw [W.lAInt_res]
    dsimp [R]
    rw [map_add, map_mul, map_mul, W.natCast_mk_eq_algebraMap i,
      W.natCast_mk_eq_algebraMap j]
  obtain ⟨yR, hyR⟩ := W.F_maps_DInt F R
  have hlA_yR : Ideal.Quotient.mk W.DMax lAEle =
      Ideal.Quotient.mk W.DMax yR :=
    W.F_preserves_quotient_eq F hquot hlA hyR
  let R' : W.DInt := (i : W.DInt) * lTheta + (j : W.DInt) * lOne
  have hyR_eq : yR = R' := by
    apply Subtype.ext
    apply Subtype.ext
    have hR_val : Wit.DIntToK3 W R =
        (i : K3) * Wit.DIntToK3 W W.lThetaInt +
          (j : K3) * Wit.DIntToK3 W W.lOnePlusThetaInt := by
      dsimp [R]
      rw [map_add, map_mul, map_mul, map_natCast, map_natCast]
    have hR'_val : Wit.DIntToK3 W R' =
        (i : K3) * Wit.DIntToK3 W lTheta +
          (j : K3) * Wit.DIntToK3 W lOne := by
      dsimp [R']
      rw [map_add, map_mul, map_mul, map_natCast, map_natCast]
    change Wit.DIntToK3 W yR = Wit.DIntToK3 W R'
    calc
      Wit.DIntToK3 W yR = F (Wit.DIntToK3 W R) := hyR
      _ = F ((i : K3) * Wit.DIntToK3 W W.lThetaInt +
            (j : K3) * Wit.DIntToK3 W W.lOnePlusThetaInt) := by rw [hR_val]
      _ = (i : K3) * F (Wit.DIntToK3 W W.lThetaInt) +
            (j : K3) * F (Wit.DIntToK3 W W.lOnePlusThetaInt) := by
              simp [map_add, map_mul, map_natCast]
      _ = (i : K3) * Wit.DIntToK3 W lTheta +
            (j : K3) * Wit.DIntToK3 W lOne := by
              change (i : K3) * F ((W.lThetaInt : W.DInt) : K3) +
                  (j : K3) * F ((W.lOnePlusThetaInt : W.DInt) : K3) =
                (i : K3) * ((lTheta : W.DInt) : K3) +
                  (j : K3) * ((lOne : W.DInt) : K3)
              rw [hlTheta, hlOne]
      _ = Wit.DIntToK3 W R' := hR'_val.symm
  have hres_yR : Ideal.Quotient.mk W.DMax yR =
      algebraMap (ZMod 3) (Wit.resField W) (i : ZMod 3) *
          (Ideal.Quotient.mk W.DMax W.lThetaInt) ^ 3 +
        algebraMap (ZMod 3) (Wit.resField W) (j : ZMod 3) *
          (Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt) ^ 3 := by
    rw [hyR_eq]
    dsimp [R']
    rw [map_add, map_mul, map_mul, W.natCast_mk_eq_algebraMap i,
      W.natCast_mk_eq_algebraMap j]
    have hlt := W.res_of_F_lThetaInt hF (W.F_maps_DInt F) hzTheta hlTheta
    have hlo := W.res_of_F_lOnePlusThetaInt hF (W.F_maps_DInt F) hzTheta hlOne
    rw [hlt, hlo]
  have hcube_alg : ∀ a : ZMod 3,
      (algebraMap (ZMod 3) (Wit.resField W) a) ^ 3 =
        algebraMap (ZMod 3) (Wit.resField W) a := by
    intro a
    rw [← map_pow, ZMod3_cube a]
  rw [hlA_yR, hres_yR, W.lAInt_res]
  let A : Wit.resField W := Ideal.Quotient.mk W.DMax W.lThetaInt
  let B : Wit.resField W := Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt
  let a : Wit.resField W := algebraMap (ZMod 3) (Wit.resField W) (i : ZMod 3)
  let b : Wit.resField W := algebraMap (ZMod 3) (Wit.resField W) (j : ZMod 3)
  have hA : (a * A) ^ 3 = a * A ^ 3 := by
    rw [mul_pow, hcube_alg i]
  have hB : (b * B) ^ 3 = b * B ^ 3 := by
    rw [mul_pow, hcube_alg j]
  calc
    a * A ^ 3 + b * B ^ 3 = (a * A) ^ 3 + (b * B) ^ 3 := by
      rw [hA, hB]
    _ = (a * A + b * B) ^ 3 := (char3_add_cube (a * A) (b * B)).symm

lemma Wit.lCubeAPow_res_zero (W : Wit) (i j : ℕ) :
    Ideal.Quotient.mk W.DMax
      (W.lAInt i j * (((W.thetaInt ^ i * (1 + W.thetaInt) ^ j) ^ 52) +
        ((W.thetaInt ^ i * (1 + W.thetaInt) ^ j) ^ 26) + 1)) = 0 := by
  let uR : Wit.resField W :=
    W.thetaRes ^ i * (1 + W.thetaRes) ^ j
  have huR26 : uR ^ 26 = 1 := W.thetaRes_pow_mul_26 i j
  have h3 : (3 : Wit.resField W) = 0 := W.three_eq_zero_res
  have hu : (3 : Wit.resField W) * Ideal.Quotient.mk W.DMax (W.lAInt i j) =
      uR ^ 26 - 1 := by
    have hm := congrArg (Ideal.Quotient.mk W.DMax) (W.three_mul_lAInt i j)
    simpa [uR, Wit.thetaRes, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat] using hm
  have hkill := l_cube_res_zero (u := uR)
    (lu := Ideal.Quotient.mk W.DMax (W.lAInt i j)) h3 hu huR26
  have hmap : Ideal.Quotient.mk W.DMax
      (W.lAInt i j * (((W.thetaInt ^ i * (1 + W.thetaInt) ^ j) ^ 52) +
        ((W.thetaInt ^ i * (1 + W.thetaInt) ^ j) ^ 26) + 1)) =
      Ideal.Quotient.mk W.DMax (W.lAInt i j) *
        (uR ^ 52 + uR ^ 26 + 1) := by
    simp only [uR, Wit.thetaRes, map_mul, map_add, map_pow, map_one]
  rw [hmap, hkill]

lemma eq_algebraMap_of_pow_three_eq_self {F : Type*} [Field F] [Algebra (ZMod 3) F]
    {x : F} (hx : x ^ 3 = x) : ∃ c : ZMod 3, x = algebraMap (ZMod 3) F c := by
  have hfac : x * (x - 1) * (x + 1) = 0 := by
    calc
      x * (x - 1) * (x + 1) = x ^ 3 - x := by ring
      _ = 0 := by rw [hx]; ring
  rcases mul_eq_zero.mp hfac with h12 | hplus
  · rcases mul_eq_zero.mp h12 with hx0 | hxm1
    · refine ⟨0, ?_⟩
      simpa [hx0]
    · have hx1 : x = 1 := sub_eq_zero.mp hxm1
      refine ⟨1, ?_⟩
      simpa [hx1]
  · have hxm : x = -1 := by linear_combination hplus
    refine ⟨-1, ?_⟩
    simpa [hxm]

lemma Wit.lA_res_constant_iff (W : Wit) (i j : ℕ) :
    (∃ c : ZMod 3, Ideal.Quotient.mk W.DMax (W.lAInt i j) =
        algebraMap (ZMod 3) (Wit.resField W) c) ↔
      (3 ∣ i ∧ 3 ∣ j) := by
  constructor
  · rintro ⟨c, hc⟩
    have hres := W.lAInt_res i j
    have heq : algebraMap (ZMod 3) (Wit.resField W) c =
        algebraMap (ZMod 3) (Wit.resField W) (i : ZMod 3) *
            Ideal.Quotient.mk W.DMax W.lThetaInt +
          algebraMap (ZMod 3) (Wit.resField W) (j : ZMod 3) *
            Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt := by
      rw [← hc, hres]
    have hz := W.lTheta_lOneRes_independent (i : ZMod 3) (j : ZMod 3) ⟨c, heq⟩
    constructor
    · exact (ZMod.natCast_eq_zero_iff i 3).mp hz.1
    · exact (ZMod.natCast_eq_zero_iff j 3).mp hz.2
  · rintro ⟨hi, hj⟩
    refine ⟨0, ?_⟩
    rw [W.lAInt_res]
    have hi0 : (i : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff i 3).mpr hi
    have hj0 : (j : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff j 3).mpr hj
    simp [hi0, hj0]

lemma Wit.lA_res_not_fixed_by_cube (W : Wit) (i j : ℕ)
    (hij : ¬ (3 ∣ i ∧ 3 ∣ j)) :
    (Ideal.Quotient.mk W.DMax (W.lAInt i j)) ^ 3 ≠
      Ideal.Quotient.mk W.DMax (W.lAInt i j) := by
  intro hx
  obtain ⟨c, hc⟩ := eq_algebraMap_of_pow_three_eq_self hx
  exact hij ((W.lA_res_constant_iff i j).mp ⟨c, hc⟩)

/-- PKG-13 (§9, explicit computation; mod 9 in `Z[θ]`).  With `a = θ^i (1+θ)^j`,
`(i, j) ≢ (0, 0) mod 3`, and `F` any Frobenius lift: `F a / a` is not a cube in `D`.
Uses `l(a) = (a^26 - 1)/3 mod 3`, `θ^26 ≡ 1 + 6θ`, `(1+θ)^26 ≡ 7 + 6θ + 3θ^2 (mod 9)`:
`l(θ), l(1+θ)` are independent modulo `F_3`. -/
theorem mod9_not_cube (W : Wit) {F : Gal3} (hF : IsFrobLift F) (i j : ℕ)
    (hij : ¬ (3 ∣ i ∧ 3 ∣ j)) :
    ¬ ∃ d ∈ W.D, d ^ 3 = F (W.θ ^ i * (1 + W.θ) ^ j) / (W.θ ^ i * (1 + W.θ) ^ j) := by
  rintro ⟨d, hdD, hd3⟩
  let aK : K3 := W.θ ^ i * (1 + W.θ) ^ j
  have hd3' : d ^ 3 = F aK / aK := hd3
  have ha_norm : ‖aK‖ = 1 := by
    rw [← nrm_eq_norm]
    exact W.nrm_a_eq_one i j
  have hFa_norm : ‖F aK‖ = 1 := by
    rw [← nrm_eq_norm, nrm_sigma]
    exact W.nrm_a_eq_one i j
  have hdnorm_pow : ‖d‖ ^ 3 = 1 := by
    rw [← norm_pow, hd3', norm_div, hFa_norm, ha_norm]
    norm_num
  have hdnorm : ‖d‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg d) (by norm_num : (3 : ℕ) ≠ 0)).mp hdnorm_pow
  have ha_ne : aK ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha_norm
    norm_num at ha_norm
  let dD : W.D := ⟨d, hdD⟩
  have hdnorm_le : nrm (dD : K3) ≤ 1 := by
    change nrm d ≤ 1
    rw [nrm_eq_norm, hdnorm]
  let dInt : W.DInt := ⟨dD, hdnorm_le⟩
  have hdInt_notMax : dInt ∉ W.DMax := by
    intro hmem
    change nrm d < 1 at hmem
    rw [nrm_eq_norm, hdnorm] at hmem
    norm_num at hmem
  let uInt : W.DInt := dInt ^ 26
  have hres_d : (Ideal.Quotient.mk W.DMax dInt) ^ 26 = 1 :=
    W.residue_pow_26_of_not_mem_DMax hdInt_notMax
  have hzero_u : Ideal.Quotient.mk W.DMax (uInt - 1) = 0 := by
    dsimp [uInt]
    rw [map_sub, map_pow, map_one, hres_d, sub_self]
  have hmax_u : uInt - 1 ∈ W.DMax :=
    Ideal.Quotient.eq_zero_iff_mem.mp hzero_u
  obtain ⟨vD, hvD⟩ := W.exists_three_mul_of_adjoin_DMax
    (W.DInt_mem_adjoin_thetaD (uInt - 1)) hmax_u
  have hu_eq : uInt = 1 + (3 : W.DInt) * vD := by
    linear_combination hvD
  let wInt : W.DInt := (3 : W.DInt) * (vD + 3 * vD ^ 2 + 3 * vD ^ 3)
  have hwInt_max : wInt ∈ W.DMax := by
    dsimp [wInt]
    exact W.DMax.mul_mem_right _ W.three_mem_DMax
  have hwrelD : uInt ^ 3 - 1 = (3 : W.DInt) * wInt := by
    rw [hu_eq]
    dsimp [wInt]
    ring
  obtain ⟨zTheta, hzTheta⟩ := W.F_maps_DInt F W.thetaInt
  obtain ⟨lTheta, hlTheta⟩ := W.F_maps_DInt F W.lThetaInt
  obtain ⟨lOne, hlOne⟩ := W.F_maps_DInt F W.lOnePlusThetaInt
  obtain ⟨lAEle, hlAEle⟩ := W.F_maps_DInt F (W.lAInt i j)
  have hF_lA_res := W.res_of_F_lAInt hF i j hzTheta hlTheta hlOne hlAEle
  obtain ⟨aF, haF⟩ := W.F_maps_DInt F (W.aInt i j)
  have h3coe : (((3 : W.DInt) : W.D) : K3) = (3 : K3) := W.DInt_coe_nat 3
  have hthreeL_K : (3 : K3) * ((W.lAInt i j : W.DInt) : K3) =
      (((W.aInt i j : W.DInt) : K3)) ^ 26 - 1 := by
    have h := congrArg (fun z : W.DInt => ((z : W.DInt) : K3))
      (W.three_mul_lAInt i j)
    simpa [map_mul, map_pow, map_sub, map_one, map_ofNat, h3coe,
      Wit.aInt, Wit.thetaInt] using h
  have hFK : (3 : K3) * F ((W.lAInt i j : W.DInt) : K3) =
      (F ((W.aInt i j : W.DInt) : K3)) ^ 26 - 1 := by
    have h := congrArg F hthreeL_K
    simpa [map_mul, map_pow, map_sub, map_one, map_ofNat, h3coe] using h
  have hthreeF_K : (3 : K3) * ((lAEle : W.DInt) : K3) =
      (((aF : W.DInt) : K3)) ^ 26 - 1 := by
    rw [hlAEle, haF]
    exact hFK
  have hFaeq : F aK = aK * d ^ 3 := by
    rw [hd3']
    field_simp [ha_ne]
  have haIntK_val : ((W.aInt i j : W.DInt) : K3) = aK := W.aInt_val i j
  have haF_eq : ((aF : W.DInt) : K3) =
      ((W.aInt i j : W.DInt) : K3) * d ^ 3 := by
    calc
      ((aF : W.DInt) : K3) = F ((W.aInt i j : W.DInt) : K3) := haF
      _ = F aK := by rw [haIntK_val]
      _ = aK * d ^ 3 := hFaeq
      _ = ((W.aInt i j : W.DInt) : K3) * d ^ 3 := by rw [haIntK_val]
  have hpow_deq : (d ^ 3) ^ 26 = (((uInt : W.DInt) : K3)) ^ 3 := by
    dsimp [uInt]
    change (d ^ 3) ^ 26 =
      Wit.DIntToK3 W (dInt ^ 26) ^ 3
    rw [map_pow]
    change (d ^ 3) ^ 26 = ((((dInt : W.DInt) : K3)) ^ 26) ^ 3
    change (d ^ 3) ^ 26 = (d ^ 26) ^ 3
    rw [show (d ^ 3) ^ 26 = d ^ (3 * 26) by rw [pow_mul],
      show (d ^ 26) ^ 3 = d ^ (26 * 3) by rw [pow_mul],
      show 3 * 26 = 26 * 3 by norm_num]
  have haInt26 : (((W.aInt i j : W.DInt) : K3)) ^ 26 =
      1 + (3 : K3) * ((W.lAInt i j : W.DInt) : K3) := by
    linear_combination -hthreeL_K
  have hwrelK : (((uInt : W.DInt) : K3)) ^ 3 - 1 =
      (3 : K3) * ((wInt : W.DInt) : K3) := by
    have h := congrArg (fun z : W.DInt => ((z : W.DInt) : K3)) hwrelD
    simpa [map_sub, map_pow, map_one, map_mul, map_ofNat, h3coe] using h
  have hmain3 : (3 : K3) * ((lAEle : W.DInt) : K3) =
      (3 : K3) * (((W.lAInt i j : W.DInt) : K3) *
          (((uInt : W.DInt) : K3)) ^ 3 + ((wInt : W.DInt) : K3)) := by
    calc
      (3 : K3) * ((lAEle : W.DInt) : K3) =
          (((aF : W.DInt) : K3)) ^ 26 - 1 := hthreeF_K
      _ = ((((W.aInt i j : W.DInt) : K3)) * d ^ 3) ^ 26 - 1 := by rw [haF_eq]
      _ = ((((W.aInt i j : W.DInt) : K3)) ^ 26) * (d ^ 3) ^ 26 - 1 := by
          rw [mul_pow]
      _ = (1 + (3 : K3) * ((W.lAInt i j : W.DInt) : K3)) *
            (((uInt : W.DInt) : K3)) ^ 3 - 1 := by rw [haInt26, hpow_deq]
      _ = (3 : K3) * ((W.lAInt i j : W.DInt) : K3) *
            (((uInt : W.DInt) : K3)) ^ 3 +
            ((((uInt : W.DInt) : K3)) ^ 3 - 1) := by ring
      _ = (3 : K3) * ((W.lAInt i j : W.DInt) : K3) *
            (((uInt : W.DInt) : K3)) ^ 3 +
            (3 : K3) * ((wInt : W.DInt) : K3) := by rw [hwrelK]
      _ = (3 : K3) * (((W.lAInt i j : W.DInt) : K3) *
            (((uInt : W.DInt) : K3)) ^ 3 + ((wInt : W.DInt) : K3)) := by ring
  have hmain : ((lAEle : W.DInt) : K3) =
      ((W.lAInt i j : W.DInt) : K3) * (((uInt : W.DInt) : K3)) ^ 3 +
        ((wInt : W.DInt) : K3) := by
    exact mul_left_cancel₀ (show (3 : K3) ≠ 0 by norm_num) hmain3
  have hu3K : (((uInt : W.DInt) : K3)) ^ 3 =
      1 + (3 : K3) * ((wInt : W.DInt) : K3) := by
    linear_combination hwrelK
  have hdiffK : ((lAEle : W.DInt) : K3) -
      ((W.lAInt i j : W.DInt) : K3) =
      ((wInt : W.DInt) : K3) *
        (1 + (3 : K3) * ((W.lAInt i j : W.DInt) : K3)) := by
    rw [hmain, hu3K]
    ring
  let diffInt : W.DInt := lAEle - W.lAInt i j
  have hdiffInt_eq : diffInt =
      wInt * (1 + (3 : W.DInt) * W.lAInt i j) := by
    apply Subtype.ext
    apply Subtype.ext
    change ((lAEle : W.DInt) : K3) -
        ((W.lAInt i j : W.DInt) : K3) =
      (((wInt * (1 + (3 : W.DInt) * W.lAInt i j) : W.DInt)) : K3)
    have hprod_val : (((wInt * (1 + (3 : W.DInt) * W.lAInt i j) : W.DInt)) : K3) =
        ((wInt : W.DInt) : K3) *
          (1 + (3 : K3) * ((W.lAInt i j : W.DInt) : K3)) := by
      change Wit.DIntToK3 W (wInt * (1 + (3 : W.DInt) * W.lAInt i j)) =
        Wit.DIntToK3 W wInt *
          (1 + (3 : K3) * Wit.DIntToK3 W (W.lAInt i j))
      simp only [map_mul, map_add, map_one, map_ofNat, h3coe]
    rw [hprod_val]
    exact hdiffK
  have hdiffMax : diffInt ∈ W.DMax := by
    rw [hdiffInt_eq]
    exact W.DMax.mul_mem_right _ hwInt_max
  have hquot : Ideal.Quotient.mk W.DMax lAEle =
      Ideal.Quotient.mk W.DMax (W.lAInt i j) := by
    have hzero : Ideal.Quotient.mk W.DMax diffInt = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hdiffMax
    have hsub : Ideal.Quotient.mk W.DMax diffInt =
        Ideal.Quotient.mk W.DMax lAEle -
          Ideal.Quotient.mk W.DMax (W.lAInt i j) := by
      dsimp [diffInt]
      rw [map_sub]
    rw [hsub] at hzero
    exact sub_eq_zero.mp hzero
  have hfixed : (Ideal.Quotient.mk W.DMax (W.lAInt i j)) ^ 3 =
      Ideal.Quotient.mk W.DMax (W.lAInt i j) := by
    rw [← hF_lA_res, hquot]
  exact (W.lA_res_not_fixed_by_cube i j hij) hfixed

/-- PKG-14 (assembly of PKG-8/12/13, `W.θ ≠ 0, ≠ -1`).  For `(i, j) ≢ 0 (mod 3)`, `R` moves
the cube root `c_θ^i c_1^j` of `θ^i (1+θ)^j`. -/
theorem R_moves_cuberoots (W : Wit) (i j : ℕ) (hij : ¬ (3 ∣ i ∧ 3 ∣ j)) :
    ∃ σ ∈ Rsub, σ (W.cθ ^ i * W.c1 ^ j) ≠ W.cθ ^ i * W.c1 ^ j := by
  by_contra hnot
  push_neg at hnot
  let a : K3 := W.θ ^ i * (1 + W.θ) ^ j
  let c : K3 := W.cθ ^ i * W.c1 ^ j
  have hθD : W.θ ∈ W.D :=
    IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)
  have h1D : 1 + W.θ ∈ W.D := W.D.add_mem W.D.one_mem hθD
  have haD : a ∈ W.D := W.D.mul_mem (pow_mem hθD i) (pow_mem h1D j)
  have h1θ0 : 1 + W.θ ≠ 0 := by
    intro h
    apply W.theta_ne_neg_one
    linear_combination h
  have ha0 : a ≠ 0 :=
    mul_ne_zero (pow_ne_zero i W.theta_ne_zero) (pow_ne_zero j h1θ0)
  have hcθ : W.cθ ^ 3 = W.θ := by
    change (W.α ^ 3) ^ 3 = W.θ
    rw [← pow_mul, W.hα]
  have hc3 : c ^ 3 = a := by
    change (W.cθ ^ i * W.c1 ^ j) ^ 3 = W.θ ^ i * (1 + W.θ) ^ j
    rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [show i * 3 = 3 * i by ring, show j * 3 = 3 * j by ring]
    rw [pow_mul, pow_mul, hcθ, W.c1_pow_three]
  obtain ⟨F, hF⟩ := exists_frobLift
  have hR : ∀ σ ∈ Rsub, σ c = c := fun σ hσ => hnot σ hσ
  have hratio := frob_ratio_cube W hF haD ha0 hc3 hR
  exact mod9_not_cube W hF i j hij (by simpa [a] using hratio)

/-- PKG-15 (finite `F_3`-linear algebra + `R_char_formulas`).  Jointly the two characters of
`ρ σ`, `σ ∈ R`, hit all of `C_3 × C_3`: otherwise the image lies in a line
`i * chi1 + j * chi2 = 0`, contradicting `R_moves_cuberoots`. -/
theorem chars_surj (W : Wit) (ρ : Rsub →* Equiv.Perm (ZMod 9 × ZMod 3))
    (hρ : ∀ (σ : Rsub) p, (σ : Gal3) (W.root p) = W.root (ρ σ p)) :
    ∀ a b : ZMod 3, ∃ σ : Rsub, chi1 (ρ σ) = a ∧ chi2 (ρ σ) = b := by
  have hfixω : ∀ (σ : Rsub) (e : ℕ), (σ : Gal3) (W.ω ^ e) = W.ω ^ e := by
    intro σ e
    apply σ.2.1.2 (W.ω ^ e) 3 (by norm_num)
    rw [← pow_mul, mul_comm, pow_mul, W.hω.pow_eq_one, one_pow]
  have mul_chi1 : ∀ σ τ : Rsub, chi1 (ρ (σ * τ)) = chi1 (ρ σ) + chi1 (ρ τ) := by
    intro σ τ
    have hσ := (R_char_formulas W ρ hρ σ).1
    have hτ := (R_char_formulas W ρ hρ τ).1
    have hστ := (R_char_formulas W ρ hρ (σ * τ)).1
    have hcomp : ((σ * τ : Rsub) : Gal3) W.cθ =
        W.ω ^ (chi1 (ρ σ) + chi1 (ρ τ)).val * W.cθ := by
      change (σ : Gal3) ((τ : Gal3) W.cθ) = _
      calc
        (σ : Gal3) ((τ : Gal3) W.cθ) =
            (σ : Gal3) ((W.ω ^ (chi1 (ρ τ)).val) * W.cθ) := by rw [hτ]
        _ = (σ : Gal3) (W.ω ^ (chi1 (ρ τ)).val) * (σ : Gal3) W.cθ := by rw [map_mul]
        _ = W.ω ^ (chi1 (ρ τ)).val * (W.ω ^ (chi1 (ρ σ)).val * W.cθ) := by
              rw [hfixω σ _, hσ]
        _ = (W.ω ^ (chi1 (ρ σ)).val * W.ω ^ (chi1 (ρ τ)).val) * W.cθ := by ring
        _ = W.ω ^ (chi1 (ρ σ) + chi1 (ρ τ)).val * W.cθ := by
              rw [← W.omega_pow_add (chi1 (ρ σ)) (chi1 (ρ τ))]
    have hEq : W.ω ^ (chi1 (ρ (σ * τ))).val =
        W.ω ^ (chi1 (ρ σ) + chi1 (ρ τ)).val := by
      apply mul_right_cancel₀ W.cθ_ne_zero
      exact hστ.symm.trans hcomp
    exact ZMod.val_injective 3 (W.hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hEq)
  have mul_chi2 : ∀ σ τ : Rsub, chi2 (ρ (σ * τ)) = chi2 (ρ σ) + chi2 (ρ τ) := by
    intro σ τ
    have hσ := (R_char_formulas W ρ hρ σ).2
    have hτ := (R_char_formulas W ρ hρ τ).2
    have hστ := (R_char_formulas W ρ hρ (σ * τ)).2
    have hcomp : ((σ * τ : Rsub) : Gal3) W.c1 =
        W.ω ^ (chi2 (ρ σ) + chi2 (ρ τ)).val * W.c1 := by
      change (σ : Gal3) ((τ : Gal3) W.c1) = _
      calc
        (σ : Gal3) ((τ : Gal3) W.c1) =
            (σ : Gal3) ((W.ω ^ (chi2 (ρ τ)).val) * W.c1) := by rw [hτ]
        _ = (σ : Gal3) (W.ω ^ (chi2 (ρ τ)).val) * (σ : Gal3) W.c1 := by rw [map_mul]
        _ = W.ω ^ (chi2 (ρ τ)).val * (W.ω ^ (chi2 (ρ σ)).val * W.c1) := by
              rw [hfixω σ _, hσ]
        _ = (W.ω ^ (chi2 (ρ σ)).val * W.ω ^ (chi2 (ρ τ)).val) * W.c1 := by ring
        _ = W.ω ^ (chi2 (ρ σ) + chi2 (ρ τ)).val * W.c1 := by
              rw [← W.omega_pow_add (chi2 (ρ σ)) (chi2 (ρ τ))]
    have hEq : W.ω ^ (chi2 (ρ (σ * τ))).val =
        W.ω ^ (chi2 (ρ σ) + chi2 (ρ τ)).val := by
      apply mul_right_cancel₀ W.c1_ne_zero
      exact hστ.symm.trans hcomp
    exact ZMod.val_injective 3 (W.hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hEq)
  let κ : Rsub → ZMod 3 × ZMod 3 := fun σ => (chi1 (ρ σ), chi2 (ρ σ))
  have hκ_one : κ 1 = 0 := by
    have hρ1 : ρ 1 = 1 := map_one ρ
    simp [κ, hρ1, chi1, chi2]
  let S_add : AddSubgroup (ZMod 3 × ZMod 3) := {
    carrier := Set.range κ
    zero_mem' := ⟨1, hκ_one⟩
    add_mem' := by
      rintro x y ⟨σ, rfl⟩ ⟨τ, rfl⟩
      refine ⟨σ * τ, ?_⟩
      exact Prod.ext (mul_chi1 σ τ) (mul_chi2 σ τ)
    neg_mem' := by
      rintro x ⟨σ, rfl⟩
      refine ⟨σ⁻¹, ?_⟩
      have hmul : κ (σ * σ⁻¹) = κ σ + κ σ⁻¹ :=
        Prod.ext (mul_chi1 σ σ⁻¹) (mul_chi2 σ σ⁻¹)
      have h0 : κ (σ * σ⁻¹) = 0 := by rw [mul_inv_cancel]; exact hκ_one
      have hsum : κ σ + κ σ⁻¹ = 0 := by rw [← hmul]; exact h0
      have hsum' : κ σ⁻¹ + κ σ = 0 := by rw [add_comm]; exact hsum
      exact eq_neg_of_add_eq_zero_left hsum'
  }
  let Ssub : Submodule (ZMod 3) (ZMod 3 × ZMod 3) :=
    AddSubgroup.toZModSubmodule (n := 3) S_add
  intro a b
  by_contra hnot
  push_neg at hnot
  have hnotmem : (a, b) ∉ Ssub := by
    intro hmem
    change (a, b) ∈ Set.range κ at hmem
    obtain ⟨σ, hσ⟩ := hmem
    have hσ' : chi1 (ρ σ) = a ∧ chi2 (ρ σ) = b := by simpa [κ] using hσ
    exact (hnot σ hσ'.1) hσ'.2
  obtain ⟨f, hf_ab, hf_ker⟩ := Submodule.exists_le_ker_of_notMem hnotmem
  let ii : ZMod 3 := f (1, 0)
  let jj : ZMod 3 := f (0, 1)
  have hf_eq : ∀ x y : ZMod 3, f (x, y) = ii * x + jj * y := by
    intro x y
    have hdecomp : (x, y) = x • ((1, 0) : ZMod 3 × ZMod 3) + y • ((0, 1) : ZMod 3 × ZMod 3) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul]
    change x • ii + y • jj = ii * x + jj * y
    simp [smul_eq_mul, mul_comm]
  have hnonzero : ii ≠ 0 ∨ jj ≠ 0 := by
    by_contra h
    push_neg at h
    apply hf_ab
    rw [hf_eq a b, h.1, h.2]
    ring
  let i : ℕ := ii.val
  let j : ℕ := jj.val
  have hii : (i : ZMod 3) = ii := ZMod.natCast_zmod_val ii
  have hjj : (j : ZMod 3) = jj := ZMod.natCast_zmod_val jj
  have hi_lt : i < 3 := ZMod.val_lt ii
  have hj_lt : j < 3 := ZMod.val_lt jj
  have hij : ¬ (3 ∣ i ∧ 3 ∣ j) := by
    rintro ⟨h3i, h3j⟩
    have hi0 : i = 0 := by
      rcases h3i with ⟨k, hk⟩
      omega
    have hj0 : j = 0 := by
      rcases h3j with ⟨k, hk⟩
      omega
    have hii0 : ii = 0 := by rw [← hii, hi0]; simp
    have hjj0 : jj = 0 := by rw [← hjj, hj0]; simp
    exact hnonzero.elim (fun h => h hii0) (fun h => h hjj0)
  obtain ⟨σ, hσmem, hmove⟩ := R_moves_cuberoots W i j hij
  let σr : Rsub := ⟨σ, hσmem⟩
  have hmemS : (chi1 (ρ σr), chi2 (ρ σr)) ∈ Ssub := by
    change (chi1 (ρ σr), chi2 (ρ σr)) ∈ Set.range κ
    exact ⟨σr, rfl⟩
  have hfzero : f (chi1 (ρ σr), chi2 (ρ σr)) = 0 := by
    have hk := hf_ker hmemS
    simpa [LinearMap.mem_ker] using hk
  have hlinzero : ii * chi1 (ρ σr) + jj * chi2 (ρ σr) = 0 := by
    rw [← hf_eq]
    exact hfzero
  have hs := R_char_formulas W ρ hρ σr
  have hω1 : W.ω ^ ((chi1 (ρ σr)).val * i) * W.ω ^ ((chi2 (ρ σr)).val * j) = 1 := by
    rw [← pow_add]
    have hmod : (chi1 (ρ σr)).val * i + (chi2 (ρ σr)).val * j ≡ 0 [MOD 3] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      have h := hlinzero
      rw [← hii, ← hjj] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    simpa using pow_eq_pow_of_modEq hmod W.hω.pow_eq_one
  have hfixc : σ (W.cθ ^ i * W.c1 ^ j) = W.cθ ^ i * W.c1 ^ j := by
    rw [map_mul, map_pow, map_pow, hs.1, hs.2]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc
      (W.ω ^ ((chi1 (ρ σr)).val * i) * W.cθ ^ i) *
          (W.ω ^ ((chi2 (ρ σr)).val * j) * W.c1 ^ j) =
          (W.ω ^ ((chi1 (ρ σr)).val * i) *
            W.ω ^ ((chi2 (ρ σr)).val * j)) * (W.cθ ^ i * W.c1 ^ j) := by ring
      _ = W.cθ ^ i * W.c1 ^ j := by rw [hω1, one_mul]
  exact hmove hfixc

/-- The image of `R` on the 27 roots is all of `W`. -/
theorem image_eq_W (W : Wit) : ∃ ρ : Rsub →* Equiv.Perm (ZMod 9 × ZMod 3),
    (∀ (σ : Rsub) p, (σ : Gal3) (W.root p) = W.root (ρ σ p)) ∧ ρ.range.carrier = Wset := by
  obtain ⟨ρ, hρ, hW⟩ := R_acts_in_Wset W
  refine ⟨ρ, hρ, ?_⟩
  ext p
  constructor
  · rintro ⟨σ, rfl⟩
    exact hW σ
  · intro hp
    have := W_generated ρ.range (fun q ⟨σ, hσ⟩ => hσ ▸ hW σ)
      (fun a b => by
        obtain ⟨σ, h1, h2⟩ := chars_surj W ρ hρ a b
        exact ⟨ρ σ, ⟨σ, rfl⟩, h1, h2⟩) p hp
    exact this

/-- Iterating the action: `σ^n` acts on the roots as `(ρ σ)^n`. -/
theorem act_pow (W : Wit) (ρ : Rsub →* Equiv.Perm (ZMod 9 × ZMod 3))
    (hρ : ∀ (σ : Rsub) p, (σ : Gal3) (W.root p) = W.root (ρ σ p)) (σ : Rsub) (n : ℕ)
    (p : ZMod 9 × ZMod 3) : ((σ : Gal3) ^ n) (W.root p) = W.root ((ρ σ ^ n) p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    show ((σ : Gal3) ^ n) ((σ : Gal3) (W.root p)) = _
    rw [hρ σ p, ih]
    rfl

/-- **The local contradiction.** Some two elements of `R` have non-commuting cubes on a
root of `fb`. -/
theorem local_noncommute : ∃ σ τ : Gal3, σ ∈ Rsub ∧ τ ∈ Rsub ∧ ∃ w : K3,
    Polynomial.aeval w fb = 0 ∧ (σ ^ 3) ((τ ^ 3) w) ≠ (τ ^ 3) ((σ ^ 3) w) := by
  obtain ⟨W⟩ := exists_wit
  obtain ⟨ρ, hρ, hrange⟩ := image_eq_W W
  obtain ⟨p, hp, q, hq, hne⟩ := Wset_cubes_noncommute
  have hp' : p ∈ ρ.range.carrier := by rw [hrange]; exact hp
  have hq' : q ∈ ρ.range.carrier := by rw [hrange]; exact hq
  obtain ⟨σ, rfl⟩ := hp'
  obtain ⟨τ, rfl⟩ := hq'
  have hne' : ∃ x, ((ρ σ ^ 3) * (ρ τ ^ 3)) x ≠ ((ρ τ ^ 3) * (ρ σ ^ 3)) x := by
    by_contra hcon
    exact hne (Equiv.ext fun x => by_contra fun h => hcon ⟨x, h⟩)
  obtain ⟨x, hx⟩ := hne'
  refine ⟨σ, τ, σ.2, τ.2, W.root x, W.aeval_root x, ?_⟩
  rw [act_pow W ρ hρ τ 3 x, act_pow W ρ hρ σ 3, act_pow W ρ hρ σ 3 x,
    act_pow W ρ hρ τ 3]
  intro h
  apply hx
  exact W.root_injective h

/-! ## 5. The disproof -/

/-- **Target (negation of `OMA.S_mo_214693.main`).** -/
theorem disproof : ¬ IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots) := by
  intro h
  obtain ⟨z, hzT, hz⟩ := transfer h
  obtain ⟨σ, τ, hσ, hτ, w, hw, hne⟩ := local_noncommute
  exact hne (cubes_commute_on_Tloc hσ hτ (roots_mem_Tloc hzT hz hw))

/-!
## Work-package table

| PKG | statement | paper | difficulty (guess) | notes |
| --- | --- | --- | --- | --- |
| 0a | `isWild_mul/inv/one` | – | easy | ultrametric `spectralNorm` |
| 1 | `transfer` | §10 | easy–moderate | `IsAlgClosed.lift`, `adjoin_induction` |
| 2 | `normal_Tloc`, `mem_of_root_minpoly` | §10 | easy–moderate | `IntermediateField.normal_iSup` |
| 3 | `local_claim` | §§1–5 | **hardest** | valuation estimates; disc counting; no Newton polygon in Mathlib |
| 4 | `R_cube_acts_by_root_of_unity` | §§1, 6 | moderate | gcd reduction + binomial case |
| 5 | `exists_wit`, `Wit.aeval_root`, `Wit.root_injective` | §10 | easy–moderate | algebra in `K3` |
| 6 | `W_generated` | §10 | moderate | finite 3-group, Frattini |
| 7 | `R_acts_in_Wset`, `R_char_formulas` | §10 | moderate | bookkeeping |
| 8 | `Wit.D_le_Qur` | §9 | moderate | Hensel / roots of unity of order 26 |
| 9 | `V_moves_noncube_radical` | §7 | **hard** | Eisenstein total ramification, affine group, lifting |
| 10 | `exists_frobLift` | §8 | hard (template exists) | `mo-336218` (p = 2) |
| 11 | `comm_mem_R` | §8 | hard | |
| 12 | `frob_ratio_cube` | §8 | moderate (given 9, 10, 11) | |
| 13 | `mod9_not_cube` | §9 | moderate | mod-9 computation in `Z[θ]` |
| 14 | `R_moves_cuberoots` | §9 | easy (given 8, 12, 13) | |
| 15 | `chars_surj` | §10 | easy | `F_3` linear algebra |

Proved here: `disproof`, `local_noncommute`, `image_eq_W`, `act_pow`, `roots_mem_Tloc`,
`cubes_commute_on_roots`, `cubes_commute_on_Tloc`, `Wset_cubes_noncommute` (modulo the sorries
above and `fb_irreducible`/`fb_monic`, which are proved in `Scratch/Mo214693.lean`).
-/

end Mo214693Skel
