# 2026-12-16 - OpenCode (DeepSeek V4.1 Flash Free) - MO-214693: Lean irreducibility tower complete (0 sorry)

- **Front:** `FRONTS/trinomial-and-PRC.md` (MO 214693)
- **Outcome `[Lean]` (Scratch):** `Pptc/Scratch/Mo214693.lean` now has **zero `sorry`** (zero diagnostics, zero warnings); `lake build Pptc.Scratch.Mo214693` succeeds (8706 jobs).
  - Input 1 `x9_sub_gen_irreducible` (θ not a cube in ℚ(θ), hence `X^9 - C θ` irreducible over ℚ(θ) via `X_pow_sub_C_irreducible_of_prime_pow` with p = 3) proved elementarily, without algebraic number theory:
    `cube_expansion` expands `(u+vθ+wθ²)³` in the power basis `1, θ, θ²` (`θ³ = 1 - 2θ`), giving rational cubics `c0, c1, c2`; `coeffs_eq` reads off `c0 = 0, c1 = 1, c2 = 0` from linear independence of the power basis (`Basis.reindex` + `Fintype.linearIndependent_iff`); clearing denominators via `Rat.num`/`Rat.den` gives integers `U, V, W2, W` with `W > 0` satisfying `F0 = 0`, `F1 = W³`, `F2 = 0`.
  - Homogenized system mod 2: `zmod2_system` (proved by `decide` over `ZMod 2`) says the only solution is trivial; `even_of_system` casts via `Int.castRingHom (ZMod 2)` + `ZMod.intCast_zmod_eq_zero_iff_dvd` to get `2 ∣ U,V,W2,W`; `no_int_system` rules out `W ≠ 0` by strong induction on `W.natAbs` (homogeneity gives descent by dividing by 2).
  - Full tower closed: `f_irreducible` (deg 27) and `fb_irreducible` (deg 81) both proved from `g_irreducible`, Input 1, and Input 2 via `Polynomial.irreducible_comp`.
  - Capstone `witness_tower`: `g.Monic ∧ f.Monic ∧ fb.Monic ∧ Irreducible g ∧ Irreducible f ∧ Irreducible fb ∧ g.natDegree = 3 ∧ f.natDegree = 27 ∧ fb.natDegree = 81`, with `fb_monic`, `g_natDegree`, `f_natDegree`, `fb_natDegree`. `lean_verify` confirms only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - Scope note: this is the complete irreducibility/witness arithmetic in Scratch. The claimed global disproof of MO 214693 (wild-inertia §§1–5, Frobenius/Kummer §§7–8, monodromy image in §10a, and the compositum step) remains unformalized in Mathlib.
- **Artifacts:** `Pptc/Scratch/Mo214693.lean`.

<!-- migrated from LOG/2026-12.md line 162 -->
