# Brief: fill `V_moves_noncube_radical` (MO 214693) — separate run, run AFTER `local_claim` is done

Status: ACTIVE (2026-12-25). `local_claim` and `exists_frobLift` are done and compile; this is the
last open `sorry`. Only one agent may run Lean at a time (memory: two Lean workers at once nearly
exhausted RAM on this machine).

FIRST ACTION, before any Lean: check the Teichmueller unit lemma (for `nrm u = 1` there is a root
of unity `w` with `nrm (u - w) < 1`; believed TRUE: residue field of `K3` is the algebraic closure
of F_3, every unit has a Teichmueller representative). Confirm each of steps a-c of the revised
route below is sound: sigma preserves `nrm`; `z^(3^k) - 1` small gives `z - 1` small for
`nrm z <= 1`; and `Vsub` needs only `IsWild` and `FixesRootsOfUnity` (NOT `FixesRadicals`), the
radicals being fixed because sigma is chosen in `Gal(K3/E)`. Write the exact Lean statements of
every lemma into `Scratch/Mo214693-VMOVES-PLAN.md` BEFORE proving anything.

## Goal

Replace the one `sorry` in `Scratch/Mo214693Skel/VMoves.lean`:

```lean
theorem V_moves_noncube_radical (D : IntermediateField ℚ_[3] K3) [FiniteDimensional ℚ_[3] D]
    (hD : D ≤ Qur) {a c : K3} (ha : a ∈ D) (ha0 : a ≠ 0) (hnc : ∀ d ∈ D, d ^ 3 ≠ a)
    (hc : c ^ 3 = a) : ∃ σ ∈ Vsub, σ c ≠ c
```

The statement is FROZEN, and so are `IsWild`, `InV`, `InR`, `Vsub`, `Rsub`, `Qur` and every
definition upstream. Do NOT redefine `Vsub`: I checked `Commutator.lean` and
`RadicalCriterion.lean` and that does not remove the work. `IsWild` is consumed as a real
hypothesis by `comm_mem_R` (via `isWild_conj_of_frob`, `isWild_mul`), by
`fixes_prime_to_three_radical` and by `local_claim`, so every member of any replacement `V`
would still have to be proved wild. The only consumer of this theorem is
`RadicalCriterion.lean:32`, and it needs only "some `σ ∈ Vsub` that moves `c`".

## Why this is hard (read `Scratch/Mo214693-VMOVES-SCOPE.md` first)

`Vsub = {σ | IsWild σ ∧ FixesRootsOfUnity σ}` is defined by a norm condition, so the proof
must CONSTRUCT an automorphism and prove `nrm (σ x / x - 1) < 1` for ALL `x ≠ 0` in `K3`.
Mathlib (v4.33) has no ramification groups, no maximal tame extension, no wild inertia and
no valuation API for finite subextensions of `K3 / ℚ_3`. Everything below is built from
`spectralNorm`, `Padic`, `hensel` and `AlgEquiv.liftNormal` /
`restrictNormalHom_surjective` / `IsAlgClosed.surjective_domRestrict_of_isAlgebraic`.

## Proof plan (UNAUDITED sketch — check each step before coding)

Let `T` = the field generated over `Qur` by all `m`-th roots of elements of `Qur`, `3 ∤ m`
(maximal tame extension), and `T' = T(μ_{3^∞})`.

1. **`isWild_of_fixes_tame_cycl`** (hard, 25–55 KB): if `σ` fixes `T'` pointwise then
   `IsWild σ`. This is the finite wild-inertia content. Suggested shape: for `x ≠ 0` in a
   finite Galois `L / ℚ_3`, show `σ x / x - 1` has norm `< 1` because `σ` acts trivially on
   the residue field and on the value group modulo 3-power torsion (so `σ x / x` is a
   principal unit up to a 3-power root of unity; but `σ` fixes `μ_{3^∞}`). Decide the
   cleanest finite-level formulation BEFORE writing code, and write it down in a note.
2. **`cube_root_not_mem_tame_cycl`** (easy–medium, 5–8 KB): `c ∉ T'`. Argument: `ω ∉ D`
   because `D ≤ Qur` is unramified and `ℚ_3(ω)` is ramified; `x^3 - a` is irreducible over
   `D` (`X_pow_sub_C_irreducible_of_prime` plus `hnc`), so `Gal(D(ω,c) / D) ≅ S_3`,
   non-abelian. If `c ∈ T'` then the 3-part of `D(ω,c) / D(ω)` would be cyclotomic, hence
   abelian over `D`, contradiction.
3. **Glue** (8–15 KB): a nontrivial automorphism of `D(ω,c)/D(ω)·...` extends to `K3` while
   fixing `T'` (`liftNormal` / `surjective_domRestrict_of_isAlgebraic`), then `σ ∈ Vsub` by
   (1), `FixesRootsOfUnity` by `σ|μ = id`, `σ c ≠ c`.

Expected total 40–80 KB plus 15–25 KB in `VMoves.lean`. The scope note's headline "70–130 KB"
is higher than its own parts.

## Revised, probably cheaper route for step 1 (from reading TauCeti `WildInertia.lean`, 2026-12-25)

TauCeti's `restrictNormal_mem_lowerRamificationGroup_one` (lines 338–421) proves "fixes the tame
radicals ⇒ lies in G_1" with an ELEMENTARY argument that needs no ramification-group machinery:
for a uniformizer ϖ with π₀ = u·ϖ^(p^k·m), p ∤ m, an m-th root β of π₀ is fixed by σ, and
v(β) = v(ϖ)^(p^k), so (σϖ/ϖ)^(p^k) ≡ 1, hence σϖ/ϖ ≡ 1. It uses only: σ acts trivially on the
residue field (inertia) and fixes one m-th root of π₀. Translate this to our norm setting and
skip the finite-Galois/G_1 detour. UNVERIFIED sketch for `IsWild σ`, with E := ℚ_3 adjoined all
roots of unity (V already requires σ to fix them) and all m-th roots of 3, 3 ∤ m:

 a. For `x ≠ 0` in `K3`, `val x = a / (3^k · m)` with `3 ∤ m`. Put `y = x^(3^k)`, so
    `val y = a / m`. Let `β^m = 3` (exists, `K3` alg. closed), `t = β^a`; σ fixes `t`
    (hypothesis); `u = y / t` has `nrm u = 1`.
 b. Unit lemma: for `nrm u = 1` there is a root of unity `ω` with `nrm (u - ω) < 1`
    (Teichmüller approximant). Suggested proof without Hensel in `K3`: `u` lies in a finite
    extension `L`; `O_L / 3` is finite, so `u^n ≡ 1 (mod 3)` for some `n = 3^s n'`, `3 ∤ n'`;
    from `z^(3^s) ≡ 1` get `z ≡ 1` (binomial/Frobenius in characteristic 3); then pick an `n'`-th
    root `r` of `u^(n')`'s principal part: since `K3` is algebraically closed, among the roots
    `r·ζ` (ζ^n' = 1) one has `nrm (r ζ - 1) < 1` because `∏ nrm (r ζ - 1) = nrm (r^n' - 1) < 1`.
    Set `ω = u / (principal unit)`.
 c. Then `σ u / u = σ(1+ε)/(1+ε)` with `nrm ε < 1`, so `nrm (σ u / u - 1) < 1`, so
    `(σ x / x)^(3^k) = σ y / y` satisfies `nrm (· - 1) < 1`, and `z^(3^k) ≡ 1 ⇒ z ≡ 1` gives
    `nrm (σ x / x - 1) < 1`. QED `IsWild σ`.

Estimated 15–30 KB instead of 25–55 KB. If this sketch holds, the "supply lemma" is NOT a
ramification-theory import but a unit-approximation lemma plus the Frobenius step.
Consequence for step 2: the target field is `E` above (not the full `T'`), and `c ∉ E` needs:
(i) `a` noncube in `D` ⇒ `a` noncube in `Qur` (the unit part is a cube iff in `1 + 9·O` after
dividing by a Teichmüller cube — check, and handle `3 ∤ v(a)` separately), then
(ii) `E / Qur` is abelian (compositum of the Kummer extension `Qur(3^(1/m))`, abelian because
`μ_m ⊆ Qur`, and `Qur(μ_(3^∞))`), while `Qur(ω, c) / Qur` has group `S_3`; so `c ∉ E`.
Then `σ ∈ Gal(K3 / E)` with `σ c ≠ c` exists by `IntermediateField.fixedField_fixingSubgroup`
(K3/E is Galois in char 0); `σ ∈ Vsub` by step 1 and since it fixes all roots of unity.

## TauCeti as a READ-ONLY reference (not a dependency)

`C:\dev\tc-bench\ws\prepush0\code\TauCeti\NumberTheory\LocalField\WildInertia.lean` (782 lines)
and `RamificationGroup.lean` (442 lines) contain the finite wild-inertia theory this lemma is
missing: `maximalTameExtension`, `mem_maximalTameExtension_of_pow_eq`,
`mem_wildInertiaSubgroup_iff_pow_eq` (wild inertia = inertia ∩ fixes all prime-to-p radicals),
`le_wildInertiaSubgroup_of_isProP`, `exists_mem_wildInertiaSubgroup_restrictNormal_eq` (lifting).
Read them for proof strategy and extract/specialize only what the plan needs. Do NOT import
or vendor them: the closure is ~190 modules / 44k lines, uses `attribute` and `notation`
(forbidden by the checker), and targets Lean 4.36 / a newer Mathlib. Copied or adapted proof
text keeps a `-- Source:` credit line. Note TauCeti states wildness via fixing radicals, not
via `nrm (σ x / x - 1) < 1`; bridging to our `IsWild` is still part of step 1.

## Hard rules

- Check Lean ONLY with the lean-lsp MCP (`lean_diagnostic_messages`, `lean_goal`,
  `lean_multi_attempt`, `lean_local_search`, `lean_hover_info`). No `lake env lean`, no
  `lake build`, no `lake_check`, except ONE narrow `lake build Mo214693Skel.<Module>` when an
  upstream `.olean` is missing or stale (build the module the file imports, not the whole lib).
- You may edit `Mo214693Skel/VMoves.lean`, add new modules `Mo214693Skel/VMoves*.lean` between
  `DArith` and `VMoves` (update the `import` line of the next module in the chain), append to
  `Scratch/Mo214693-LOG.md`, and write notes `Scratch/Mo214693-VMOVES-*.md`. Edit nothing else.
- Lint: no `sorry` (except the target until done), no double-quote character anywhere, no
  `#`-commands, no `native_decide`, `axiom`, `unsafe`, `partial`, `opaque`, `attribute`,
  `notation`, `macro`, `syntax`, `elab`, `Lean.*` imports, even in comments. Lines ≤ 100
  chars. Run `python -I Scratch/lts_lint.py --code <file>`; the "import Mo214693Skel.X not
  allowed" complaint is expected for module files.
- Targeted imports only (`import Mathlib.…`), never `import Mathlib`.
- One log line per proved lemma (what, byte size, running total of `Mo214693Skel`).
- No `git commit`, `git push`, PR, `tools/oma.sh`; never kill python/uv/uvx/node/opencode.
- If you copy proof text from an LTS Wiki page keep a `-- Source:` credit line.

## Budget and stop conditions

- Cap: 110 KB added in total. Report at 60 KB if parts 1–3 are not each proved or scoped.
- **Stop and write a note** (do not improvise) if: step 1's finite-level formulation cannot
  be stated with Mathlib's API; a plan step is false or needs a frozen definition changed;
  the 110 KB cap would be exceeded; or anything needs a push/PR.
- Order: write the plan for steps 1–3 into `Scratch/Mo214693-VMOVES-PLAN.md` (with the exact
  lemma statements) before proving anything; then prove 2, 3 against a `sorry`-ed step 1,
  then step 1 last.

## Done means

`lean_verify Mo214693Skel.V_moves_noncube_radical` shows only `propext`, `Classical.choice`,
`Quot.sound`; `grep sorry` finds none in `Mo214693Skel/*.lean` outside comments; log updated.
