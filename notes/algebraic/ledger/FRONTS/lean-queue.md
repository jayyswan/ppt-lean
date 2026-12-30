# Front 6: Lean 4 Ground Truth & Formalization Queue (`Pptc/`)

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

**Parked.** For current paths use [Pptc/INDEX.md](../../../../Pptc/INDEX.md).
[AllDecics](../../../../Pptc/Algebraic/Decic/AllDecics.lean#L39) [Lean] covers
the nonic and decic membership goals below, including priorities 1, 2, 4 and 7.
The list records the older proposals. The earlier repository check follows.

**Verified repository state (2026-12-14):** **Zero live `sorry`s outside `Scratch/`** across the entire algebraic library (all earlier grep matches were doc-comments).

---

## 1. Machine-Checked Ground Truth (`[Lean]`, Sorry-Free)

| Capability | Lean Module(s) | Headline Theorem(s) | Scope / Notes |
| --- | --- | --- | --- |
| **Core PowerPoint primitives** | `Pptc/Defs.lean`, `Curves.lean`, `Shapes/OffsetCurves.lean`, `TextBox.lean`, `Box*.lean` | `PConstructible`, `PConstructibleCurve` | Field operations, `poly_graph` ($P$, deg $\le 6$), `cubic_bezier`, `power_law`, `sine`, `exp_two`, `offset`, `text`, `restrict`, `inter_x/y`, box readouts |
| **Degree through ten** | [AllDecics](../../../../Pptc/Algebraic/Decic/AllDecics.lean#L39) | `root_Pconstructible_deg10_coeffs` | All signatures over $P$ [Lean] |
| **Degree $\le 7$ (all)** | `Pptc/Algebraic/DegreeSeven/` + `Pptc/Algebraic/AllSeptics.lean` | `root_Pconstructible_of_nonreal_root`, `root_Pconstructible_deg7_coeffs`, `root_Pconstructible_totallyReal_seven` | Full $P$-coefficient closure through degree 7 |
| **Degree $8$ (all)** | `Pptc/Algebraic/AllOctics.lean` + `Algebraic/TotallyReal/Octics.lean` + `TotallyReal/Chain/` | `root_Pconstructible_deg8_coeffs`, `root_Pconstructible_totallyReal_eight` | Full $P$-coefficient closure through degree 8 (all signatures) |
| **$P$-quartic graph (`T1`)** | `Pptc/Algebraic/Octic/QuarticPowerLaw.lean`, `Pptc/Algebraic/TotallyReal/RootExtraction.lean` | `quarticGraph_general_PConstructibleCurve`, `powerLaw_quartic_root_PConstructible` | Enables $x^n = \text{quartic}$ over $P$ |
| **Rational nonics with a nonreal root (`T0`)** | `Pptc/Algebraic/Nonic/NonrealRationalNonics.lean` + `Pptc/HasseMinkowski/` (13 files, 4,465 lines) | `root_Pconstructible_of_rat_nonic_nonreal`, `root_Pconstructible_of_rat_nonic_nonreal_sep` | Full Hasse–Minkowski / Meyer over $\mathbb{Q}$ formalized |
| **All solvable real algebraic numbers ($L \subseteq P$)** | `Pptc/Algebraic/Solvable/{Basic,Roots,Galois,AbelRuffini,Main}.lean` (930 lines) | `root_Pconstructible_of_solvable_gal`, `root_PConstructibleC_of_solvable_gal` | Axioms verified: `propext`, `Classical.choice`, `Quot.sound` only (`PLAN-solvable-lean.md` Milestones 1–5 done) |
| **Conditional Taylor / `(SR)` closure (T0–T3)** | `Pptc/Algebraic/Trinomial/{Field,Lift,Statement,Engine,Main}.lean` (1,020 lines) | `realAlgebraic_Pconstructible_of_SR_F`, `..._of_SR_tower`, `..._of_SR_8`, `..._of_SR_quad`, `trinomial_root_Pconstructible` | Proves `(SR)` / weak trinomial-lift hypotheses $\implies \mathbb{R}_{\mathrm{alg}} \subseteq P$ (`PLAN-taylor-lean.md` T0–T3 done) |
| **Text-warp egg & piriform** | `Pptc/Shapes/BilinearWarp.lean` (376 lines) | `eggCurve_PConstructibleCurve_of_rule`, `piriform_PConstructibleCurve_of_rule` | Bilinear warp algebraic curves |

---

## 2. Formalization Backlog — PARKED

**Jason (2026-12-14): no new Lean formalization until there are real research results.** This table is a reference list of what *could* be formalized later. It is not a work queue: do not propose or start these items, and do not treat formalization as progress on the research fronts.

| Priority | Target | Paper Source & Epistemic Status | Why It Matters & Estimated Effort |
| --- | --- | --- | --- |
| **1 (Quick High-Impact Win)** | **First Lean-verified totally real primitive nonic** ($S_9$ Voight smallest field + `9T33` $A_9$ benchmark) | `codex-2026-12/.../voight-nonics.md`, `a9.md` `[exact]` | **Low effort, huge milestone!** Purely elementary polynomial identity $(T+2)\chi_u(T) = E(T^2) - t^3 + 3t$ over $\mathbb{Q}$ using already-defined `poly_graph` (quintic), `cubic_bezier`, `restrict`, `inter_x`, plus rational Sturm isolation + $S_9/A_9$ Dedekind proof. Zero new algebraic geometry needed! |
| **2 (High Impact)** | **Nonics over $P$ with $\le 3$ real roots (`S48`)** | `RealAlgebraicsProject` `S48.1`–`S48.2` `[proof-audited][interval]`, `cert48.py` | Fills the empty `Pptc/NonicReal/` directory! Closes $r \le 3$ nonics over $P$ uniformly (matches `Algebraic/TotallyReal/Chain/` interval-certificate pattern + `T1`). |
| **3 (Medium-High)** | **Engine S / Theorem C1: totally real $S_n$ numbers in $P$ for every $n$** | `notes/algebraic/C1.md` `[proof-review][exact]` | Proves $P \cap \mathbb{R}_{\mathrm{alg}}$ contains totally real $S_n$ numbers of **arbitrarily high degree** (uses `sine` $\times$ `sine` already in `Defs.lean`). |
| **4 (Quick Win)** | **First Galois-generic degree-10 number ($S_{10}$ decic)** | `notes/algebraic/H5.md`, `SUMMARY.md` §2 `[exact]` | Concrete worked example $q = x^{10} - 10x^8 + \dots - 3$ with explicit rational $\tau$; uses only `Pptc/Algebraic/AllOctics.lean` + `power_law 10` $\times$ rational sextic! |
| **5 (Medium)** | **3-real-root quintics in $M$ (and $M \subseteq P$ scaffolding)** | `codex-2026-12/.../real-points.md` §2 `[proof-review]` | Clean self-contained algebraic proof that every irreducible quintic over $M$ is totally real. |
| **6 (Medium-Hard)** | **`Pptc/Algebraic/Trinomial/` T4–T6** (geometry of $I_{K'}$, concrete instance, low-degree variants) | `notes/algebraic/PLAN-taylor-lean.md` | Connects `Pptc/Algebraic/Trinomial/TaylorHypothesis.lean` directly to geometric PSC / Taylor's question statement. |
| **7 (Hard)** | **`Nonic-five-cubic` ($\mathrm{PSp}_4(3)$ reduction for $r = 5$ nonics over $P$)** | `notes/algebraic/Nonic-five-cubic.md` `[proof-review][interval]` | Needs Krawczyk interval verification + ATLAS maximal-subgroup / $W(E_6)$ classification in Lean. |
| **8 (Medium)** | **PH cubic offset $\times$ conic infinite $S_9$ family** | `codex-2026-12/.../offset-nonics.md` `[proof-review][exact]` | Uses `offset` + `cubic_bezier` + conic; demonstrates a non-B5 totally real $S_9$ family in Lean. |

---

## 3. Lean Conventions Reminder

- Check `Pptc/Algebraic/TotallyReal/Chain/` for the established pattern of certifying open real conditions by exact rational arithmetic + interval enclosures.
- Check `Pptc/Algebraic/Nonic/` for the rational Tschirnhaus + power-law + gcd recovery pattern (directly reusable for Priorities 1 and 4!).
- Keep `Pptc/NonicReal/` as the home for over-$P$ nonic formalizations (`S48`, `Nonic-five-cubic`, Voight/$A_9$ benchmarks).
