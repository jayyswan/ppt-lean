# Explorer pilot — random PowerPoint constructions and targeted period division, screened for hidden algebraic outputs (evidence only)

2027-01-01 · Claude Code (Opus 5.5) · Front 5 (engines and primitives) · [numerical] evidence; no theorem

Requested by Arya (project thread "Pilot random PowerPoint construction simulation"), as the one-hour pilot of
direction 8b in `notes/algebraic/Directions-Unconventional-2026-12-31.md` (PR 34, branch
`claude/project-thread-fppwv5`).

## Short answer

- Built a blind explorer: it draws random construction chains from the constructors of [Defs](../../Pptc/Defs.lean),
  with small rational settings, feeds outputs back in as data (depth ≤ 3), and tests every output that passed
  through a transcendental step (arc length, `arc_of_length` endpoint, sine / 2^x curve, or transcendental data)
  for a polynomial relation of degree ≤ 8 and height ≤ 10⁴ at 60 digits.
- **Result: 9,254 random constructions, 7,724 outputs that passed through a transcendental step, 151 of them
  algebraic (hits).**
- **Every hit is a catalogued collapse**: lines, Pythagorean-hodograph cubics and the semicubical parabola
  (rectifiable curves, [Toolkit Escape §2](Wall-Toolkit-Escape.md) case (a)), box extremes attained at an algebraic
  endpoint, a crossing of 2^x with a power curve at a rational point, and a length copied from an isometric copy of
  the same curve ([R6 §2.1](../offset-inversion/R6-chains.md)). No hit is of a new kind.
- So the pilot is consistent with Toolkit Escape Theorem A and Theorem C (conditional on GPC1): chains of
  transcendental steps produce algebraic numbers only through motivic coincidences. **The wall did not move.**
- Verdict on direction 8b: as a blind random search it is low-yield and is **paused** (kill criterion of the
  directions note met: every detected algebraic output lies in a catalogued family).
- **Targeted run (§6), added the same day.** Aimed at the one open mechanism that could let the transcendental tools
  *create* torsion data: walking exact fractions of perimeters (and remainder-cancelling combinations of them) on
  iterated offset-then-stretch words of an ellipse, the open node (BP) of Toolkit Escape §6. 3,077 walks; an exact
  height-free landing test (after a control showed the lattice test alone misses most genuine torsion landings);
  **no landing except circles, symmetry and the perimeter identity Per_d = Per_0 + 2π|d|**. Evidence for (BP) on
  short words; the wall did not move.

## 0. Relevance gate (written before computing)

*Uniform statement tested.* [Toolkit Escape](Wall-Toolkit-Escape.md) Theorem A [conditional: Huber–Wüstholz] says
that one `arc_length` / `arc_of_length` step with algebraic data gives an algebraic output only on a rectifiable
curve (a) or in special position (b); Theorem C [conditional: GPC1] extends this to chains on fixed curves, with
explicit gaps: genus ≥ 2 speed covers (power laws), curves with transcendental moduli, sine / 2^x steps, and (not
listed there but equally outside the fragment) offsets by transcendental distances and data fed forward from earlier
transcendental steps. The heuristic behind the repo's treatment of the transcendental constructors (Front 5 §1.2
item 8, "use only when a construction needs it") is that these gaps hide no new mechanism either.

*Kind of computation.* Rule 2 first bullet (counterexample search for a stated uniform claim) and 2(c) (exploratory
data on the family "random constructions of depth ≤ 3"). This is different from the ~340 targeted PSLQ tests of
[R4 §2.2](../offset-inversion/R4-combinations.md) and [R6 §5.4](../offset-inversion/R6-chains.md), which asked
whether *named transcendental targets* (tan x = x, beam, goat) are values of one-step families; here the outputs
are arbitrary and the question is whether any is *algebraic*.

*Outcomes.* (i) A hit outside the catalogue would be either an error in Theorem A/C's proofs (in scope) or a new
collapse mechanism in a gap; either way it would reopen direction 5 ("transcendental uniformity") with a concrete
object, and would be the first evidence that the transcendental constructors can create algebraic numbers not
already produced by the algebraic engines. (ii) No such hit: evidence for the heuristic in the gaps, at small
height and depth; nothing changes on the wall map, and 8b is paused.

*Time box.* One hour of compute (4 workers × 35 min) plus a short smoke test.

## 1. The explorer

Script: [`scripts/EXPLORER_random_constructions.py`](scripts/EXPLORER_random_constructions.py); classifier
[`scripts/EXPLORER_classify.py`](scripts/EXPLORER_classify.py); output
[`scripts/EXPLORER_pilot_2027-01-01.out`](scripts/EXPLORER_pilot_2027-01-01.out).

*Curves.* `ellipse`, `poly_graph` (degree 2–3 here), `power_law` with exponents
{3/2, 2/3, 1/2, 1/3, 5/2, 4/3, 5/3, 3, −1, 2}, `exp_two`, `sine`, `cubic_bezier`, followed by 0–2 random operations
among `translate_x/y`, `scale_x/y`, `rotate` (1°, 7°, 15°, 30°, 45°, 60°, 90°) and `offset`. Three positive-control
families are mixed in at low rate: lines, y = c·x^{3/2}, and Pythagorean-hodograph cubics (whose speed is a
polynomial).

*Data.* Each setting is a small rational (±{1, 2, 3, 1/2, 1/3, 3/2, 2/3, 5/2, 1/4, 3/4}) or, with probability 0.35,
an earlier output (depth < 3). So chains feed transcendental numbers into curve parameters, offsets, lengths and
arc endpoints.

*Readouts.*
- `inter_x/y` of an isolated crossing of two random curves (isolation stands in for `restrict`);
- `arc_length` between constructible points (graph-type curves: any constructible abscissa; Bézier: t ∈ {0, 1};
  ellipse: angle 0, π/2, π or arccos of a constructible value);
- `box_x/y` of the far end of an `arc_of_length` stroke, only when that coordinate is monotone along the stroke;
- `box_xmax` of the offset of a restricted arc (interior critical point or endpoint).

*Flag.* A number is *algebraic by construction* if only algebraic operations on algebraic data produced it. Every
other output is screened: integer relation among 1, x, …, x^d (d ≤ 8, coefficients ≤ 10⁴) with tolerance 10⁻⁴⁵ at
60 digits, then a residual check. The accidental residual of a relation of this height is ≥ 10⁻³⁶, so false
positives are not expected, and none was seen (every hit in §3 is explained exactly). A detected algebraic number is
re-flagged as algebraic before it is fed forward, so downstream outputs are not counted twice.

*Smoke test and a bug.* The first smoke run set precision with `mp.dps` (a no-op on the module), so everything ran
at 15 digits and `findpoly` reported spurious relations; fixed to `mp.mp.dps` and an explicit tolerance. After the fix
the positive controls fire: a line segment gives √10, PH cubics give rationals, y = x^{3/2} gives an algebraic
endpoint.

## 2. Numbers

Four workers (seeds 11–14), 35 minutes each, 2027-01-01 00:51–01:26 UTC. From
[`EXPLORER_pilot_2027-01-01.out`](scripts/EXPLORER_pilot_2027-01-01.out):

| quantity | count |
| --- | --- |
| construction steps | 9,254 |
| outputs screened | 8,026 |
| outputs through a transcendental step | 7,724 |
| … by readout: `arc_of_length` endpoint / `arc_length` / crossing / offset box | 3,060 / 1,962 / 1,913 / 789 |
| … by outer curve: polynomial / power / Bézier / ellipse / 2^x / sine / line | 1,957 / 1,604 / 1,272 / 991 / 738 / 685 / 477 |
| **hits** (verified relation, degree ≤ 8, height ≤ 10⁴) | **151** |
| outputs algebraic by construction (not screened as discoveries) | 302 (109 of degree ≤ 8 detected, a sanity check) |

The raw JSON records (about 1 MB) are not committed; the script reproduces them from the seeds up to the
time-dependent stopping point.

## 3. Classification of the hits

Every one of the 151 hits is listed in the `.out` file with its construction. The classifier assigns classes from the
outermost step; I checked each class by hand, and the two hits it could not place (class B) individually.

| class | hits | why the output is algebraic | catalogued where |
| --- | --- | --- | --- |
| L: arc along a line or an offset of a line | 47 | the length is a distance; a transcendental intercept does not change it | trivial |
| PH: Pythagorean-hodograph cubic | 40 | speed is a polynomial, so arc length is a polynomial in t | Toolkit Escape §2 (a), Front 5 §1.2 item 9 |
| N: semicubical parabola y = c·x^{3/2}, also rotated | 4 | ds = d((1 + 9c²x/4)^{3/2}) up to a constant | Toolkit Escape §2 (a) |
| E: offset-arc box attained at an arc endpoint | 48 | the endpoint is an algebraic anchor (checked: every one of the 48 has a rational or t ∈ {0, π/2, π, arccos r} endpoint); the "transcendental" flag came only from the other endpoint | flagging artefact |
| B: offset-arc box at an "interior" point | 2 | the transcendental datum does not enter the read coordinate: (1) it is the constant term of a parabola, a vertical shift, and the box reads x; (2) it is a vertical scale of an ellipse, and the box reads the horizontal extreme c_x + a + d | trivial |
| X: 2^x crossing an algebraic curve | 9 | a crossing at a rational point (e.g. 2^x = 2/x at x = 1); if x and 2^x are both algebraic, Gelfond–Schneider forces x ∈ ℚ | Toolkit Escape Part (B) |
| R: reused length | 1 | the length laid on a translate of 2^x is the length of a rotated copy of 2^x between the same parameters, so the endpoint is 2^{2/3} | R6 §2.1 |

Positive controls: classes L, PH and N are the controls, and they fire at the expected rate. No hit is of any other
kind.

## 4. What this says

- In scope of Toolkit Escape Theorems A and C the pilot found nothing against them, as expected.
- In the gaps of Theorem C (power laws of genus ≥ 2, transcendental moduli from non-similarity affine maps with
  transcendental factors, sine / 2^x steps, offsets by transcendental distances, data fed forward from earlier
  transcendental steps) it also found nothing new: every algebraic output came from a rectifiable piece, an
  algebraic endpoint, or an isometric reuse of a length. This is [numerical] evidence at depth ≤ 3, height ≤ 10⁴ and
  degree ≤ 8 only.
- Scope of the negative: random small-rational data. Special position (Theorem A (b)) and the Legendre critical
  points of the affine powers of exponent 1 + 1/n ([Power Inversion](../generalization/POWER-INVERSION.md)) have
  measure zero in this sampling, so the explorer cannot see them; it also cannot see algebraic outputs of degree > 8
  or height > 10⁴, which is where any wall-relevant output (degree ≥ 11 with a large Galois group) would live.
- **Wall impact: none.** No node of the wall map changes.

## 5. Status of direction 8b and what could still be worth doing

- **Blind random search: paused** (this note). Reason: the kill criterion of directions §8 is met, and §4 explains
  why: the only way a transcendental step lands on an algebraic number is a coincidence of measure zero, which random
  rational data never hits except through the trivially rectifiable pieces.
- The two variants that are not blind and could still pay: (a) sample on the *special-position loci* themselves
  (e.g. start points and lengths on Legendre critical points, torsion translates as in Toolkit Escape Lemma D), where
  Theorem A (b) says algebraic outputs do occur, and look for unexpected Galois groups there; (b) the degree track:
  aim outputs at the one-real-root degree-35 auxiliary of directions §5. Variant (a) in its period-division form is
  done in §6; the Legendre-point form and (b) are not started.
- The earlier agent's dismissal of simulation (not recorded in the repo) is consistent with this outcome; the
  structural reason is Toolkit Escape §2–4 plus R6 §3 (chains add numbers, not equation shapes).

---

## 6. Targeted run: division of perimeters on offset-then-stretch words (added later on 2027-01-01, at Arya's request)

Arya asked for more effort, with setups that exploit a hypothesis of special structure. The blind pilot cannot
hit special position (§4), so this run puts every construction there by design.

### 6.1 Hypothesis and relevance gate

*Special structure.* [Toolkit Escape §0](Wall-Toolkit-Escape.md) pre-registered one positive mechanism for
creating torsion data with the transcendental tools: **remainder-cancelling division of periods.** Walk a rational
fraction of a perimeter, (k/ℓ)·Per, or a combination of several perimeters, with `arc_of_length`. If the arc-length
differential *descends along [ℓ]* on an elliptic quotient of the speed cover (Lemma D's identity), the walk lands on
a torsion translate of the start point, which is an algebraic point with ℓ-division data. Theorem B
[proof-review] rules this out for base curves, their affine images and one offset (bounded deg f). The open node
is §6 (BP) there: iterated offset-then-affine words, whose speed covers have growing genus and whose deg f grows.
Lemma D needs deg f ≥ ℓ² − 1, i.e. 8 for ℓ = 3 and 24 for ℓ = 5; descent at ℓ = 2, 3 is solvable and harmless
for the wall, but finding it would show that iterated words do reach the descent identity, which is the
structural fact (BP) asks for.

*Uniform statement.* (BP) in Toolkit Escape §6: no drawable curve has an ℓ-descent arc-length differential. This
run is a counterexample search for it at small ℓ and short words (rule 2, first bullet).

*Outcomes.* A landing that no symmetry explains, on a word not covered by Theorem B: the descent identity occurs
on drawable iterated words. That would reopen the period-division route to (T) and revise PLAN-wall §4's
"no escape" premise. No such landing: evidence that (BP) holds for short words, with the scope below.

*Time box.* About 2.5 hours on 4 cores (raised from the one-hour default at Arya's request).

### 6.2 Setup

Script [`scripts/EXPLORER_period_division.py`](scripts/EXPLORER_period_division.py); classifier
[`scripts/EXPLORER_period_division_classify.py`](scripts/EXPLORER_period_division_classify.py); output
[`scripts/EXPLORER_period_division_2027-01-01.out`](scripts/EXPLORER_period_division_2027-01-01.out).

- *Curves.* Ellipse (a cos t, b sin t) with small rational a, b, followed by a word of rational linear maps
  (`rotate` + `scale_x/y` give every rational matrix) and offsets by small rational d, kept regular
  (1 − dκ > 0.2 on a 400-point grid). Kinds: **new** words (2–4 operations containing an offset followed by a
  linear map); **long** words (3–4 offset-then-linear pairs, ℓ = 3 only, aimed at deg f ≥ 8); **thmB** words
  (linear map then one offset) and plain **ellipses** as negative controls; **circles** as positive controls.
- *Speed, exactly.* After a word the velocity is φ(t)·M e′(t), with M the product of the linear maps and φ the
  product of offset factors 1 − dκ, where κ = det M · ab / (φ |M e′|³) at the time of the offset. So the speed is an
  explicit algebraic function of (cos t, sin t); no symbolic algebra or numerical differentiation is involved.
- *Lengths.* Perimeters by the trapezoid rule on the period (spectrally accurate, doubled until stable at 330
  digits). λ = Σ_j (k_j/ℓ)·Per_j (+ m·π/ℓ), where Per_j runs over the perimeter of the word and of every word
  obtained by deleting some offsets (all drawable closed curves, so all λ are constructible), and π enters because
  an offset changes a perimeter by 2π|d|. The first trial of each word is a single fraction k/ℓ·Per; the next two
  use random combinations (the "remainder-cancelling" couplings M1, M3).
- *Start points.* Base parameter with cos t₀ ∈ {1, 0, 3/5, 5/13, −3/5, 8/17, −7/25} (constructible points).
- *Test.* The endpoint is algebraic iff cos t₁ is (the word map is algebraic over ℚ). Newton with rising precision
  gives t₁ to about 300 digits; two lattice tests (flint LLL): degree ≤ 24 with coefficients < 10¹¹, and degree ≤ 12
  with coefficients < 10²², residual < 10⁻²⁵⁰; the relation is reduced to its irreducible factor.

### 6.3 Results

Two runs, 2027-01-01 (about 3.5 core-hours in all):

- **Run A** (01:56–02:50 UTC, 330 digits, lattice test only): 532 walks. Output
  [`EXPLORER_period_division_runA_2027-01-01.out`](scripts/EXPLORER_period_division_runA_2027-01-01.out).
- **Sensitivity check** ([`EXPLORER_torsion_control.py`](scripts/EXPLORER_torsion_control.py) →
  [`.out`](scripts/EXPLORER_torsion_control.out)). On an ellipse, walking k/ℓ of the period of the *holomorphic*
  differential dt/w lands exactly on a torsion translate, so the endpoint is algebraic. The lattice test detected
  **only 3 of 11** such landings (all ℓ = 3, degree 8, coefficients ≈ 10¹³); it missed every ℓ = 5 case and most
  ℓ = 3 cases, because the heights are larger than it can see. So run A alone is weak evidence.
- **Run B** (about 70 minutes on 4 cores, stopped early when memory ran out; one worker was killed by the kernel and
  its saved records are kept): 100 digits, plus an **exact translate test** that does not depend on heights. For
  every linear part M occurring in the word (identity and every prefix product), E_M: w² = |M e′(t)|² is an elliptic
  curve through which the speed factors, and dt/|M e′| is its holomorphic differential. The endpoint is the torsion
  translate R + t_{j/m} on E_M exactly when U = ∫_{t₀}^{t₁} dt/|M e′| is j/m times the real period; the test checks
  this to 40 digits for every m ≤ 60. It catches the holomorphic control landings that the lattice missed, and it
  flagged every circle control (621 of 621). Output
  [`EXPLORER_period_division_runB_2027-01-01.out`](scripts/EXPLORER_period_division_runB_2027-01-01.out).

| | run A | run B |
| --- | --- | --- |
| walks | 532 | 2,545 |
| circle controls | 141 | 621 (all detected by the translate test) |
| non-circle walks with ℓ ∈ {3, 5} | 287 | 1,395 |
| … on new words / long words / Theorem B words / plain ellipses | 134 / 17 / 37 / 99 | 800 / 121 / 105 / 369 |
| non-circle walks with a combination λ (more than one perimeter or π) | 101 | 546 |
| landings (translate or lattice) | 197 | 948 |
| landings not explained by circles or symmetry | **0** | **0** |

Every landing falls into one of four classes, listed in the `.out` files walk by walk:

- **C, circles** (words on a circle with similarities only are circles): rotation by 2πk/ℓ. Positive control.
- **S2, half perimeter**: linear maps and offsets commute with the central symmetry, so every word is centrally
  symmetric and half the perimeter ends at the antipode. Positive control (ℓ = 2, 4).
- **S4, quarter perimeter** from a vertex of a word without rotation or shear: ends at the next vertex.
- **Z, perimeter identity**: a combination λ that equals 0, the full perimeter or half of it because an offset by d
  changes a perimeter by exactly 2π|d| (e.g. 2/3·Per + 1/3·Per_sub + π/3 = Per when Per_sub = Per − π). A check of
  that identity, not a landing.

No walk on a plain ellipse or a Theorem B word landed with ℓ = 3 or 5, as Theorem B predicts, and no walk on a new or
long word did either.

### 6.4 What this says

- **Nothing against (BP).** On 1,395 targeted walks (run B), including 921 on offset-then-stretch words that
  Theorem B does not cover and 546 remainder-cancelling combinations of perimeters, no walk landed on a torsion
  translate of any of the word's elliptic curves E_M, for any torsion order up to 60, except by circles or symmetry.
  This is [numerical] evidence that short iterated words do not reach the ℓ-descent identity of Lemma D.
- **Scope.** Words of at most 4 operations (long words: 3–4 offset/stretch pairs), rational data of small height,
  start points with rational cosine, ℓ ∈ {2, 3, 4, 5} (run B tests every order m ≤ 60 once the walk is done). The
  exact test sees landings on the curves E_M only. A landing in another quotient of the speed cover's Jacobian
  (the genus ≥ 2 parts, or the elliptic quotients of the products |M e′||M′ e′|) would only be caught by the lattice
  test, whose reach is small (degree ≤ 6 with coefficients < 10⁸ in run B). Lemma D needs deg f ≥ 8 at ℓ = 3 and
  ≥ 120 at ℓ = 11, and words this short may simply be below the needed degree; the run says nothing about long
  words of the size (BP) needs.
- **What would strengthen it.** A genus-g version of Theorem B (listed as open in Toolkit Escape §6) would turn this
  into a proof for bounded words; the data say the statement is worth attempting. A run on the other quotients
  needs their explicit equations (the products σ_M σ_{M′} give genus-3 covers with an involution) and is the next
  step if the simulation line is continued.
- **Wall impact: none.** (BP) stays open, now with evidence on its side for short words.
