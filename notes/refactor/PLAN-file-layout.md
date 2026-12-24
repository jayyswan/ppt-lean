# Plan: file layout of `Pptc/`

Status: **revision 3, 2026-12-24. Nothing has been moved.**

Decided with the user: folders are by subject, `Basic.lean` goes away, and the layout must
fix four things: results are hard to find, the top level is cluttered, some files are huge,
and many names are vague. The specific folders and names below are a proposal.

Declaration names do not change (everything stays in `namespace Pconstructible`). Only
module names and `import` lines change.

## 1. Naming rules

1. A file is named for the result or object it covers. No `Basic`, `Main` or `Engine`.
   (`Defs` stays.)
2. A module docstring opens with one line stating its headline result.
3. A file over about 1000 lines gets a second look. It is split if it has natural parts.

## 2. Layout

`(was …)` gives the current file. `[a–b]` gives line ranges of `Basic.lean` or of the file
named, in the working copy of 2026-12-24.

```
Pptc/
  Defs.lean              what can be drawn
  Defs/                  Curves, TextBox
  Tactic.lean, Tactic/   unchanged

  Geometry/              tools that the other folders build on
    Rationals            [Basic 1–172]
    Coordinates          [Basic 173–282]   coordinates, square roots, distances
    Intersections        [Basic 283–424]
    Bezier               [Basic 720–837]   segments and cubic Béziers
    Translation          [translate_PConstructibleCurve, from Basic 2207–2243]
    Transforms           [Basic 2892–3331]
    BoundingBox          (was Box)

  Shapes/                results about particular figures, built on the folders above
                         and below
    Offset/              ParallelCurves (was Offset), BoundingBox (was BoxOffset),
                         Speed, ParabolaInversion (was OffsetInversion/*)
    Warp/                Bilinear
    BoundingBox/         PolynomialGraph (was BoxGraph), SineCheck (was BoxSine)

  Elementary/            reachable transcendentals
    Pi                   [Basic 1660–1747]   π and arccos
    ExpLog               [Basic 1748–1974]
    LambertW             [Basic 1975–2206]
    LaplaceLimit         [Basic 2207–2504]
    SineCosine           [Basic 2505–2703]
    Dottie               [Basic 2704–2839]
    InverseTrig          [Basic 2840–2891]
    ProjectileAngle      (was OffsetInversion/Projectile)

  Algebraic/             which roots are reachable
    DegreeAtMost6        [Basic 425–487]
    DegreeAtMost8        [Basic 488–719]
    Polynomials          [Basic 838–1204]   constructible coefficients
    Sextics              [Basic 1205–1465]
    BezierCeiling        [Basic 1466–1659]
    DegreeSeven/         split, see §3
    Octic/               QuarticPowerLaw (was Engine), AllOctics (was Main),
                         others unchanged
    TotallyReal/         RootExtraction (was Engines), SepticsAndOctics (was Main),
                         Chain/ (was Certificate, see §3), others unchanged
    Nonic/               RationalNonics (was Nonic); drop the `Nonic` prefix on the rest
    Solvable/            ComplexNumbers (was Basic), RealRoots (was Main)
    Trinomial/           (was Taylor/) Roots (was Engine), Field, Lift,
                         TaylorHypothesis (was Statement)

  Elliptic/
    SecondKind           [Basic 3332–3553]
    FirstKind            [Basic 3554–4282]   includes the lemniscate constant
    ThirdKind/           Complete [Basic 4283–5254],
                         Setup [ThirdKind 1–396], AboveOne [ThirdKind 397–end],
                         AllModuli (was ThirdKindAll/Main), rest of ThirdKindAll/
    Jacobi, JacobiAddition, JacobiHalving
    ArithmeticGeometricMean   (was AGM)
    SecondSingularValue       (was EllipticFSecondSingular)

  Gamma/                 one file per denominator
    Functional           (was GammaFunctional)
    Multiplication3      (was GaussMultiplicationK3)
    Thirds, Quarters, Twelfths, TwentyFourths   (were Gamma, see §3)
    Level24, Level24Identities                  (was Level24Alg)
    AllRationals, AllRationals/                 (was GammaRational)

  Hypergeometric/        Series (was Basic), RamanujanSignatures (was Signatures),
                         GoursatQuartic/ (was V7, V7Eval, V7MobiusEval, V7Real),
                         others unchanged
  HasseMinkowski/        QuadraticForms (was Basic), Theorem (was Main), others unchanged
```

`Basic.lean`, `TotallyReal.lean` and `Taylor/Main.lean` are deleted. The last two only
collect imports. `ThirdKindCirc.lean` (untracked) is an unfinished draft with only helper
lemmas; `ThirdKindAll/Circular` proves the result, so it is not carried over.
`NonicReal/` holds only notes and is not covered here.

## 3. Splitting the large files

| Now | Becomes (line ranges of the current file) |
|---|---|
| `Basic` (5254) | the ranges in §2 |
| `DegreeSeven` (4533) | `Companion` 1–575, `BringJerrard` 576–951, `PowerSums` 952–1229, `HermiteForm` 1230–2052, `NonSeparable` 2053–2443, `ConePoint` 2444–2664, `Certificate` 2665–3296, `StereographicLine` 3297–3957, `OnePair` 3958–end |
| `TotallyReal/Certificate` (3561) | `Chain/Steps` 1–529, `Continuity` 530–1052, `SignChanges` 1053–1918, `Inputs` 1919–2578, `StepPolynomials` 2579–3200, `Density` 3201–end |
| `Gamma` (1489) | `Thirds` 1–630, `Quarters` 631–985, `Twelfths` 986–1119, `TwentyFourths` 1120–end |
| `ThirdKind` (1403) | `Setup`, `AboveOne` |

Left whole, because each is one topic: `HilbertSymbol/Two` (1598), `Reciprocity`,
`HyperbolicLower`, `YSpace`, `Existence`, `Octic/OnePair`, `Hypergeometric/Quadratic`
(all 1000–1150).

A text scan for `private` declarations used across the cuts found some in two files:
`vecOf_polyOfVec` and `eval_map_ofReal` in `DegreeSeven`, and in `Certificate` three
helpers from `Steps` plus the continuity lemmas. Those lose `private`. The scan does not
see instances or `simp` attributes, so the build is the real test.

## 4. Removing `Basic`

23 modules and `Pptc.lean` import it. Each gets the pieces it uses; a section scan gives a
first list and the compiler finishes it. The algebraic files that import it use nothing
elliptic, so editing elliptic integrals should stop rebuilding `DegreeSeven`, `Octic` and
the rest. `Shapes/Offset` does use `Elliptic/SecondKind`.

**Links between folders.** `Geometry` and `Shapes` are separate so that the tools do not
depend on what is built with them; with one folder, `Geometry` depended both ways on
`Algebraic`, `Elementary` and `Elliptic`. The segment lemmas (`Basic` 720–782) sit after
`end AlgebraicNumbers` and move to `Geometry/Bezier` for the same reason. One two-way link
is left and accepted: `Geometry/Transforms` uses sine, cosine and arccos from
`Elementary`, which in turn uses `Geometry`. `depgraph_after.py` predicts the graph and
reports these links.

## 5. Finding things

Add `Pptc/INDEX.md`: one line per module with its headline, generated by a script from the
module docstrings, so that it can be regenerated and checked for drift.

## 6. Order of work

Each step ends with a build of what it touched and a commit.

0. Wait until the uncommitted work in `Basic`, `Defs`, `BoxGraph`, `Offset`,
   `Hypergeometric/Graphs`, `OffsetInversion/Parabola`, `Taylor/Engine`,
   `TotallyReal/Engines` is committed. Line ranges are rechecked then.
1. **Build coverage.** 43 modules are not reachable from `Pptc.lean`. Fix
   `Hypergeometric/GraphsClass` (it times out), move `Scratch/` out of `Pptc/`, and set
   `globs` on the library in `lakefile.toml` (exact glob still to be checked).
2. **Split and remove `Basic`,** creating the pieces at their final paths.
3. **Split** `DegreeSeven`, `Certificate`, `Gamma`, `ThirdKind`, one commit each.
4. **Move and rename,** one folder per commit, with `git mv`.
5. **Index and references.**

## 7. Costs and risks

- `notes/` cites `Pptc/*.lean` paths about a thousand times. Frozen notes are not
  rewritten; §2 serves as the old → new table. Update live ledger pages, `CLAUDE.md` and
  `AGENTS.md`.
- Every step forces a large rebuild, and this machine must not run a whole-project
  `lake build`. Build a few targets at a time.
- Other sessions must not be editing during a move.
