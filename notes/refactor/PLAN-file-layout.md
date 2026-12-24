# Plan: file layout of `Pptc/`

Status: **revision 4, 2026-12-24. Nothing has been moved.** This revision takes in all the
suggestions of an independent review (Claude Opus 5.6, read-only, nothing compiled).

Decided with the user: folders are by subject, `Basic.lean` goes away, and the layout must
fix four things: results are hard to find, the top level is cluttered, some files are huge,
and many names are vague. The specific folders and names below are a proposal.

Declaration names do not change (everything stays in `namespace Pconstructible`). Module
names and `import` lines change, and a few declarations move or are deleted (§3, §6).

## 1. Naming rules

1. A file is named for the result or object it covers. No `Basic`, `Main` or `Engine`.
   (`Defs` stays.)
2. A degree result says which coefficients it covers: `Rational…` means rational only,
   otherwise any P-constructible ones.
3. A module docstring opens with one line stating its headline result.
4. A file over about 1000 lines gets a second look. It is split if it has natural parts.

## 2. Layout

`(was …)` gives the current file. `[a–b]` gives line ranges of `Basic.lean` or of the file
named, as committed on 2026-12-24.

```
Pptc/
  Defs.lean              what can be drawn
  Defs/                  Curves, TextBox
  Tactic.lean, Tactic/   unchanged

  Geometry/              tools that the other folders build on
    Rationals            [Basic 1–172], plus three_ and four_Pconstructible
    Coordinates          [Basic 173–282]   coordinates, square roots, distances
    Intersections        [Basic 283–422]
    Bezier               [Basic 720–837]   segments and cubic Béziers
    Translation          [Basic 2207–2227]
    Transforms           [Basic 2891–3328]
    BoundingBox          (was Box)

  Shapes/                results about particular figures
    GraphArcLength       (was BoxGraph)    any drawable C¹ graph
    SineArcLength        (was BoxSine)
    OffsetCurves         (was Offset)
    OffsetSpeed          (was OffsetInversion/Speed)
    OffsetBoundingBox    (was BoxOffset)
    ParabolaOffset       (was OffsetInversion/Parabola)
    BilinearWarp         (was Warp/Bilinear)

  Elementary/            reachable transcendentals
    Pi                   [Basic 1660–1747], plus pi_div_two_Pconstructible
    ExpLog               [Basic 1748–1972]
    LambertW             [Basic 1973–2206]
    LaplaceLimit         [Basic 2228–2503]
    SineCosine           [Basic 2504–2702]
    Dottie               [Basic 2703–2838]
    InverseTrig          [Basic 2839–2890]
    ProjectileAngle      (was OffsetInversion/Projectile)

  Algebraic/             which roots are reachable
    RationalDegreeAtMost8  [Basic 423–719]
    DegreeAtMost5        [Basic 838–1204]
    DegreeAtMost6        [Basic 1205–1465]
    BezierCeiling        [Basic 1466–1659]
    AllSeptics           [TotallyReal/Main 371–424]   every real root, degree ≤ 7
    AllOctics            (was Octic/Main)             every real root, degree ≤ 8
    DegreeSeven/         non-real-root case; split, see §3
    Octic/               QuarticPowerLaw (was Engine), others unchanged
    TotallyReal/         RootExtraction (was Engines), Recovery [Main 1–370],
                         Octics [Main 425–end], Chain/ (was Certificate, see §3),
                         others unchanged
    Nonic/               NonrealRationalNonics (was Nonic); drop the `Nonic` prefix
                         on the rest
    Solvable/            ComplexNumbers (was Basic), RealRoots (was Main)
    Trinomial/           (was Taylor/) Roots (was Engine), Field, Lift,
                         TaylorHypothesis (was Statement)

  Elliptic/
    SecondKind           [Basic 3329–3552], plus three helpers (§3)
    FirstKind            [Basic 3553–4280], plus hasDerivAt_ellipticF;
                         includes the lemniscate constant
    ThirdKind/           Complete [Basic 4281–end],
                         Incomplete [ThirdKind 1–266], AboveOne [ThirdKind 267–end],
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

`ThirdKindCirc.lean` (untracked) is an unfinished draft with only helper lemmas, and
`ThirdKindAll/Circular` proves its result by another route. It is not carried over; a copy
is in commit `6f26cba` on branch `backup/accidental-6f26cba`. `NonicReal/` holds only
notes and is not covered here.

## 3. Splitting the large files

| Now | Becomes (line ranges of the current file) |
|---|---|
| `Basic` (5254) | the ranges in §2 |
| `DegreeSeven` (4533) | `Companion` 1–564, `BringJerrard` 565–940, `PowerSums` 941–1220, `HermiteForm` 1221–2043, `NonSeparable` 2044–2432, `ConePoint` 2433–2654, `RootDecomposition` 2655–3245, `SignCertificate` 3246–3709, `StereographicLine` 3710–3946, `NonrealRoot` 3947–end |
| `TotallyReal/Certificate` (3561) | `Chain/Steps` 1–483, `Continuity` 484–1052, `SignChanges` 1053–1918, `Inputs` 1919–2564, `StepPolynomials` 2565–3200, `Density` 3201–end |
| `TotallyReal/Main` (550) | `Recovery`, `AllSeptics`, `Octics` as in §2 |
| `Gamma` (1489) | `Thirds` 1–630, `Quarters` 631–985, `Twelfths` 986–1119, `TwentyFourths` 1120–end |
| `ThirdKind` (1403) | `Incomplete`, `AboveOne` |

Left whole, because each is one topic: `HilbertSymbol/Two` (1598), `Reciprocity`,
`HyperbolicLower`, `YSpace`, `Existence`, `Octic/OnePair`, `Hypergeometric/Quadratic`
(all 1000–1150).

**Headers.** Each piece needs its own `namespace`, `open`, `section` and `variable` lines.
Cuts are placed at `section` or `end namespace` lines where the file has them. Those
still inside a section are in the file-wide sections of `TotallyReal/Certificate` and
`Main`, and in `Basic`'s `BezierGraph` (872–1657, whose pieces need `open Polynomial`
again) and `EllipticIntegrals`.

**Declarations that move**, so that a file does not import a much later one for a helper:

- `three_Pconstructible`, `four_Pconstructible` → `Geometry/Rationals`.
- `hasDerivAt_ellipticE`, `hasDerivAt_ellipticEIntegrand`,
  `ellipticEIntegrand_Pconstructible` → `Elliptic/SecondKind`.
- `hasDerivAt_ellipticF` → `Elliptic/FirstKind`.
- `pi_div_two_Pconstructible` → `Elementary/Pi`.

**`private`.** A text scan finds `private` declarations used across the cuts; they lose
`private`. `depgraph_after.py` lists them. The scan does not see instances or `simp`
attributes, so the build is the real test.

## 4. Removing the split files

`Basic` is imported by 23 modules and `Pptc.lean`. While importers move over, each split
file (`Basic` first) stays behind as a file of imports only, so that every commit builds;
it is deleted when nothing imports it. Each importer gets the pieces it uses: the script
gives a first list and the compiler finishes it.

**Do not prune imports by name search.** The `numTac` rule (in `Geometry/Rationals`) is
what lets `pconstructible` prove numerals, and no caller names it. Every file that uses the
tactic must reach `Geometry/Rationals`.

The algebraic files use nothing elliptic, so editing elliptic integrals should stop
rebuilding `DegreeSeven`, `Octic` and the rest. `Shapes/OffsetCurves` does use
`Elliptic/SecondKind`.

**Links between folders.** `Geometry` and `Shapes` are separate so that the tools do not
depend on what is built with them. One two-way link is left and accepted:
`Geometry/Transforms` uses sine, cosine and arccos from `Elementary`, which in turn uses
`Geometry`.

## 5. Finding things

First fix the module docstrings, so that each opens with its headline. Many do not now.
Two known cases: `Solvable/Main` says "straightedge and compass", and
`HasseMinkowski/Legendre` opens with norm transfer although its headline is rank-three
Hasse–Minkowski. Then add `Pptc/INDEX.md`: one line per module, generated by a script from
the docstrings, so that it can be regenerated and checked for drift. It should say that
`Gamma_rat_Pconstructible` covers every denominator, and that the per-denominator files are
kept for their closed forms.

## 6. Order of work

Each step ends with a build of what it touched and a commit.

0. Done: the work from other sessions is committed. Recheck line ranges before cutting.
1. **Build coverage.** 43 modules are not reachable from `Pptc.lean`.
   - `derivative_X_sq` is defined publicly in both `Hypergeometric/CubicUnique` (137) and
     `Hypergeometric/Heun` (72), so no file can import both. Delete one.
   - Have `Pptc.lean` import every module that nothing else imports, except
     `Hypergeometric/GraphsClass`, which times out. Fixing it does not block the rest.
   - Move `Scratch/` out of `Pptc/`, fix the imports there, and update
     `.opencode/tools/axiom_check.ts` (lines 94–96), which writes into it.
     `Scratch/CollapseTest` fails on purpose.
   - Once `GraphsClass` is fixed, set `globs = ["Pptc.*"]` on the library in
     `lakefile.toml` (the root and every submodule) and drop the extra imports.
2. **Split `Basic`,** creating the pieces at their final paths.
3. **Split** `DegreeSeven`, `Certificate`, `TotallyReal/Main`, `Gamma`, `ThirdKind`, one
   commit each. The script that cuts must keep CRLF line endings (`core.autocrlf` is true
   and there is no `.gitattributes`).
4. **Move and rename,** one folder per commit, with `git mv`.
5. **Delete** what is superseded: the import-only files (`Basic`, `TotallyReal`,
   `Taylor/Main` and the other split files), and `hyp_one_Pconstructible_of_den_24`
   (`Hypergeometric/Gauss` 573), which nothing calls and `hyp_one_rat_Pconstructible`
   covers. Update the docstring in `Hypergeometric/GaussRational` that mentions it.
6. **Docstrings, index and references** (§5, §7).

## 7. Costs and risks

- `notes/` cites `Pptc/*.lean` paths about a thousand times. Frozen notes are not
  rewritten; §2 serves as the old → new table. Update live ledger pages, `CLAUDE.md` and
  `AGENTS.md`.
- Every step forces a large rebuild, and this machine must not run a whole-project
  `lake build`. Build a few targets at a time.
- Other sessions must not be editing during a move.
- Not part of this plan: `companion7`, `companion9` and `companionN` look mergeable
  (unchecked).
