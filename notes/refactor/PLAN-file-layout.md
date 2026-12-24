# Plan: file layout of `Pptc/`

Status: **proposal, 2026-12-24. Nothing has been moved.** Three decisions are open (§6).

## 1. What is wrong now

- 133 modules, 65k lines (not counting `Scratch/`). 43 modules are not reachable from
  `Pptc.lean`, so a plain `lake build` never checks them: all of `Hypergeometric/` (30),
  `GammaRational` (8), `JacobiAddition`, `JacobiHalving`, `ThirdKindCirc`, the
  `TotallyReal.lean` aggregator and `Warp/Bilinear`. `Hypergeometric/GraphsClass.lean`
  currently fails with a heartbeat timeout.
- `Basic.lean` is 5254 lines and 43 sections. In the editor, re-checking it after an edit
  took 10 s (near the end), 19 s (middle) and 26 s (near the top), measured with stock Lean.
- The top level holds 25 files that mix the core (`Defs`, `Tactic`) with single topics.
  Third-kind integrals are spread over `ThirdKind.lean`, `ThirdKindCirc.lean`,
  `ThirdKindAll/` and the last third of `Basic.lean`.
- Every algebraic development imports `Basic`, so an edit to the elliptic integrals there
  rebuilds `DegreeSeven`, `Octic`, `Nonic`, `TotallyReal`, `Solvable` and `Taylor`.

## 2. Target layout

Declaration names do not change (everything stays in `namespace Pconstructible`). Only
module names and `import` lines change.

```
Pptc/
  Defs.lean            unchanged (cited about 127 times in notes/)
  Tactic.lean, Tactic/ unchanged
  Basic.lean           becomes an umbrella: imports Basic/* and the two Elliptic files
  Basic/               split of the current Basic.lean (§3)
  Core/                Curves, TextBox, Box
  Drawing/             BoxGraph, BoxOffset, BoxSine, Offset, OffsetInversion/, Warp/
  Algebraic/           DegreeSeven, Octic/, Nonic/, NonicReal/, TotallyReal(/),
                       Solvable/, Taylor/
  Elliptic/            SecondKind, FirstKind, ThirdKindClosed (from Basic),
                       ThirdKind, ThirdKindCirc, ThirdKindAll/,
                       Jacobi, JacobiAddition, JacobiHalving, AGM,
                       EllipticFSecondSingular, Level24, Level24Alg
  Gamma/               Gamma, GammaFunctional, GaussMultiplicationK3, GammaRational(/)
  Hypergeometric/      unchanged
  HasseMinkowski/      unchanged (imports nothing else from Pptc)
```

## 3. Splitting `Basic.lean`

Checked by a text scan of declaration names: sections only depend on earlier ones, and no
`private` declaration is used outside its own section. The compiler is the real test,
since instances, `simp` sets and `@[pconstructible]` tags do not show up in such a scan.

| New file | Current lines | Content |
|---|---|---|
| `Basic/Engines` | 1–782 | reading coordinates, isolation, degree ≤ 6 and ≤ 8 |
| `Basic/Polynomials` | 783–1659 | Bézier, constructible coefficients, sextics, nonics |
| `Basic/ExpLog` | 1660–2504 | π, arccos, exp, ln, Lambert W, translation, Laplace limit |
| `Basic/Trig` | 2505–2891 | sine, cosine, Dottie number, inverse trig |
| `Basic/Transforms` | 2892–3331 | linear maps of the plane |
| `Elliptic/SecondKind` | 3332–3553 | incomplete second kind |
| `Elliptic/FirstKind` | 3554–4282 | incomplete first kind, lemniscate constant |
| `Elliptic/ThirdKindClosed` | 4283–5254 | `Π(n, c)` |

Line numbers are for the working copy of 2026-12-24, which has uncommitted edits.

## 4. Order of work

Each step ends with a full build of what it touched and one commit.

0. Wait until the uncommitted work in `Basic`, `Defs`, `BoxGraph`, `Offset`,
   `Hypergeometric/Graphs`, `OffsetInversion/Parabola`, `Taylor/Engine`,
   `TotallyReal/Engines`, `NonicReal/` and `ThirdKindCirc` is committed.
1. **Build coverage.** Fix `GraphsClass`, then make every module part of the default build
   (§6, question 1). This goes first so that every later move is checked.
2. **Split `Basic`** behind the umbrella. No importer changes.
3. **Move folders**, one folder per commit, with `git mv`.
4. **Narrow imports.** The algebraic files should import `Basic/*` pieces and not the
   umbrella, so elliptic edits stop rebuilding them.

## 5. Costs and risks

- `notes/` cites `Pptc/*.lean` paths about a thousand times. Frozen notes must not be
  rewritten, so keep an old → new path table in this file and update only live ledger
  pages, `CLAUDE.md` and `AGENTS.md`.
- Every step forces a large rebuild, and this machine must not run a whole-project
  `lake build`. Build a few targets at a time.
- Other sessions must not be editing during a move.

## 6. Open decisions

1. **How to guarantee coverage.** Recommended: move `Scratch/` out of `Pptc/`, then set
   `globs` on the library in `lakefile.toml` so that new files cannot be forgotten
   (the exact glob still needs checking). Alternative: list all modules in `Pptc.lean`.
2. **Keep `Defs.lean` and `Tactic.lean` where they are?** Recommended: yes.
3. **`HasseMinkowski` as its own library?** Recommended: not now.

## Not part of this plan

`Defs` needs the preset geometry from `TextBox`, but not the range lemmas at its end.
Moving those downstream would take their check time off every clean build.
