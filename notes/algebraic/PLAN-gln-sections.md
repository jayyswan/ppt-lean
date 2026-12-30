# Looking inside constantterm/gln for a way to construct sections

2026-12-30 UTC · Codex · Front 4 · one 90-minute investigation

**Decision to make.** Can we use part of the proof to choose a section
over one finite totally real solvable field, starting with a curve and
real points? Promote this route only if the inspection identifies a
construction we can actually test. A theorem recovering a point from
a section still leaves the selection problem open.

Read [the previous review §4](../generalization/CONSTANTTERM.md#4-the-wall-by-route)
and [Proper sections §§1–2, 7](Wall-Proper-Sections.md) first. Keep
the classical number-field section conjecture [conditional] for the
point implication. The source inspection is [proof-review], with
no local Lean verification.

## 1. Target and failure tests

Put $T=\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}\subset L$.
Take $k\subset T$ finite over $\mathbb Q$ and a smooth proper
geometrically connected curve $X/k$ of genus at least two with a
point at every real place. For open targets use the boundary-excluding
double cover in [Proper sections §7](Wall-Proper-Sections.md).

**First lead to test.** The release's
[once-punctured statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/AlmostAllPlaces/Defs.lean#L15-L18)
starts with a single arithmetic group extension of type $(g,1)$.
It asks for local realizations at all but finitely many places and
finite ramification, then asserts a global realization [proof-review
of the statement]. Can we construct that extension from $X$ over an
allowed field without already choosing a section? Start by filling
the puncture in the proposed group data. Check whether its inertia
normalizer already supplies the missing splitting. If so, locate
the precise choice that created it. If the approach survives, prove
the recovered completion is $X$ over that field and the puncture
gives a rational point there. Independent local punctures do not
by themselves give one global extension.

**Proposed mechanism.** Use the local and reciprocity arguments in
the proof to choose compatible splittings on increasingly fine
geometric quotients. Either keep one $k\subseteq F\subset T$ finite
throughout, or construct one section over $T$ with a uniform bound
on its finite-level Galois orbit sizes. In the latter case §2 gives
descent [proof-review]. The bound can depend on $X$.

**Test before any mathematical computation.** Identify the first
lemma that can make a compatible choice without assuming a section
at the desired level. Write its inputs out in full and apply it to
a tower mixing abelian and nonabelian kernels. Success must give
a field or orbit bound independent of depth for a specified class
of towers, or a new uniform obstruction to the proposed construction.
A failure of one candidate only excludes that use of the lemma.

- **Mixed layers.** Start with a geometric quotient of the form
  $A_5^\Omega\rtimes C_2$ where the involution exchanges factors,
  then ask what happens when the next kernel is abelian. Test
  the rule against [Theorem B](Wall-Proper-Sections.md#1-the-test-and-the-answers).
  Agreement on the pro-$p$ quotients for every prime, or even on
  all solvable and all perfect quotients together, cannot certify
  descent of a chosen lift [proof-review]. Require the rule to
  distinguish or avoid the bad lifts, or prove a bound for its own choices.
- **Fixed field.** [Schinzel's quartic](https://www.math.univ-paris13.fr/~wittenberg/sectionq.pdf#page=1)
  has points everywhere locally and no full section over $\mathbb Q$.
  It has a point over $\mathbb Q(\sqrt7)$. A proposed rule deriving
  a section over the original field from local points alone fails.
  A rule allowing an enlargement must explain when that field stops growing.
- **Quantifiers.** [Taylor sections §§3–4](Wall-Taylor-Sections.md)
  already permit all bounded tests over growing fields [proof-review].
  Record whether a proof fixes the field, the local tuple, the section
  and the choices of conjugators before or after the level bound.

## 2. Read only the relevant files

Use the [PowerShell reader](scripts/WALL_gln_sections.ps1) from the
repository root with PowerShell 7.2 or later. It uses public
[Git tree metadata](https://docs.github.com/en/rest/git/trees#get-a-tree)
and individual raw files at [revision 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451).
It checks tree completeness, counts, sizes and Git blob IDs.
It writes no source files, creates no checkout and executes no Lean.

[Exact metadata](scripts/WALL_gln_sections.ps1) under `AnabelianGeometry/`

| Tree | Lean files | Source bytes if fetched in full |
| --- | ---: | ---: |
| SectionConjecture | 145 | 1,292,588 |
| PadicSection | 233 | 2,000,056 |
| ReciprocityLaw | 568 | 4,225,863 |
| Total | 946 | 7,518,507 |

The default catalog reads names and sizes only. The tested ten-file
seed reads **32,654 bytes** of Lean text, excluding API metadata
and HTTP overhead. Keep it in memory for repeated searches.

```powershell
$reader = './notes/algebraic/scripts/WALL_gln_sections.ps1'
$catalog = @(& $reader)
$seed = @(& $reader -Seed -View Source)
$seed | Select-String '^##|def Fixes|def FieldForm|fieldForm_of_ae|exists_extension_of_section|localToGlobal_of' -Context 0,3
$catalog | Where-Object Path -Match 'InertiaLifts|IntermediateStatements|RationalPoint/Tower' |
    Select-Object Path,Bytes
```

For subsequent batches choose exact case-sensitive paths from the catalog.

```powershell
$paths = @(
    'SectionConjecture/Statement/FundamentalGroups.lean'
    'SectionConjecture/AlmostAllPlaces/Defs.lean'
    'ReciprocityLaw/IntermediateStatements.lean'
)
$next = @(& $reader -Path $paths -View Source)
$next | Select-String '^##|\b(def|structure) (E|PAe|LocalToGlobal|OncePuncturedCaseAlmostEverywhere)\b' -Context 0,8
```

**Budget.** Cap the session at 40 source files and 512 KiB of
source, including repeats. Track the selected sizes in the catalog.
The reader enforces 12 files and 256 KiB per source call. The
session totals are manual. Each invocation rereads metadata for
the relevant trees. Reuse the arrays. If a limit is reached,
record the next unresolved reference and stop expanding.

`-View Outline` displays likely first declaration lines and imports.
It fetches the same bytes as `Source` and can miss multiline syntax
or match comments. Use numbered source for conclusions. A complete
declarations-only copy would still require reading the original
sources or obtaining a separate index. The existing whole-release
[filename scan](scripts/WALL_gln_index.ps1) is unnecessary here.

If a referenced symbol leaves these trees, try one narrow
[GitHub code search](https://docs.github.com/en/rest/search/search#search-code)
with an already authenticated CLI, substituting the symbol.

```powershell
gh api --method GET search/code -f 'q=exists_extension_of_section repo:constantterm/gln extension:lean' --jq '{incomplete: .incomplete_results, paths: [.items[].path]}'
```

Use results as leads only. Search can be incomplete and the query
does not pin a revision. If unavailable, translate a direct Lean
import to a path and read that single file at the pinned revision
on GitHub. Count it in the budget. No need to configure credentials,
run a build, or fetch the external proof export.

## 3. Trace the proof, in order

**0–15 minutes. Follow the actual proof terms.** [Source reading,
proof-review] The proper target in [Results/Main](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean)
imports the statement entry. In the ten-file seed follow these calls.
Line numbers are one-based. All paths below end in `.lean`.

| File and lines | What to follow |
| --- | --- |
| SectionConjecture/Statement/Main 10–12 | `sectionConjecture` calls `sectionConjecture_good` with the local and global inputs. |
| SectionConjecture/CompletionReduction/Main 111–113 | `sectionConjecture_good` calls `sectionConjecture_ae`. |
| SectionConjecture/AlmostAllPlaces/Main 29–58 | Read `fieldForm_of_ae`, `end_ae`, `fr_of_ae` and `lawAe_of_localToGlobal`. Start with this branch even though a similarly named composition file exists. |
| SectionConjecture/Statement/FunctionFields 35–40 | `FieldForm` reduces to `Fixes`, which takes a splitting and finds its unique invariant place. Mark that input throughout. |

**15–40 minutes. Extension and mixed layers.** In
[ExtensionOfASection/Main 94–113](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/ExtensionOfASection/Main.lean#L94-L113)
the proof introduces `s` and `hs` immediately. Start at
[`E` and its neighbors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/Statement/FundamentalGroups.lean#L175-L178).
Unfold `All` and `ExtOf`, test the inertia normalizer above, then trace
`Gen.extOf` backwards. Separate any construction independent of
`s` from operations extending a supplied section. Inspect
`InertiaLifts`, `GroupTheory` or `MarkedCurveConstruction` only
when a cited lemma needs them. Write the first mixed lifting square
and identify the kernel action, obstruction and source of a choice.

**40–60 minutes. Local points.** Read `PadicSection/Statement`
17–20, `Composition` 46–55 and `RationalPoint/Main` 15–19.
Track the section hypothesis through `indexPrimeTo` and `pointStep`.
Check whether `RationalPoint/Tower` or `ExistenceUniqueness` can
produce compatible local data before the global section exists.
Distinguish cofinite places, density one and a prescribed finite set.

**60–80 minutes. Reciprocity and field growth.** Trace
`ReciprocityLaw/LocalToGlobalMain` 17–19 into `LocalToGlobal`
27 onward and `IntermediateStatements`. Follow `curveOfAbelian`
only as needed. Identify precisely what the argument reconstructs
and whether it sees a marked point or splitting. Check whether the
proper proof actually uses an automorphic choice. A shared import
or a parallel equivalence in the challenge is insufficient evidence.
For any change of constants, record total reality, solvability of
the normal closure, and dependence on the tower level.

**80–90 minutes. Decide.** Save a short argument in
`notes/algebraic/Wall-gln-Internals.md` with one row per promising
lemma giving its pinned path and lines, actual quantified inputs,
output, field cost, use of a section, and mixed-layer test outcome.
Keep source excerpts out of the repo. Promote only a construction
that passes the tests, or isolate a smaller step whose proof would
settle a uniform tower assertion. If all inspected paths consume the
missing section, report the first such dependency on each path and
deprioritize this use of the release. An unfinished trace stays
open. A source map alone changes no wall claim. Update the Front 4
ledger and monthly log under the normal research protocol.
