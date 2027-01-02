# 2027-01-02 · Codex (GPT-6) · Fronts 4 and 5 · First entries and PR 43

- Tested whether several crossings can hide the input in the normal closure without giving a root. [Disjoint Entry](../../Wall-Disjoint-Entry.md) [proof-review] settles (DE) for $n\ge9$ and gives the sharp root-free threshold $\binom n2$.
- [Paired Heights](../../Wall-Paired-Heights.md) [proof-review] forces linear coefficient height for bounded relative degree over cyclotomic settings on split-at-2 inputs. [Checks](../../scripts/WALL_disjoint_height_checks.py) [exact].
- Reviewed PR 43 in [Golden review §§1–2](../../Audit-Golden-Slice.md). Trace equivalence [proof-audited]. Corrected the base-change hypothesis and the gonality scope.
- [proof-review] §3 specializes the proposed first splitting cover at infinity. Direct half-angles are excluded above 34 in the unramified odd-first-degree split-input case. The paired slice can still specialize over nonreal constants.
- [proof-review] §4 excludes polynomial lines and conics from every ordered slice for $n\ge5$. [Exact minors](../../scripts/WALL_golden_review.py).
- [Exact group and interval replay](../../scripts/CHECK_golden_certificates.py) verifies the published count of 2,025 and new certified crops. The CSV itself was absent.
- Drop polynomial conics. Genuinely moving paired readouts remain open. [Audit request](../IDEAS/2027-01-02-golden-review-audit.md). No Lean changes.
