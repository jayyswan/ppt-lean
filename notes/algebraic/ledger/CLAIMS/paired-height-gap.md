# Paired heights · Height cost of a first entry with cyclotomic settings

- **Field / scope** $K$ of degree $n\ge9$, group $S_n$ or $A_n$, split completely at 2; one two-sine equation with coefficients in a cyclotomic field of any conductor. Does not cover non-abelian solvable settings, dependent successive crossings, or arbitrary height (which the toolkit allows).
- **Tag** [proof-review].
- **Source** [Paired Heights §§1–4](../../Wall-Paired-Heights.md), using [Disjoint entry degrees](disjoint-entry-degrees.md).

If a root of the equation gives a first entry of degree
$m<\binom n2$, then $m=dn$ and
$h(P)+\tfrac12\log5\ge n\log2/(3\cdot2^{d+1})$ for the
coefficient height $h(P)$. So a paired crossing ($d\le2$) with
cyclotomic settings needs coefficient height at least linear
in $n$. For bounded height some equation in a batch must have
degree at least $n(\log_2n-O(1))$. See also the
[exact checks](../../scripts/WALL_disjoint_height_checks.py)
of the power and conductor inequalities.
