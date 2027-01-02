# Golden slice · Trace form and settings-curve dichotomy

- **Field / scope** Full $P$. Slice $H=C_n+aC_{n-1}+b$ of Engine S, settings in a field $B\subset P$, target $K$ of degree $n\ge5$ with group $S_n$ or $A_n$.
- **Tags** Trace equivalence [proof-audited], [exact] [check](../../scripts/WALL_golden_review.py). Corrected curve statement [proof-review].
- **Source** [Golden Slice Global §§2–3](../../Wall-Golden-Slice-Global.md).

The charpoly of a generator $x$ of $E/B$ is $C_n+aC_{n-1}+b$ iff
$\operatorname{Tr}C_k(x)=(\operatorname{Tr}x)^k$ for $2\le k\le n-1$. Settings reaching $K$
are represented by generators on a twisted surface $V_K$.
For geometrically integral source curves, **provided $A_n$ still
acts over $B$**, the settings image has trivial geometric
monodromy or geometric monodromy containing $A_n$. In the
second case the geometric source dominates the geometric
splitting cover. See [scope correction](retractions/2027-01-02-golden-slice-scope.md).

**Update 2027-01-02.** The moving inverse-pair case of
[§8](../../Wall-Golden-Slice-Global.md) uses [Paired
Readouts §7](../../Wall-Paired-Readouts.md) under its hypotheses.
See [specialization](golden-specialization.md) and
[polynomial conics](golden-polynomial-conics.md). A moving
real paired construction for a prescribed field remains open
over general settings. [Inertia Cycles](inertia-cycles.md)
excludes the universal full slice over abelian constants.
