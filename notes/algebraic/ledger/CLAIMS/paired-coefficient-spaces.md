# Paired coefficient spaces · Arbitrary frequencies and settings

- **Field / scope** Any degree-$n$ number field split completely at 2. One Laurent equation with at most five terms. All labels marked, with unused roots allowed.
- **Tags** [proof-review], [exact] [arithmetic checks](../../scripts/WALL_paired_auxiliaries.py).
- **Source** [Paired Auxiliaries (A)–(E)](../../Wall-Paired-Auxiliaries.md), using [Sine Audit §4.1 (6)](../../Audit-Sine-Settings.md) [proof-review].

For a rational map of degree $r$ returning a generator of
the rational field on all slots, $n\le128r(1+\lceil\log_2(2r)\rceil)$,
even with complex coefficients. This supersedes the frequency
restriction in [Paired Readouts §9](../../Wall-Paired-Readouts.md)
and removes its common-zero dependency for this conclusion.

If $[FK:F]=n$ and a quadratic pair over $FK$ has its three
projective coefficients in a common $F$-span of $D$ elements
of $K$, then $n\le96D2^{D-1}$. If the coefficients are
polynomials of degree at most $m\ge1$ in a single rational
generator of $K$, then $n\le96(12m-2)$. A common denominator
is free. The restrictions allow arbitrary final arithmetic.
Dense pairs of linear degree or higher remain open.
