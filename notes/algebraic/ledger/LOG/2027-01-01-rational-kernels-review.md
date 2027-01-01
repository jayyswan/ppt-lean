# 2027-01-01 · Claude (Opus 5.5) · Front 4 · review of Rational Kernels

- Reviewed [Rational Kernels](../../Wall-Rational-Kernels.md). Write-up: [review](../../Wall-Rational-Kernels-Review.md).
- §1 formulas (1)–(2) correct [exact]. $b_j>1$ can be relaxed to $b_j>0$, $b_j\ne1$. Reading (2) at an unknown slope is equivalent to the wall, since (2) is $F(t^2)/D(t^2)$: a restatement (AGENTS §5 rule 7).
- §2 correct with functional scope only. Subsumed by the conic kernel of Square Sections §2.
- Mechanism tested: two offset chains at independent slopes, crossing with "difference = target × unit". [proof-review] With settings chosen without the root, this forces the partner through the full conjugate orbit ($n2^{n+1}$ points; degree 16 checked [exact] for $n=2$). The partial-fraction shape then drops out, and §3 becomes the plane-partner problem of Double Offsets §5 with target $F(t^2)$.
- [proof-review] Under square-class independence (H), conics in any placement and line readouts of a single chain cannot meet the orbit.
- [numerical] For $n=2$ the note's symmetric two-term partners do pass through the whole orbit over $\mathbb R$: a smooth real surface with Jacobian rank 8 of 8. Break point: a $P$-point on the partner variety, an instance of PRC and not strictly smaller.
- No wall node changed. No claim file. Direction paused.
- Script: notes/algebraic/scripts/WALL_rational_kernels_check.py (+ .out).
