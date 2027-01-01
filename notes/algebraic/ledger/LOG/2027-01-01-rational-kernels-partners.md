# 2027-01-01 · Claude (Opus 5.5) · Front 4 · Rational Kernels partners

- At the user's direction, developed note §3 constructively instead of leaving it paused. Write-up: [Partners](../../Wall-Rational-Kernels-Partners.md).
- Mechanism: second offset chain $W$ crossing $Z$ at its own slope. Test: can the sibling conditions be written without the root, and how hard must the partner slope be?
- [proof-review] Partner Lemma: slope and radicals of $W$ at the crossing lie in $L_*=P(t_*,\rho_i)$. The crossing conditions are linear in the weights. The sibling conditions are a polynomial system over $P$ in coordinates over $A=P[X]/F$, written out for $n=2$. Solutions with $Q=0$ are only trivial.
- Count: $2m+n-n2^{n-1}$ free parameters, so there is room for every $n$. Each added partner term is one square identity and one linear column.
- [proof-review + Lean octics] A useful slope needs $\deg_P s_*^2\ge9$. Each shift is then a $P$-point of a conjugate-branched square curve of genus $\ge769$. That is the sharpest open step, at the boundary of Reciprocal Sections Thm 3.
- [numerical, inconclusive] $n=2$ fibre at $\beta=(5,7)$: 21 complex solutions, but the set is not conjugation-closed, so the field could not be recognised. Needs Gröbner (not available here).
- Scripts: notes/algebraic/scripts/WALL_rational_kernels_partners.py (+ .out). Claim: CLAIMS/rational-kernels-partner-lemma.md. Wall unchanged.
