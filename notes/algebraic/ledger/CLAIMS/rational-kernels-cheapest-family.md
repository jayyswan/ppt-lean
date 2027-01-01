# Rational Kernels cheapest partner family (2027-01-01)

- **Field / scope:** Full $P$. Klein-symmetric partners of [Partners](../../Wall-Rational-Kernels-Partners.md) with $d=\deg s_*^2=n$ (the minimum), under square-class independence. Demonstrations for $n=2,3$ over $\mathbb Q$ add no new numbers.
- **Tag:** [proof-review] reduction. [exact] $n=3$ ranks (PARI) and square checks. [numerical] crossing and reciprocal-sum checks.
- **Source:** [Partners §7](../../Wall-Rational-Kernels-Partners.md), scripts WALL_rk_cheapest_family.py and WALL_rk_n3_elliptic.py

The cheapest family has partner slope $s=ct$ (or $t\,c(X_*)$). Each term's shift lies on $C_i=\{\beta:(X+b_i)(X+\beta/c^2)\in A^2\}$, of genus $1+(n-3)2^{n-2}$, with the known point $\beta=c^2b_i$. Its readout is a Reciprocal Sections Thm 1 crossing, so the family coincides with the simultaneous-squares route. For $n=2$ (conics) and for $n=3$ (positive-rank twists of $y^2=-F(-x)$) it works with rational settings. For $n\ge4$ the genus is $\ge5$.
