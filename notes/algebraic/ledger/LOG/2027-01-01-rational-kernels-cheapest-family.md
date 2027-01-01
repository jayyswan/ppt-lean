# 2027-01-01 · Claude (Opus 5.5) · Front 4 · Rational Kernels cheapest partner family

- Mechanism: the minimal-$d$ partner family ($s^2\in A$, so $s=ct$), for every $n$. Test: does it exist, and which curve must carry its shifts?
- [proof-review] Shift curve $\{\beta:(X+b_i)(X+\beta/c^2)\in A^2\}$ of genus $1+(n-3)2^{n-2}$, with the known point $\beta=c^2b_i$. It maps to $-F(-b_i)y^2=-F(-x)$.
- [exact + numerical] $n=2$: the §6 emptiness came from using only 2 terms. A 10-term partner with rational settings crosses $Z$ at the root's point, transversally. The $P=0$ emptiness holds over every field without $\sqrt2$.
- [exact, PARI] $n=3$: the shift curves are twists of $y^2=-F(-x)$ with ranks 2, 2, 1. $(b_i,1)$ has infinite order, so there are infinitely many shifts. End-to-end Reciprocal Sections check vanishes to $10^{-61}$ at all three roots.
- [proof-review] The cheapest family coincides with the Reciprocal Sections simultaneous-squares route. For $n\ge4$ the genus is $\ge5$. The wall is unchanged, and the open step is the current assignment's square identities, with the generator $Xc^2$ free.
- Scripts: notes/algebraic/scripts/WALL_rk_cheapest_family.py, WALL_rk_n3_elliptic.py (+ .out). Claim: CLAIMS/rational-kernels-cheapest-family.md.
