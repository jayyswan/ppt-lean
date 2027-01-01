# 2026-12-21 · Claude Code · Front 4, the joint generator–helper variety (PLAN-wall §4 target)

- Mechanism tested: could a covering family of solutions supply the forms beyond Elliptic Shifts Theorem 1, as rank growth on an abelian fibration does for three shifts? A covering family means one parametrised by a rational, genus-$\le1$ or abelian variety, with the generator varying and the helper fixed or varying. Falsifiable as a Kodaira-dimension question on one variety per input field.
- [proof-review] notes/algebraic/Wall-Joint-Variety.md §§1–2. $X_{n,m}$: $w_{ij}^2=Y_i+z_j$ is a Kummer cover of the $K_{n,m}$ arrangement. On the De Concini–Procesi model it has canonical singularities (Reid–Tai). The discrepancy over $L_{A,B}$ is $(a-2)(b-2)-1$; test-divisor Lemma 2.3.
- [proof-review] §3, Theorem B: $X_{n,m}$ is of general type iff $\min(n,m)\ge4$. Base case: an exact certificate for $X_{4,4}$ with $t=3/2$. Induction: curve fibrations plus Viehweg/Kollár subadditivity. Projective witnesses ($X/N_h$): general type iff $n\ge5$.
- [proof-review; exact base cases] §4, Theorem C: with the helper field varying, $X/S_k$ and $X/(N_h\rtimes S_k)$ are of general type for $n\ge n_0$. Projective: $n_0=2k+3$ for $k\le12$. Honest squares: $n_0\le13$ for $k\le8$. Both are uniruled for $k>g(C_Y)$ resp. $g(D_Y)$.
- Outcome: unconditional no-go for covering families in these ranges (Cor. 5.1); non-density only under Bombieri–Lang (Cor. 5.2, conditional). **The open step itself (projective, $k=n-5$) is not certified**: the LP optimum is $<1$ for $9\le n\le20$. Break point (smaller, geometric): a relative-theta certificate on ${\rm Sym}^kD_Y$, or a G0-type classification of curves on $X_{n,4}$.
- [exact] notes/algebraic/scripts/WALL_joint_variety.py (Python 3.13, scipy 1.18 HiGHS for the search; every certificate is re-checked in Fractions), about 6 s.
- Wall status unchanged; no root acquired. Updated front 4, CLAIMS, INDEX, IDEAS, PLAN-wall (§0.3 entry, §4 status, log).

<!-- migrated from LOG/2026-12.md line 721 -->
