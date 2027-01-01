# Lead K — R5 main line: the W3 loop, the Klein boundary, and non-stable solvable pencils (2026-12-19, Claude Code, Opus 5.5) — **OPEN**

- **Update 2026-12-19, session 3 (`notes/algebraic/Wall-Loop3.md`) `[proof-review]`, full toolkit:**
  - The §0.2 upgrade is done: Lemma O, Lemma A, Thm F hold for the section class $\mathfrak S_D$ (no section $\cong A_D$), which is sharp and contains every $P$-auxiliary below $A_D$.
  - Prop. B replaced by Neftin–Zieve (arXiv 2403.17167 Thm 1.1): branch (β) closed. Lemma T: fixed-point-free branch cycles $\Rightarrow$ rigid.
  - Break point (GP$_0''$): $A_D$-stable, generically free, isotrivial Hurwitz families of free primitive $\mathfrak S_D$-pencils on finitely many fixed $Y$.
  - $P$-escape: points on non-$A_D$-stable curves inside the Tschirnhaus surface/3-fold ($x^D=$ quadratic/cubic). Thm K$_\delta$ covers only stable maps.
  - **Next:** (1) prove $t^*_*:H^0(Y,2K_Y)\to H^0(\mathbb P^1,2K(B))$ surjective for free primitive pencils on faithful $A_D$-curves (Lemma T), or find the corank that survives; (2) a uniform gonality bound gon$(C)\ge D$ for curves of genus $\ge2$ on $V_{D-4}$, $D\ge8$. Write first; no searches on $X_7$ or $V_4$.
- **Update 2026-12-19, session 2 (`notes/algebraic/Wall-Loop2.md`) `[proof-review]`:**
  - Lemma O: descending pencils are stable or **free**. The (GP$_6$) GAP test below is void and was not run.
  - (GP) needs solvable *arithmetic* monodromy (correction).
  - Theorem F: if the maximal free intermediate curve has genus $\ge1$, only finitely many targets over $\mathbb Q$ qualify.
  - Cor. E2: the stable segment is pullback type of degree $\le\lfloor42\chi_D\rfloor$; module type is excluded `[exact]`.
  - Prop. B: affine pencils on a fixed $Y$ have $n\le168(g-1)$ for $p\ge173$. Cor. B1: rigid pencils serve finitely many targets.
  - **New break point (GP$_0'$):** a positive-dimensional family of free primitive affine pencils on one of finitely many fixed curves $Y$ (or $p\le167$ with $k$ unbounded).
  - **Rescoped 2026-12-19 (Jason): R5 now runs over $P$ with the full toolkit** (`PLAN-wall.md` §0.2). Lemma O, Theorem F and Prop. B are scoped to $M$ with solvable auxiliaries. Before (GP$_0'$), do §0.2 (a)–(c): the loop with $P$-engines ($V_{D-4}$ via $x^D=$ cubic, Engine S's $M_{n,K}$, degree-$\le8$ auxiliaries); the upgrade of Lemma O / Thm F beyond solvable; and the attempt on linear subspaces of $V_{D-4}$.
  - **Next:** (1) the rigidity attempt for such families with fixed source (`Wall-Loop2.md` §7.1; for large $n$ only $r=4$ moves); (2) a literature check of genus bounds for affine primitive groups with small $p$ (§7.2). Do not search pencils on $X_6$: that is per-instance drift.
- **Source:** `notes/algebraic/Wall-Loop.md` (R5 session 1). Degree, the real count $m$ and the 2-part are not decreasing measures on the loop. Degree drops only at $D\le5$, because gon$(T_D)\ge(D-2)!/2>D$ for $D\ge6$. The measure that drops in every known positive case is the **monodromy of the auxiliary pencil** (Bring–Jerrard: a stable icosahedral $S_3$-pencil).
- **Theorem K `[proof-review]`:** for $D\ge6$, stable pencils (conjugates projectively equivalent) have nonsolvable monodromy, and equivariant chains stop at genus $\ge1+D!/168$. Lemma K.4: every solvable pencil factors through an equivariant solvable map onto a faithful $A_D$-curve (primitive or floor case).
- **Break point (GP$_D$):** a $k''$-rational ($k''\subset kL$) **non-stable** solvable pencil on $T_f$ (resp. $C_K$) with a real arc. A yes for all $D$ gives the silent half of (MS-2) in one step.
- **Next:** (1) the (GP$_6$) GAP test, `Wall-Loop.md` §6.1 (one session, pre-registered stop, no $D=7$); (2) the uniform attempt on primitive solvable pencils: Riemann–Hurwitz for $\Phi$ against the affine structure of the primitive factors (§6.2). Do not run sporadic-point searches: that is per-instance drift (§5).

<!-- migrated from IDEAS.md line 352 -->
