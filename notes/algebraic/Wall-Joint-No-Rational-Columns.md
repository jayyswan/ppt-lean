# The joint variety with no rational columns ($r_0=0$)

2026-12-31 UTC · Claude Code (Opus 5.5) · Front 4 · full $P$ ·
[proof-review] for §1, [exact mod p] for §2. Requested by Arya after
[Quadratic Completion §6.2](Wall-Quadratic-Completion.md).

## 0. Relevance gate

**Uniform statement.** Is $X^{\rm pr}_{0,n-2}=X_{n,n-2}/(N_h\rtimes S_{n-2})$ of general type for every
$n\ge6$? Notation as in [Joint Variety](Wall-Joint-Variety.md) §1: all $n-2$ columns are helpers,
each square up to a scalar of the helper field, and the helper field varies.

**Why this node.** (i) It is where the outputs of Relative Offsets with all shifts in one helper
field land, including every quadratic-completion tower (Quadratic Completion §6.2). (ii) It is
the **strongest** member of the family: for $r_0\ge1$ the group $N_h^{(k)}\rtimes S_k$ is a subgroup of
$N_h^{(m)}\rtimes S_m$, so $X^{\rm pr}_{r_0,k}\to X^{\rm pr}_{0,m}$ is finite and surjective, and general type of
the target gives general type of the source. A proof for all $n$ at $r_0=0$ would therefore also
settle the open break point (RU-C2) at $r_0=1,2$ of [C2 Induction §6](Wall-C2-Induction.md).

**Outcomes.** If the circuit forms give a generically finite canonical map, there are no covering
families of rational or genus-one curves at $r_0=0$ (and so at all $r_0$) for those $n$, and
solutions must be sporadic. If they do not, the test is inconclusive at that $n$ and the
interpolation count of Canonical Forms §2 decides whether more forms exist; a genuine drop of
Kodaira dimension would point to a covering family, which is what a constructive route needs.
The test could fail at any $n$.

## 1. Theorem R holds at $r_0=0$ [proof-review]

[Canonical Forms §3](Wall-Canonical-Forms.md) states Theorem R for $r_0\ge1$. The proof uses
$r_0$ only in step 3 (unbranched flats). On $X/N_h$ with $r_0=0$ the unbranched flats are
$W=\text{all rows}\cup B$ with $\emptyset\ne C=B^c$, and every such $C$ consists of helpers. The
condition $\sum_{j\in C}\deg j\ge2|C|+2$ holds once every column has even degree $\ge4$. So:

**Theorem R$_0$.** At $r_0=0$ the form $\omega\sum_{\pi\in S_m}{\rm sgn}(\pi)w^{\pi S}$ is a nonzero
holomorphic invariant form iff $G=S^c$ is a bipartite rigidity circuit, every column has even
degree $\ge4$, and no odd column permutation preserves $G$. $\square$

At $m=n-2$ the circuit has $4n-6$ edges, so the column degrees are $4,\dots,4,6$ (slack 2). The
determinant identity of Canonical Forms §7 holds unchanged, with no rational factor:
$P_G=\det[\prod_{i\in R_a}w_{i,l}]_{a,l}$. Descent of top forms to the quotient's resolution needs
no singularity hypothesis ([Canonical Quotient](Wall-Canonical-Quotient.md) Theorem A).

## 2. Generic finiteness for $6\le n\le20$ [exact mod p]

Script: `scripts/WALL_joint_r0zero_rank.py`, the determinant rank test of
`WALL_canonical_map_rank_det.py` run at $r_0=0$, with circuits from D-move chains on random
$n=6$ seeds plus random graphs, all re-verified by the pebble game. At a random
$\mathbb F_p$-point the gradients of $n+m+4$ circuit forms have rank $n+m-1$ (full, on the cone)
for **every $6\le n\le20$** (output in `.out`). Rank mod $p$ is at most the rank over
$\mathbb Q$, so full rank mod $p$ proves full rank.

**Corollary.** For $6\le n\le20$, $X^{\rm pr}_{0,n-2}$ is of general type, and so is
$X^{\rm pr}_{r_0,n-2-r_0}$ for every $r_0$ and every subgroup of the helper group.
This extends the $r_0=1,2$ range of Canonical Forms §4 / C2 Induction (certified up to $n=19$)
to $n\le20$. For quadratic-completion towers and all Relative-Offsets shift sets in one helper
field, there are no covering families of solutions in this range.

## 3. All $n$: where the $r_0=3$ induction stops [proof-review]

The induction of C2 Induction §3 needs a valid graph whose new row $v$ is adjacent to no helper
(the "rich" row), so that a form vanishes on $Z=\{w_{vu}=0\}$. At $r_0=0$ every neighbour of $v$
is a helper, so no circuit form vanishes on $Z$ (No-go 6.1 applies verbatim).

The column-swap divisors behave differently here. For any two columns $u,l$, every alternating
form vanishes on $\Delta_{ul}=\{w_{\cdot u}=w_{\cdot l}\}$ by antisymmetry. So the element of positive
order along $\Delta$ that (RU-C2) lacks is now **automatic**, but for every form at once. What a
proof needs instead is a ratio with positive order: one form of order $\ge2$ along $\Delta_{ul}$
whose companions have order exactly 1, carried through D-moves.

**Break point (R0-C2).** Find, at each level of a D-move induction, a circuit form whose order
along a column diagonal $\Delta_{ul}$ is at least 2 while that of an anchored companion is 1, or
another divisor where the forms separate. By §0 a proof here settles (RU-C2) as well.

## 4. Wall impact

The wall did not move. The result is a no-go for families in the stated range ($6\le n\le20$,
any helper group): solutions of the all-helper problem, if they exist, are sporadic there. It
does not exclude a sporadic point for any given $K$, which is all the wall needs. Nothing changes
for $M$ or $M_8$, and there are no Lean changes.
