# Canonical forms on the open-step helper varieties: alternating monomials from rigidity circuits

2026-12-31 · Claude Code (Opus 5.5) · Front 4 (Arena B family node; Joint Variety Theorem C; RU; BP) · [proof-review], [exact], [exact mod p] as marked

**Short answer.**
1. **There are no "non-polynomial" canonical forms.** Every holomorphic top form on a resolution of $X_{n,m}/G$ is $\omega\cdot P$ with $P$ a
   polynomial of degree $d=(n-2)(m-2)-2$ in the $w_{ij}$ (Lemma P). Its order along each exceptional divisor is the minimum over the
   sign-character components $w^SQ_S$. So existence is a finite interpolation problem, one per character $S$. The Joint Variety LP failed
   because it only uses **products** of special linear forms. The missing object of Joint Variety §6 is a **sum**: an alternating sum over the
   helper permutations.
2. **Theorem R [proof-review].** The alternating monomial $\omega\sum_{\pi\in S_k}{\rm sgn}(\pi)\,w^{\pi S}$, with $|S|=d$, is a nonzero canonical form on
   $X_{n,m}/(N_h\rtimes S_k)$ iff the complement graph $G=([n]\times[m])\setminus S$ satisfies three conditions:
   - it is a bipartite **rigidity circuit** in the plane (it has $2(n+m)-2$ edges, and every proper subgraph satisfies Laman's count);
   - every helper column has even degree $\ge4$;
   - no odd permutation of the helper columns preserves $G$.
3. **Existence [exact].** Such circuits exist at the open step ($m=n-2$; $r_0=1,2,3$; $k=n-2-r_0$) for **every $6\le n\le30$**, checked
   with the pebble game and cross-checked against the flat-by-flat test. The exact interpolation count agrees with all controls,
   including 0 on the uniruled varieties of Joint Families Theorem U.
4. **General type [exact mod p; conditional on one audit point].** For $6\le n\le11$ and $r_0=1,2,3$ these forms already give a generically
   finite canonical map. So $K$ is big, and the open-step varieties $X^{\rm pr}_{r_0,n-2-r_0}$ are **of general type**, provided the
   $G$-quotient has canonical singularities. That is the audit point of Joint Variety Lemma 4.1, now load-bearing.
5. **Consequences, in that range and under that proviso:**
   - Joint Variety Theorem C at $k=n-5$, the projective open step that the LP could not certify for $9\le n\le20$, holds for $9\le n\le11$.
   - Lead (RU) is settled negatively at the open step for $r_0=1,2$, $9\le n\le11$: no covering family of rational or genus-one curves.
     RU Families' (BP) is then not needed for those $n$.
   - For all $n$, two clean statements remain: circuits exist for all $n$ (combinatorics), and the canonical map is generically finite for
     all $n$ (§5).

The wall is unchanged and no root is acquired. These are statements about families.

---

## 0. Relevance gate

**Uniform statement.** The convergence point named in [BP Horizontal](Wall-BP-Horizontal.md) §7: canonical forms on the helper variety beyond
products of linear forms. They bear on three wall-map nodes: Joint Variety Theorem C at $k=n-5$ (general type of the open step),
lead (RU) at $r_0\le2$, and (BP).

**Outcomes.**
- If $h^0(K)>0$ at the open step for all $n$, the RU varieties are not uniruled. That settles (RU) for rational families with no
  gonality window.
- If $K$ is big, all of Theorem C at $k=n-5$, (RU) and the genus-one case follow.
- If $h^0(K)=0$ in small cases, the LP's failure is real and the family node needs other tools.

**Computation.** A heuristic test under AGENTS §5.2(a): the heuristic "polynomial test divisors cannot pay" of Joint Variety §6. Time box
one hour; about 40 minutes used.

**Prior work read.** Joint Variety §§1–6 and `scripts/WALL_joint_variety.py` (LP families, the unbranched rule); Joint Families Lemma 1,
Theorem U; RU Families; BP Horizontal. No prior note decomposes canonical forms by characters or uses alternating sums.

## 1. Lemma P: canonical forms are polynomials, decomposed by characters [proof-review]

Let $G\subseteq N_h\rtimes S_k$ act on $X=X_{n,m}\subset\mathbb P^{nm-1}$, with $\widetilde X$ the Kummer resolution of Joint Variety §2, which has canonical singularities.
1. $X$ is a normal complete intersection, so it is projectively normal. Its smooth locus contains the complement of the arrangement, and
   $\omega_X=\mathcal O_X(d)$. A holomorphic top form on $\widetilde X$ restricts to a section of $\omega_X$ on the smooth locus, hence it is $\omega\cdot P$ with $P$ a
   polynomial of degree $d$, where $\omega$ is the residue form.
2. The cone's coordinate ring is free over ${\rm Sym}(V^*)$ with basis the squarefree monomials $w^S$ (since $w_{ij}^2=Y_i+z_j$). So
   $P=\sum_Sw^SQ_S$ uniquely, with $|S|\equiv d\pmod2$ and $\deg Q_S=(d-|S|)/2$.
3. The Kummer group preserves every $\widetilde E_F$. The components $w^SQ_S$ are eigenvectors with distinct characters (for $d<nm/2$ no $S$ and its
   complement both occur). So ${\rm ord}_{\widetilde E_F}P=\min_S{\rm ord}(w^SQ_S)$, and ${\rm ord}(w^SQ_S)=|S\cap A\times B|+2\,{\rm mult}_{L_F}Q_S$.
4. By Joint Variety (2.1) and B$^{\rm proj}$, $\omega P$ is holomorphic on $\widetilde X$ iff ${\rm ord}_{\widetilde E_F}P\ge{\rm req}(F)$ for all flats. Here
   ${\rm req}=(a-2)(b-2)-1$, or $(a-2)(b-2)$ for the unbranched flats of $X/N_h$ ($A=[n]$, and $B$ avoids or contains all rational columns).
5. **Signs.** A helper sign $c_j$ multiplies the ambient volume form by $(-1)^n$ and fixes the quadrics. A helper transposition multiplies it
   by $(-1)^n$ and permutes $n-1$ of the generating quadrics. So $c_j^*\omega=(-1)^n\omega$ and $\tau^*\omega=-\omega$. Invariant forms are $\omega P$
   with $c_j$ acting on $P$ by $(-1)^n$ and $S_k$ by the sign character.

   Every invariant holomorphic form descends holomorphically across the reflection divisors $R^\pm$ (locally $x_1g(x_1^2)\,dx_1=\tfrac12g\,dy$).
   Across the other quotient singularities it descends if they are canonical (Reid–Tai). That is the audit point of Joint Variety Lemma 4.1.

So $h^0(K_{\widetilde{X/G}})=\dim\big(\bigoplus_SH_S\big)^{G,\chi}$, where $H_S$ is the space of $Q$ of degree $(d-|S|)/2$ on $\mathbb P(V)$ vanishing to order
$\lceil({\rm req}(F)-|S\cap A\times B|)/2\rceil$ along every $L_F$. This is finite linear algebra.

**Why the LP missed them.** The LP of Joint Variety uses $\mathbb Q$-divisors that are nonnegative combinations of fixed products (columns of
$w$'s, differences, Vandermondes). These are averaged over the symmetry group, so they **multiply**. An alternating sum
$\sum{\rm sgn}(\pi)w^{\pi S}$ is not a product. It vanishes on $R^+$ by antisymmetry, without paying a Vandermonde factor of degree
$\binom k2$.

## 2. Exact counts in small cases [exact mod p]

`scripts/WALL_canonical_forms.py` computes $h^0(K)$ by Lemma P: orbit representatives of $S$ under $S_n\times S_{r_0}\times S_k$, mod-$p$ ranks of
the multiplicity conditions, and the stabiliser sign condition.

| variety | $h^0(K)$ | expected |
|---|---|---|
| $X_{6,3}$, $X_{8,3}$, $X_{5,3}$ | 2, 3, 0 | $\lambda^*\mathcal O((n-4)/2)$ (Joint Families Lemma 1); 0 for odd $n$ |
| $X_{4,2}$, $X_{5,2}$ | 0, 0 | rational |
| $X^{\rm pr}_{3,2}$, $X^{\rm pr}_{3,3}$ at $n=4$ | 0, 0 | uniruled (Theorem U, $k\ge g(D_Y)+1=2$) |
| same with the wrong sign convention | 62, 0 | the control discriminates |
| $X_{4,4}$, $X_{5,4}$ | 72, 1222 | general type (Theorem B) |
| $X^{\rm pr}_{3,2}$, $n=5$ (LP window) | 10650 | LP: no certificate |
| $X^{\rm pr}_{2,2}$, $n=6$ (RU open step) | 1215 | open |
| $X^{\rm pr}_{1,3}$, $n=6$ (RU open step) | 195 | open |
| $X^{\rm pr}_{2,1}$, $n=5$ | 0 | open |

Many of the forms found have $Q_S$ constant, i.e. they are alternating monomials. §3 explains them.

## 3. Theorem R: alternating monomials and rigidity circuits [proof-review]

Take $Q_S=1$, so $|S|=d$, and let $G=S^c$, a bipartite graph on rows $\cup$ columns with $nm-d=2(n+m)-2$ edges.

**Theorem R.** The form $\omega\sum_{\pi\in S_k}{\rm sgn}(\pi)w^{\pi S}$ is a nonzero holomorphic $G$-invariant form on $\widetilde X$ iff:
- **(R1)** $G$ is a rigidity circuit: every proper induced subgraph on $W$ has $\le2|W|-3$ edges;
- **(R2)** every helper column has even degree $\ge4$; if $r_0=1$ the rational column has degree $\ge4$; if $r_0\ge2$ the rational columns have degree $\ge3$;
- **(R3)** no odd permutation of the helper columns maps $S$ to itself.

*Proof.*
1. **Holomorphy.** By Lemma P it is ${\rm ord}=|S\cap A\times B|\ge{\rm req}(A,B)$ for all flats. Write $W=A\cup B$. Then
   $|S\cap A\times B|=ab-e_G(W)$, and ${\rm req}\le ab-e_G(W)$ reads $e_G(W)\le2|W|-3$ for branched flats and $\le2|W|-4$ for unbranched ones.
2. **Which flats.** Flats with ${\rm req}\le0$ ($a\le2$, $b\le2$, or $a=b=3$ branched) impose nothing. Those vertex sets satisfy the count
   automatically: $K_{2,b}$ has $2b\le2(b+2)-3$ edges and $K_{3,3}$ has $9$. So the branched conditions say exactly that every proper
   induced subgraph is $(2,3)$-sparse. With $2|V|-2$ edges in total, this is (R1). (Induced subgraphs suffice, because sparsity of all
   edge subsets follows from sparsity of induced ones.)
3. **Unbranched flats.** These are $W=$ all rows $\cup B$, with complement a column set $C$. Columns are pairwise non-adjacent, so
   $e_G(W)=|E|-\sum_{j\in C}\deg j$. The condition becomes $\sum_{j\in C}\deg j\ge2|C|+2$ for $C\subseteq$ helpers or $C\supseteq$ rational columns.
   With helper degrees $\ge4$ this holds for every $C\subseteq$ helpers. For $C\supseteq$ rationals it holds as soon as the rational degrees satisfy (R2).
   Conversely, $C=\{j\}$ forces $\deg j\ge4$ for a helper.
4. **Invariance.** $c_j$ acts on $w^S$ by $(-1)^{|S\cap{\rm col}\,j|}=(-1)^{n-\deg j}$, which must equal $(-1)^n$: degree even. The alternating sum
   is $S_k$-anti-invariant by construction. It is nonzero iff no odd permutation fixes $S$, since the monomials $w^{\pi S}$ are distinct basis
   elements up to the stabiliser. $\square$

So **the canonical-form question at the open step is a question in planar rigidity theory**: bipartite Laman circuits with prescribed degree
parity.

**Existence** (`scripts/WALL_circuit_forms.py`, pebble game; [exact]). Random graphs with degrees rational $3$, helpers $4$, the slack
distributed, rows $\ge3$: for every $6\le n\le30$ and $r_0\in\{1,2,3\}$ a graph satisfying (R1)–(R3) is found, usually on the first draw.
(R3) is certified by pairwise distinct helper neighbourhoods. The criterion agrees with the flat-by-flat test
(`scripts/WALL_monomial_forms.py`) on all 176 sampled graphs with $6\le n\le9$.

## 4. The canonical map is generically finite at the open step [exact mod p]

`scripts/WALL_canonical_map_rank_modp.py` takes $n+m+4$ circuit forms. It picks an $\mathbb F_p$-point of $X$, $p=10^9+7$: $Y_i=s_i^2$, and each $z_j$
chosen so that every $s_i^2+z_j$ is a square. It computes the gradients of the forms exactly ($\partial w_{ij}=1/2w_{ij}$). By the Euler
relation, full column rank $n+m-1$ means the map has rank $n+m-2=\dim X$.

Result: **FULL for all $6\le n\le11$ and $r_0=1,2,3$** (output `WALL_canonical_map_rank_modp.out`). A nonvanishing minor at an
$\mathbb F_p$-point is nonzero in characteristic 0. So the subsystem spanned by these forms gives a generically finite rational map, and $K$ is big on
$\widetilde X$ restricted to invariant forms. With canonical singularities of the quotient:

> **Corollary G.** For $6\le n\le11$ and $r_0=1,2,3$, $X^{\rm pr}_{r_0,n-2-r_0}$ is of general type, hence so is $X^{\rm ho}_{r_0,n-2-r_0}$ (a finite cover).

(The floating-point version, `WALL_canonical_map_rank.out`, agrees.)

## 5. What this changes, and what is left for all $n$

- **Joint Variety §6 break point.** It said that a divisor of small degree per helper pair "would have to be a relative theta-type
  divisor, not a polynomial in $w$". That is corrected. All canonical forms are polynomials (Lemma P). The missing ones are
  **alternating sums**, which the product LP cannot represent. Theorem C at $k=n-5$ holds for $9\le n\le19$ (projective), under the proviso (§7 extends the range from 11 to 19).
- **Lead (RU)** at the open step, $r_0=1,2$, $9\le n\le19$: varieties of general type carry no covering family of curves of genus $\le1$. So
  (RU) is settled negatively there, under the proviso. Theorem H and (BP) are superseded for these $n$.
- **(BP)** for all $n$ would follow from the all-$n$ statements below (via RU). The covering-gonality form is not needed.
- **Uniform statements still open** (each is a clean target):
  - **(C1)** *Settled 2026-12-31:* proved for every $n\ge6$ and $r_0=1,2,3$ by the D-move (§6, Theorem C1) [proof-review; base cases exact].
  - **(C2)** For every $n$ the circuit forms give a generically finite map. *$r_0=3$ settled 2026-12-31* for every $n\ge6$ by induction on the divisor $\{w_{vu}=0\}$ ([C2 Induction](Wall-C2-Induction.md)) [proof-review; base exact mod p]. $r_0=1,2$: verified to $n=19$ (§7), open beyond; break point in C2 Induction §5.
- *Update 2026-12-31:* [Canonical Quotient](Wall-Canonical-Quotient.md) shows Corollary G needs no singularity hypothesis (Theorem A there) and proves Lemma 4.1 (Theorem B). The audit-dependency paragraph below is superseded.
- **Audit dependency (earliest step whose failure invalidates the chain):** canonical singularities of $\widetilde X/G$ over the exceptional
  locus (Joint Variety Lemma 4.1 audit point). Without it Theorem R still gives invariant forms on $\widetilde X$, but descent to the quotient's
  resolution may acquire poles. The discrepancy formula (2.1) is [proof-review] and is confirmed by all controls in §2.

The scope is families, as before. Sporadic points and the arithmetic node (B-ar) are untouched, and the wall status is unchanged.

## 6. (C1) holds for every $n\ge6$: the D-move [proof-review; base cases exact]

*Added 2026-12-31 (Claude Opus 5.5).* The near-regularity remark that used to stand here (column degree sum $4n-6$, slack $2+r_0$, so
almost every helper has degree 4; 2-sum chains cannot reach $n-m=2$) is why the induction must add a row and a column together.

**The D-move.** Let $G$ satisfy (R1)–(R3) on $n$ rows and $m=n-2$ columns. Pick a column $y_1$, three distinct rows
$x_1,x_2,x_3\in N(y_1)$, and a column $y_2\ne y_1$ adjacent to $x_2$. Form $G'$ by deleting $x_1y_1$ and $x_2y_2$, adding a new row $v$
with $N(v)=\{y_1,y_2,u\}$ and a new helper column $u$ with $N(u)=\{v,x_1,x_2,x_3\}$.

The choices always exist: in a rigidity circuit every vertex has degree $\ge3$.

**Lemma D.** $G'$ satisfies (R1)–(R3) on $n+1$ rows and $n-1$ columns, with the same $r_0$.

*Proof.*
1. *Counts and bipartiteness.* $|V'|=|V|+2$ and $|E'|=|E|+4$, so $|E'|=2|V'|-2$. The new edges $vy_1,vy_2,vu,ux_i$ all join a row to a column.
2. *Degrees.* $y_1$ loses $x_1$ and gains $v$; $y_2$ loses $x_2$ and gains $v$; $x_1,x_2$ each lose one edge and gain $u$; $x_3$ gains one.
   So every old column keeps its degree, and the new helper $u$ has degree 4. Thus (R2) holds.
3. *Distinct helper neighbourhoods* (hence (R3), since the alternation permutes columns and fixes rows). Old columns other than
   $y_1,y_2$ do not contain $v$. $N'(y_1)\ni x_2$ but $\not\ni x_1$, $N'(y_2)\not\ni x_2$, and $N(u)\ni x_1,x_2$. So all of
   $u,y_1,y_2$ and the unchanged columns have pairwise distinct neighbourhoods.
4. *Sparsity.* Let $W\subsetneq V'$ with $|W|\ge2$, $W_0=W\cap V$, and write $i(\cdot)$, $i'(\cdot)$ for induced edge counts in $G$, $G'$.
   Let $\delta\in\{0,1,2\}$ count the deleted edges $x_1y_1,x_2y_2$ inside $W_0$. We show $i'(W)\le2|W|-3$.
   - *$u,v\notin W$.* $i'(W)\le i(W_0)$. This is $\le2|W|-3$ if $W_0\ne V$. If $W_0=V$ it equals $|E|-2=2|V|-4$.
   - *$v\in W$, $u\notin W$.* $i'(W)=i(W_0)-\delta+|W_0\cap\{y_1,y_2\}|$. If $W_0=V$ this is $2|V|-2=2|W|-4$. Otherwise it is
     $\le2|W_0|-3+2=2|W|-3$. The case $|W_0|\le1$ is trivial.
   - *$u\in W$, $v\notin W$.* $i'(W)=i(W_0)-\delta+t$ with $t=|W_0\cap\{x_1,x_2,x_3\}|$. If $W_0=V$ this is $2|V|-1=2|W|-3$. Let
     $W_0\ne V$. If $t\le2$, argue as in the previous case. If $t=3$ and $y_1\in W_0$, then $\delta\ge1$, so $i'(W)\le2|W_0|-3-1+3=2|W|-3$. If $t=3$ and
     $y_1\notin W_0$, then $y_1$ has the three neighbours $x_1,x_2,x_3$ in $W_0$, so $i(W_0)\le i(W_0+y_1)-3$. If $W_0+y_1\ne V$ this gives
     $i(W_0)\le2|W_0|-4$ and $i'(W)\le2|W|-3$. If $W_0+y_1=V$ then $\delta=1$ and $i'(W)=|E|-\deg y_1-1+3\le2|V|-3=2|W|-3$ by
     $\deg y_1\ge3$.
   - *$u,v\in W$.* $W_0\ne V$ since $W\ne V'$. Then $i'(W)=i(W_0)-\delta+a+b+1$ with $a=|W_0\cap\{y_1,y_2\}|$ and $b=|W_0\cap\{x_1,x_2,x_3\}|$.
     For $|W_0|\le1$ one checks $i'(W)\le|W|$ directly ($N(u)$ and $N(v)\setminus\{u\}$ are disjoint). Otherwise $i(W_0)\le2|W_0|-3$, and it suffices
     that $c:=a+b-\delta\le3$. This holds whenever $a+b\le3$. If $a+b=5$ then $\delta=2$. If $a+b=4$, the missing vertex leaves at least one
     of $x_1y_1,x_2y_2$ inside $W_0$ (it is $x_3$, or it kills at most one of the two edges). So $c\le3$ in all cases.

   So $G'$ has $2|V'|-2$ edges and every proper induced subgraph is $(2,3)$-sparse, i.e. $G'$ is a circuit (R1). $\square$

**Theorem C1.** For every $n\ge6$ and $r_0\in\{1,2,3\}$ there is a graph satisfying (R1)–(R3) on $n$ rows and $n-2$ columns. Hence
$X^{\rm pr}_{r_0,n-2-r_0}$ carries a nonzero invariant canonical form (Theorem R), for every $n\ge6$.

*Proof.* The base case at $n=6$ for each $r_0$ is an explicit graph checked by the pebble game (`scripts/WALL_circuit_induction.out`
prints the three graphs) [exact]. Apply Lemma D repeatedly. [proof-review]

*Check.* `scripts/WALL_circuit_induction.py` applies random D-moves from those seeds and re-verifies (R1)–(R3) exactly at every step:
all pass for $6\le n\le40$, $r_0=1,2,3$ [exact].

Remarks. D is a 1-extension followed by an edge exchange. It is not a standard Henneberg move, which is why the sparsity check is done by
hand. The scope is (C1) only: one nonzero form gives $p_g\ge1$, not general type. Generic finiteness is (C2), §7.

## 7. (C2): the determinant form, checks to larger $n$, and the break point

**Determinant identity** [exact, by expansion]. Let $R_a$ be the set of rows of $S$ in helper column $a$. Then
$$\sum_{\pi\in S_k}{\rm sgn}(\pi)\,w^{\pi S}=\pm\,w^{S\cap{\rm rat}}\cdot\det\Big[\prod_{i\in R_a}w_{i,h_l}\Big]_{a,l=1}^{k}.$$
So each circuit form is a rational-column monomial times a $k\times k$ determinant of column products. This makes the forms computable in
$O(k^3)$ instead of $O(k!)$. `scripts/WALL_canonical_map_rank_det.py` uses it, with the same $\mathbb F_p$-point test as §4, on circuits
produced by D-moves and by random sampling. It agrees with the $k!$-version on 36/36 gradient vectors ($6\le n\le8$).

Result (`scripts/WALL_canonical_map_rank_det.out`) [exact mod p]: **full rank for every $6\le n\le19$, $r_0=1,2,3$**. By the argument of §4 this extends Corollary G to that range, under the same proviso.

**Attempts at a uniform proof, and where they break.**
1. *Fibrations (Kodaira dimension).* Forgetting a row, $X_{n+1,m}/G\to X_{n,m}/G$, is $G$-equivariant. Its general fibre is the curve
   $\{w_j^2=t+z_j\}$ of genus $2^{m-2}(m-4)+1\ge2$ for $m\ge5$. By Viehweg's additivity over a base of general type, general type of
   $X^{\rm pr}_{r_0,k}$ at $n_0$ rows gives it at every $n\ge n_0$ rows with the same $(r_0,k)$ [proof-review, citing Viehweg 1983]. But
   the open step adds a helper column with each row, and forgetting a helper column is not $G$-equivariant ($S_k$ moves it). The other
   equivariant fibrations (onto the rational-column variety $X_{n,r_0}$, fibre ${\rm Sym}^k$ of a curve; onto the $z$-line, fibre a product of
   curves) have bases that are not of general type ($X_{n,r_0}$ is rational for $r_0\le2$ and has $\kappa\le1$ for $r_0=3$, an elliptic
   fibration). The variation form $C^+_{n,m}$ needs $\kappa(\text{base})\ge0$. **Break:** no equivariant fibration crosses the diagonal $m=n-2$.
2. *Separation of scales.* Send the helper parameters to infinity at distinct rates, $z_{h_l}=s_l^{-1}$ with $v(s_1)\gg\dots\gg v(s_k)$, and use
   the standard fact that algebraically independent initial forms (for any valuation) lift to algebraically independent functions.
   The leading term of a column product is $s^{-|R|/2}$, blind to which rows. If helper degrees were pairwise distinct, the leading terms
   would be monomials and the argument would reduce to the rational columns. But the degree count forces almost every helper to degree 4, so
   equal-size blocks occur. Inside a block the leading part of the determinant is a Wronskian-type determinant
   $\det[c_p(R_a)]_{a,\,p<b}$ of Taylor coefficients of $\prod_{i\in R_a}(1+Y_is)^{1/2}$, with block size $b\approx n$.
   **Break (named missing lemma W; superseded at $r_0=3$ by [C2 Induction](Wall-C2-Induction.md), which avoids it):** these block Wronskians, together with the rational-column monomials, must generate a field of
   transcendence degree $n+m-2$ over the residue field. Not proved. A proof of (W) would prove (C2) for all $n$ and, with the proviso,
   Theorem C and (RU) at $r_0\le2$ for all $n$.

## 8. Scripts

| script | output | tag |
|---|---|---|
| `scripts/WALL_canonical_forms.py` | `WALL_canonical_forms.out` (§2 table) | [exact mod p] |
| `scripts/WALL_monomial_forms.py` | flat-by-flat test of $Q_S=1$ forms | [exact] |
| `scripts/WALL_circuit_forms.py` | `WALL_circuit_forms.out`: existence for $6\le n\le30$, cross-check | [exact] |
| `scripts/WALL_canonical_map_rank_modp.py` | `WALL_canonical_map_rank_modp.out` | [exact mod p] |
| `scripts/WALL_circuit_induction.py` | `WALL_circuit_induction.out`: D-move chains, $6\le n\le40$ | [exact] |
| `scripts/WALL_canonical_map_rank_det.py` | `WALL_canonical_map_rank_det.out`: determinant form, $6\le n\le19$ | [exact mod p] |
| `scripts/WALL_canonical_map_rank.py` | `WALL_canonical_map_rank.out` | [numerical] |

## References

- G. Laman, *On graphs and rigidity of plane skeletal structures*, J. Eng. Math. 4 (1970); D. Jacobs, B. Hendrickson, *An algorithm for two-dimensional rigidity percolation: the pebble game*, J. Comput. Phys. 137 (1997).
- A. Berg, T. Jordán, *A proof of Connelly's conjecture on 3-connected circuits of the rigidity matroid*, JCTB 88 (2003) (1-extensions, 2-sums).
- E. Viehweg, *Weak positivity and the additivity of the Kodaira dimension for certain fibre spaces*, Adv. Stud. Pure Math. 1 (1983) (additivity over a base of general type).
- M. Reid, *Young person's guide to canonical singularities* (Reid–Tai criterion).
- Repo: [Joint Variety](Wall-Joint-Variety.md), [Joint Families](Wall-Joint-Families.md), [RU Families](Wall-RU-Families.md), [BP Horizontal](Wall-BP-Horizontal.md).
