# Wall-Isaacs: four real embeddings force a decisive step (and CRT₅ is decisive-hard)

2026-12-18, Claude Code (Opus 5.5). This note follows `Wall-Complex.md` §6.1: "$\mathrm{CRT}_5$ over a generic real base,
attempted directly". It is a write-first session. The proofs are on paper, and one exact finite-group check backs them
(`scripts/WALL_isaacs_fixedpoints.py`, output in `scripts/WALL_isaacs_fixedpoints_out.txt`). Each statement carries its own tag.

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* `Wall-Complex.md` Remark 4.2 says that for $\mathrm{CRT}_5$ the Isaacs reduction "has nothing to
  work with". It concludes that an obstruction must see the composite "Bring, then descend" and not a single step. So CRT
  was entered on the map as the one node whose first case has neither an RD nor an Isaacs-type obstruction. The question here
  is whether Isaacs-type (decisive-curve) reasoning applies to targets that are **not** totally real. It is a statement
  about every real target, every real base and every tower.
- (ii) *Outcomes.*
  - If it applies to $\mathrm{CRT}_5$, the real-descent half has the same break point as the totally real quintic
    (decisive points). The hope that CRT is structurally easier is gone, and Remark 4.2 is corrected.
  - If it does not apply, Remark 4.2 stands and CRT keeps its status.
- **Outcome: it applies.** Theorem I replaces "totally real" with a count of fixed points of complex conjugation. It
  covers every real target. For $\mathrm{CRT}_5$ the count is 5 (Lemma 2), so every construction must pass through an
  imprimitive trinomial step of degree $\ge50$ (Cor. 3).

---

## 0. Setup

- $E\subset\mathbb R$ is a field, $\theta\in\mathbb R$ is algebraic over $E$, $N\subset\mathbb C$ is the Galois closure of
  $E(\theta)/E$, and $G=\mathrm{Gal}(N/E)$.
- $N$ is stable under complex conjugation, because $N/E$ is normal and $E\subset\mathbb R$. Let $c\in G$ be the
  restriction of complex conjugation. Then $c=1$ iff $N\subset\mathbb R$.
- $G^\infty$ is the solvable residual of $G$, i.e. the last term of the derived series. Put $G^*=G^\infty\langle c\rangle$.
- **Fixed-point count.** For $c\in K\le H$, let $\mathrm{fix}_c(H/K)$ be the number of cosets $hK$ with $c\,hK=hK$. If
  $K=\mathrm{Gal}(N/E')$, this is the number of real embeddings of $E'$ over $E$, since every embedding lands in $N$. As a
  formula, $\mathrm{fix}_c(H/K)=|C_H(c)|\,|c^H\cap K|/|K|$.
- **Definition.** $(G,c)$ is **$k$-real** if every subgroup $K$ with $c\in K\le G^*$ and $K\not\supseteq G^\infty$ has
  $\mathrm{fix}_c(G^*/K)\ge k$.
- Let $m(\theta/E)$ be the largest $k$ for which $(G,c)$ is $k$-real. In words: every real subfield of $N$ that is not
  inside the solvable part has at least $m$ real embeddings.

A **real $\mathcal T_M$-tower** over $E$ is a chain $E=E_0\subset E_1\subset\dots\subset E_m\subset\mathbb R$ with
$E_{j+1}=E_j(t_j)$. Here $t_j$ is a real root of one of:
- (T) a trinomial $x^n+ax+b$ over $E_j$, possibly reducible;
- (S) a polynomial over $E_j$ with solvable Galois group (the $L$-steps).

For $M_8$, add (O): any polynomial of degree $\le8$. $\mathcal T_M(E)$ is the union of all such towers (`Wall-Arith.md` §0).

---

## 1. Theorem I (fixed-point Isaacs criterion) `[proof-review]`

**Theorem I.** Suppose $(G,c)$ is 4-real, $G^\infty$ does not fix $\theta$, and $\theta\in E_m$ for a real
$\mathcal T_M$-tower. Then some step $E_j\subset E_{j+1}=E_j(t)$ is a trinomial step with the following properties. Let $g$
be the minimal polynomial of $t$ over $E_j$, which divides a trinomial.
1. $E':=E_{j+1}\cap NE_j$ satisfies $E_j\subsetneq E'\subsetneq E_{j+1}$. So the Galois action on the roots of $g$ is
   imprimitive, with $q=[E':E_j]$ blocks of size $r=[E_{j+1}:E']\ge2$.
2. At least 4 blocks are $c$-stable. More precisely, $\#\{c\text{-stable blocks}\}\ge m(\theta/E)$.
3. $r$ is even. Exactly one block contains real roots, namely two (one of them is $t$). All other blocks contain none.
4. $\deg g=qr\ge2q\ge2\,q_{\min}$, where $q_{\min}$ is the least index $[G^*:K]$ over the $K$ in the definition.

So $x^n+ax+b=h(x)\,N_{E'/E_j}(g_0(x))$ for some monic $g_0\in E'[x]$ of degree $r$, with a real root in the norm factor.
This is exactly the labelled-block (decisive) form `decisive-curves.md` (2.1), now for an arbitrary real target.

For $M_8$: if also $q_{\min}>8$, steps (O) never make nonsolvable progress, and the conclusion holds for real
$\mathcal T_{M_8}$-towers.

*Proof.*
- **Notation.** Put $G_j=\mathrm{Gal}(NE_j/E_j)$. Restriction to $N$ embeds $G_j$ into $G$, and we identify $G_j$ with
  its image. $NE_j$ is conjugation-stable and $E_j\subset\mathbb R$, so $c\in G_j$ for every $j$.
- **The groups along the tower.** $NE_j/E_j$ is Galois. So $NE_{j+1}=NE_j\cdot E_{j+1}$, and restriction gives
  $G_{j+1}\cong\mathrm{Gal}(NE_j/E')$, a subgroup $K\le G_j$ that contains $c$.
- **A first drop.** $G_0=G\supseteq G^\infty$. Also $\theta\in E_m$ gives $G_m\subseteq\mathrm{Stab}_G(\theta)\not\supseteq G^\infty$.
  Let $j$ be the first index with $G_{j+1}\not\supseteq G^\infty$. Then $G^\infty\le G_j$, so $G^*\le G_j$.
- **Step (S) is impossible at $j$.** The Galois closure of $E'/E_j$ lies inside $NE_j$, and also inside the splitting field
  of the step polynomial, which is normal over $E_j$ and contains $E_{j+1}$. So its group is solvable, and the core of $K$
  in $G_j$ has solvable quotient. That core therefore contains $G_j^\infty\supseteq(G^\infty)^\infty=G^\infty$, since
  $G^\infty$ is perfect. So $K\supseteq G^\infty$, a contradiction.
- **Step (O) is impossible at $j$.** Here $[G_j:K]=[E':E_j]\le8<q_{\min}\le[G^*:K\cap G^*]\le[G_j:K]$, a contradiction.
- **So the step is (T).** Now $K\ne G_j$, so $E'\ne E_j$.
- **The fixed-point bound.** The map $G^*/(K\cap G^*)\to G_j/K$ is injective and commutes with left multiplication by $c$.
  Also $c\in K\cap G^*$ and $K\cap G^*\not\supseteq G^\infty$. So
  $$\#\{\text{real embeddings of }E'/E_j\}=\mathrm{fix}_c(G_j/K)\ \ge\ \mathrm{fix}_c(G^*/(K\cap G^*))\ \ge\ m(\theta/E)\ \ge4.$$
- **$E'\ne E_{j+1}$.** Otherwise every conjugate of $t$ would lie in $NE_j$, and $g$ would have at least 4 real roots. But
  $g$ divides a real trinomial, which has at most 3 real roots (Descartes). This proves (1).
- **(2).** The blocks are the fibres of the roots of $g$ over the embeddings of $E'$. A block is $c$-stable iff its
  embedding is real.
- **(3).** A real root is $c$-fixed, so it lies in a $c$-stable block. A $c$-stable block holds its real roots together with
  pairs of conjugate nonreal roots.
  - If $r$ is odd, each of the $\ge4$ stable blocks holds an odd number of real roots, which is at least 1. That gives
    $\ge4$ real roots, a contradiction.
  - So $r$ is even, and each stable block holds an even number of real roots. The block of $t$ holds at least 1, hence at
    least 2. The total is at most 3, so it is exactly 2, all in one block.
- **(4).** $q=[G_j:K]\ge[G^*:K\cap G^*]\ge q_{\min}$. $\square$

**Scope.**
- It holds over **every** real base $E$: number fields, $\mathbb R_{\rm alg}(c^0)$, function fields of any real curve.
- It is unconditional. It is a theorem about every tower, not about a restricted class.
- What it does **not** do is rule out the decisive step. The step exists iff the tower field $E_j$ has a
  *sign-admissible point* on the corresponding labelled-block curve. That is (N1-key) / `decisive-curves.md` again.

**Relation to known results.**
- For $c=1$ (totally real $\theta$), $\mathrm{fix}=$ index. "4-real" just says that $G$ is nonsolvable, because a subgroup of
  index $\le3$ contains $G^\infty$ (its core has quotient inside $S_3$).
- So for $c=1$, Theorem I is the "first change of group" theorem of `decisive-curves.md` (digest 07 §2.1), including
  "$r$ even, exactly one block with two real roots".
- The new part is the case $c\ne1$. Here "totally real" was the wrong hypothesis. What the argument uses is that every
  nonsolvable real subfield has **more real embeddings than a trinomial has real roots**.

---

## 2. The invariant $m$ on the first cases `[proof-review]` + `[exact]`

**Lemma 2 (complex trinomial data).** Let $n\ge5$, $h=x^n+ax+b$ with $a,b\in E(i)$, and $\theta=\operatorname{Re}z$ for a root
$z$ of $h$. Suppose $G^\infty=A_n\times A_n$, which is the generic case: the group of $h\bar h$ over $E$ is
$S_n\wr C_2$, with $c$ swapping the factors. Then $m(\theta/E)\ge5$ and $q_{\min}=n^2$. For $n=5$, $m=5$ exactly, attained by
$K=(A_4\times A_4)\rtimes\langle c\rangle$, of index 25.

*Proof.*
- **Shape of $K$.** $G^*=(A_n\times A_n)\rtimes\langle c\rangle$. A subgroup $K\ni c$ equals $K_0\sqcup K_0c$, where
  $K_0=K\cap(A_n\times A_n)$ is $c$-stable.
- **The count.** $C_{G^*}(c)=\{(\sigma,\sigma)\}\times\langle c\rangle$ and $c^{G^*}=\{(\gamma,\gamma^{-1})c\}$. Hence
  $\mathrm{fix}(K)=|A_n|\,a(K_0)/|K_0|$, where $a(K_0)=\#\{\gamma:(\gamma,\gamma^{-1})\in K_0\}$.
- **Goursat.** $K_0=\{(x,y)\in H\times H:\ yN=\vartheta(xN)\}$, where $H$ is the common projection, $N\trianglelefteq H$ is the
  common kernel, and $\vartheta\in\mathrm{Aut}(H/N)$ satisfies $\vartheta^2=1$ ($c$-stability). Then $|K_0|=|H||N|$ and
  $a(K_0)=|N|\,b$, where $b=\#\{\bar g\in H/N:\vartheta(\bar g)=\bar g^{-1}\}\ge1$. So
  $$\mathrm{fix}(K)=[A_n:H]\cdot b,\qquad [G^*:K]=|A_n|^2/(|H||N|).$$
- **$H\ne A_n$.** Then $[A_n:H]\ge n\ge5$, and the index is $\ge[A_n:H]^2\ge n^2$. Equality holds for $H=N=A_{n-1}$, which
  gives $\mathrm{fix}=n$.
- **$H=A_n$.** $A_n$ is simple, so $N=1$ ($N=A_n$ gives $K=G^*$). Then $K_0$ is the graph of an automorphism $\vartheta$
  with $\vartheta^2=1$, the index is $|A_n|\ge n^2$, and $b=\#\{\gamma:(\vartheta\gamma)^2=1\}$ counts the elements of order
  $\le2$ in the coset $\vartheta A_n$ of $A_n\langle\vartheta\rangle$.
  - If $\vartheta=1$: $b=1+\#\{\text{involutions of }A_n\}\ge16$.
  - If $\vartheta\ne1$: the $A_n$-conjugates of $\vartheta$ are involutions in that coset. There are
    $[A_n:C_{A_n}(\vartheta)]\ge n\ge5$ of them, since the fixed group of a nontrivial automorphism is proper. $\square$

**Exact check** (`scripts/WALL_isaacs_fixedpoints.py`, part (1), pure Python, Goursat enumeration).
- There are 319 $c$-stable subgroups $K_0\le A_5\times A_5$.
- Over the proper ones, the minimum of $\mathrm{fix}$ is $5$ and the minimum index is $25$.
- The only pairs (index, fix) with fix $\le6$ or index $\le36$ are $(25,5)$, $(36,6)$ and $(75,5)$.
- The formula $\mathrm{fix}=[A_5:H]\,b$ holds on all 318. The direct coset count on 10 points agrees on 50 sampled $K$. `[exact]`

**Table: which first cases are 4-real** (`[exact]`, parts (2)–(4), brute force over all subgroups $K\ni c$ of $G^*$). The
controls pass: the enumeration recovers the 59 subgroups of $A_5$ and the 501 of $A_6$.

| target $\theta$ over $E$ | $G$, $c$ | $m$ | witness for $m\le3$ | Theorem I |
| --- | --- | --- | --- | --- |
| root of a totally real $S_5$ quintic | $S_5$, $1$ | $5$ | — | decisive step, $q\ge5$, $n\ge10$ (known) |
| root of a quintic with 1 real root | $S_5$, $(12)(34)$ | $1$ | $A_4$ (point stabilizer) | silent (Bring–Jerrard; in $M$) |
| root of a quintic with 3 real roots | $S_5$, $(12)$ | $2$ | order 6, orbits $2{+}3$ | silent (in $M$, `real-points.md`) |
| **$\operatorname{Re}z$, $z$ a root of a complex quintic trinomial ($\mathrm{CRT}_5$)** | $S_5\wr C_2$, swap | **5** | — | **decisive step, $q\ge25$, $n\ge50$** |
| $\operatorname{Re}z$, complex degree-$n$ trinomial ($\mathrm{CRT}_n$) | $S_n\wr C_2$ | $\ge5$ | — | decisive step, $q\ge n^2$, degree $\ge2n^2$ |
| root of a totally real $S_6$ sextic | $S_6$, $1$ | $6$ | — | decisive step |
| real root of a sextic with 4 real roots | $S_6$, $(12)$ | $2$ | order 24, orbits $2{+}4$ | silent |
| real root of a sextic with 2 real roots | $S_6$, $(12)(34)$ | $2$ | $A_5$ (point stabilizer) | silent |
| quadratic factor of a sextic with no real root (real-data $\mathrm{CRT}_6$) | $S_6$, $(12)(34)(56)$ | $2$ | order 24, transitive | silent |

"Silent" means that Theorem I does not force a decisive step. The group theory then allows a *primitive* Tschirnhaus step
onto a trinomial generator of the witness field. Whether that step has an $E_j$-point is the twisted-$\Gamma_q$ problem
(W3); Theorem I says nothing about it.

---

## 3. Consequences for the wall map

**Corollary 3 ($\mathrm{CRT}_5$ is decisive-hard, over every real base).** Let $F=\mathcal T_M(F)\subset\mathbb R$ and $h$ a
quintic trinomial over $F(i)$ with $G^\infty=A_5\times A_5$. Suppose $\operatorname{Re}z\in F$. Then some field
$E_j\subseteq F$ with $G_j\supseteq A_5\times A_5$ carries a trinomial
$$x^n+ax+b=h_0(x)\,N_{E'/E_j}(g_0(x)),\qquad [E':E_j]\ge25,\quad n\ge50,$$
with at least 5 $c$-stable blocks, one block with two real roots, and the others with none.
- In the cheapest case $q=25$, $E'=E_j(\operatorname{Re}z)$ itself: $K=(A_4\times A_4)\rtimes\langle c\rangle$ is the stabiliser of
  $\operatorname{Re}z$, and the 5 stable blocks are the 5 real conjugates $\operatorname{Re}z_k$.
- The 20 non-stable blocks are the nonreal $(z_j+\bar z_k)/2$, $j\ne k$.
- The converse holds for solvable $K$, as in `decisive-curves.md` (2.2). A sign-admissible point of this kind over a
  reachable $E_j$ puts $\operatorname{Re}z$ in $F$, after solvable steps.

The same holds for $M_8$, since $q_{\min}=25>8$. `[proof-review]`

**What changes.**

| Node | Before | After |
| --- | --- | --- |
| $\mathrm{CRT}$ (`Wall-Complex.md` Remark 4.2) | "the Isaacs reduction has nothing to work with"; an obstruction must see "Bring, then descend" | **corrected.** One step suffices: $\operatorname{Re}z$ has 5 real conjugates, more than the 3 real roots a trinomial can have, so the first nonsolvable step is decisive (Cor. 3). CRT$_5$ has **the same break point as the totally real quintic** (sign-admissible points on labelled-block curves, i.e. N1-key), and its curves are larger ($q\ge25$ vs $q\ge5$) |
| CRT "not RD-excluded" (`Wall-Complex.md` Prop. 3.2(4)) | the only node free of both RD and Isaacs obstructions | still not RD-excluded, but **Isaacs-structured**. The factorisation $W_\mathbb C\wedge\mathrm{CRT}$ does not isolate an easier real half: its first case is decisive-hard. The order-dependent difficulty of the wall is concentrated at decisive points in both of its first cases |
| Decisive-curve theorem (digest 07 §2.1) | totally real targets | **all real targets with $m\ge4$** (Theorem I). The invariant $m$ is computable from $(G,c)$ |
| Disproof side (`Wall-Complex.md` Cor. 4.1) | a disproof must refute $\mathrm{CRT}(M)$ (modulo $\mathbb Q^{\rm solv}$ PAC) | for $\mathrm{CRT}_5$ this means: no reachable field carries a sign-admissible point on any of the $q\ge25$ block curves. That is the same form as a disproof through totally real quintics |
| Bounded-degree towers | for totally real $S_m$: no trinomial step of degree $<2m$ makes progress | **no-go, unconditional, every real base:** a real tower whose trinomial steps all have degree $<2n^2$ never reaches $\operatorname{Re}z$ for generic complex degree-$n$ data. For $n=5$ the bound is 50. Steps of degree $\le8$ never help |

**What this does not do.** It proves no membership and no non-membership. It does not touch $W_\mathbb C$, which is
order-free: Theorem I is vacuous when $c$ is ignored. It does not decide N1-key.

**What the table suggests (not a theorem).** For $M$, the targets that Isaacs-type reasoning makes hard are exactly those
with $m\ge4$: totally real nonsolvable numbers, and real parts of roots of complex trinomials with independent factors.
Targets with $m\le3$ do not need a decisive step: sextics with 2 or 4 real roots, and real-data $\mathrm{CRT}_6$. Their
difficulty is purely arithmetic: an $E_j$-point on a twisted trinomial curve of large genus. So "$m\ge4$" is the order-sensitive part of
the wall, and "$m\le3$ but not yet reached" is the order-insensitive part. These do not line up with the factors
$W_\mathbb C$ and CRT, which are cut by a different invariant.

---

## 4. Next

1. **N1-key is now the common break point of both first cases** (the totally real quintic and $\mathrm{CRT}_5$). Any new
   function-field argument there should be run on $q=5$ first: it is the smallest curve, and Theorem I gives the same
   structure for $q=25$.
2. **An invariant monotone along towers that sees $m$.** Theorem I uses one quantity: the number of real roots of a
   trinomial is at most 3. The obstruction would be complete if some property of reachable fields $E_j$ forbade every
   sign-admissible block point with $\ge4$ stable blocks. That property must fail for number fields if the wall is true,
   because then every target is reachable. So it must be **base-specific** (`Wall-Arith.md` Thm 3). Over function fields,
   N1 asks whether such a property exists.
3. Do not enumerate block curves for particular $q$ or $n$. Do not search for points on them.

## Not checked / caveats

- Goursat's lemma, Descartes' rule (a real trinomial has $\le3$ real roots), and the coset description of the embeddings of
  $E'$ are standard; none was re-derived.
- The values of $m$ in the table are exact minima over all subgroups $K\ni c$ of $G^*$ (script output). For Theorem I only "$\ge4$ or $\le3$" matters.
- Lemma 2 needs $G^\infty=A_n\times A_n$. This holds over generic bases: over $\mathbb C(c,c')$ with $c,c'$ independent, the two
  root fields are linearly disjoint. For special data (e.g. $h$ a twist of a real trinomial) $G^\infty$ can be the diagonal
  $A_n$, and the target behaves like real data.
- Theorem I's (S)-step argument uses only that the Galois closure of the step is solvable, so it covers the $L$-steps.
  Toolkit engines of $P$ with many real roots (Chebyshev $T_n-a$ has $n$ real roots) are **not** covered: Theorem I is a
  statement about $M$ and $M_8$ only.
