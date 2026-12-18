# Wall-A5 — the radius node: compactness splits it into a real half and an arithmetic half

2026-12-18, Claude Code (Opus 5.5). Follows `Wall-L1.md` §8 item 1 and `PLAN-wall.md` §3 (node A5). Write-first
session: paper proofs only, and no computation was run, because none of the statements below has a per-instance test
that could change their status. Notation is that of `Wall-L1.md` §0. Tags are per statement.

**Relevance gate (AGENTS §5).**
- (i) Uniform statement: A5. That is, a lower bound for how far a real trinomial tower representing a given germ can
  be continued, for all Nash branches over $F(t)$. It is the break point of Level 1 (`Wall-L1.md` §5): **H**$(F)$ + A5
  $\Rightarrow$ wall.
- (ii) Possible outcomes: A5 proved (gives the wall, given **H**); A5 refuted (a no-go for L1); or A5 shown equivalent to
  something already on the map (the route merges into that node).
- **Outcome: the third.** By Theorem C, radius is automatic over real closed constants, given germ completeness over
  $\mathbb R$. Over $F$ it is *exactly* the problem of finding $F$-points on explicit semialgebraic "tower-data" sets
  $W_\sigma(y)$. That is a PRC-type problem for $F$, i.e. W3 made explicit. A5 has no real-topological content beyond
  the germ statement **H**$(\mathbb R)$.

---

## 1. The space of cuts

Let $F\subseteq\mathbb R_{\rm alg}$ be a subfield (for the wall: $F\in\{M,M_8\}$, or $F\supseteq L$ closed under real
trinomial roots). Let $J$ be an open interval and $[a,b]\subset J$ with $a,b\in F$.

- **Orderings of $F(t)$ in $[a,b]$.** $F$ is archimedean, so it has a unique ordering. The orderings of $F(t)$ correspond
  to the cuts of its real closure $\mathbb R_{\rm alg}$ (standard). The ones that lie in $[a,b]$ form the set
  $$C[a,b]=\{r^-,r^+ : r\in\mathbb R_{\rm alg}\cap[a,b]\}\cup\{t_0\in[a,b] : t_0\ \text{transcendental}\},$$
  minus $a^-$ and $b^+$. The points $r^\pm$ are the point orderings, kind (b) in `Wall-L1.md` §0. The $t_0$ are the
  archimedean orderings, kind (a). This covers algebraic $r\notin F$ too.
- **Topology.** $C[a,b]$ is linearly ordered, with $r^-<r^+$ adjacent. It is order-complete and has endpoints, so it is
  **compact** in the order topology. It is totally disconnected, since $\{c\le r^-\}$ is clopen for every algebraic $r$.
- **Interval sets.** For a real interval $(\alpha,\beta)$ with $\alpha,\beta$ algebraic, the set of cuts inside it is
  $\{\alpha^+\le c\le\beta^-\}=\{\alpha^-<c<\beta^+\}$. This set is open.

**The domain of a branch.** Let $y$ be a Nash function on $J$ (real-analytic, algebraic over $k(t)$, with $k\subseteq F$). Put
$$D_F(y)=\{\omega\in C[a,b] : \text{the germ of } y \text{ at } \omega \text{ lies in } T_\omega(F(t))\}.$$

**Lemma 1.** $D_F(y)$ is open in $C[a,b]$. `[proof-review]`

*Proof.* By `Wall-L1.md` §0, a germ in $T_\omega(F(t))$ is the last entry of a real tower valid on an interval $I$ whose cut
set contains $\omega$:
- for $\omega=r^+$, $I=(r,r+\delta)$;
- for $\omega=r^-$, $I=(r-\delta,r)$;
- for $\omega=t_0$, $I\ni t_0$, because branch points are algebraic.

Shrink $I$ so that its endpoints are algebraic. The cut set of $I$ is open and lies in $D_F(y)$, since the same tower
represents $y$ at every cut inside $I$. $\square$

**What H gives.** Let $\tau\in F\cap[a,b]$ with $y(\tau)$ a simple root of $f(\tau,\cdot)$.
- If $y(\tau)\in F$, the Taylor coefficients of $y$ at $\tau$ lie in $F$ (implicit function theorem). So **H**$(F)$ gives
  $\tau^\pm\in D_F(y)$.
- Conversely, $\tau^-\in D_F(y)$ implies $y(\tau)\in F$ (Lemma B), and then $\tau^+\in D_F(y)$ under **H**$(F)$.

So under **H**$(F)$, the "jump" $\tau^-\to\tau^+$ is automatic at $F$-points. This sharpens `Wall-L1.md` §5. The bootstrap
does not fail at $F$-points whose value is unknown: an $F$-point $s^*$ is reached only once $s^{*-}\in D_F(y)$, and then
its value is known. It fails at the cuts where **H**$(F)$ says nothing:
- the algebraic $r\notin F$;
- the transcendental $t_0$;
- limit cuts, i.e. a supremum of an increasing chain of $D$-intervals that is not itself in $D$.

---

## 2. Theorem C (compactness) `[proof-review]`

**Theorem C.** For $F$, $y$ and $[a,b]$ as above, the following are equivalent:
1. $D_F(y)=C[a,b]$;
2. there are **finitely many** real towers over $F(t)$, valid on open intervals $I_1,\dots,I_r$ and each with last entry
   $y$, whose cut sets cover $C[a,b]$. Equivalently, $\bigcup\overline{I_i}\supseteq[a,b]$, and every point of $[a,b]$ that
   lies in no $I_i$ is an endpoint of an $I_i$ on each side;
3. for some datum $\sigma$, the semialgebraic set $W_\sigma(y)\subseteq\mathbb R^{N_\sigma}$ defined below has a point in
   $F^{N_\sigma}$.

Here a datum $\sigma$ fixes:
- the number $r$ of towers;
- for each tower, its step degrees and the root index chosen at each step ("the $i_j$-th real root");
- degree bounds for the rational expressions $a_j,b_j\in\mathbb Q[\text{const}](t,y_1,\dots,y_{j-1})$.

$W_\sigma(y)$ is the set of constant vectors $c$ for which there are real endpoints $\alpha_i<\beta_i$ such that:
- the $i$-th tower $T_i(c)$ is valid on $(\alpha_i,\beta_i)$, i.e. the chosen real roots exist and vary continuously;
- $T_i(c)$ satisfies $f(t,y_m)=0$ there and agrees with $y$ at one point;
- the intervals cover $[a,b]$ in the sense of item 2.

*Proof.*
- **1⇒2.** By Lemma 1 the cut sets of the representing towers form an open cover of $C[a,b]$. $C[a,b]$ is compact, so a
  finite subcover exists.
- **2⇒1.** Immediate.
- **2⇔3.** All conditions are first-order in $(c,\alpha,\beta)$ over parameters defining the graph of $y$. That graph is a
  semialgebraic connected component, defined over the real closure of $k$. Projecting away $(\alpha,\beta)$ gives a
  semialgebraic $W_\sigma(y)$ (Tarski–Seidenberg). An $F$-point of $W_\sigma(y)$ is a finite family of towers over $F(t)$
  as in 2, and conversely. Agreement with $y$ on a whole interval follows from agreement at one point, by analyticity
  and because $f(t,y_m)=0$. $\square$

**Remarks.**
- The single-tower statement (Nash-T) of `Wall-L1.md` §5 is stronger than what the wall needs. Theorem A only asks that
  $t_K$ lie in the closure of *some* tower interval, so the finite-cover form 2 is the right notion of "radius". Gluing two
  real towers into one is not available, because a tower's intermediate entries become complex past a fold. The finite
  cover sidesteps this.
- Theorem C holds for any closure class whose towers are first-order definable with fixed shape. Examples are trinomial
  steps, degree-$\le8$ steps (for $M_8$), and radicals.

### 2.1 Corollary C1: germs give radius over real closed constants `[proof-review]`

**Corollary C1.** Suppose that for every real $\tau\in[a,b]$ the germs of $y$ at $\tau^\pm$ lie in $T_{\tau^\pm}(\mathbb R(t))$.
This is **H**$(\mathbb R)$ restricted to the germs of $y$, at *all* real points, transcendental ones included. Then
$W_\sigma(y)(\mathbb R_{\rm alg})\ne\varnothing$ for some $\sigma$, and $D_{\mathbb R_{\rm alg}}(y)=C[a,b]$.

*Proof.*
- Over $\mathbb R$ every ordering of $\mathbb R(t)$ in $[a,b]$ is a point ordering $\tau^\pm$, so the hypothesis says
  $D_\mathbb R(y)$ is everything.
- The cut space of $\mathbb R$ over $[a,b]$ (the double-arrow space) is compact. So Theorem C over $\mathbb R$ gives
  $W_\sigma(y)(\mathbb R)\ne\varnothing$.
- $W_\sigma(y)$ is defined over $\mathbb R_{\rm alg}$, so Tarski transfer gives a real algebraic point. $\square$

So **over a real closed field of constants, local germ completeness implies radius**, by compactness, with no further real
topology. The fold mechanics of `Wall-L1.md` §5 decide *which* $\sigma$ works. They do not decide *whether* one works.

The hypothesis is about germs at transcendental real points too. **H**$(\mathbb R_{\rm alg})$ at algebraic points is not
known to imply it. That is the converse left `[unchecked]` in `Wall-L1.md` §4.2: shapes may grow without bound with the
parameters, which blocks transfer.

### 2.2 Corollary C2: the arithmetic residue `[proof-review]`

**Corollary C2.** For $F\subseteq\mathbb R_{\rm alg}$, "radius for $y$ over $F$" holds, i.e. $D_F(y)=C[a,b]$, iff some
$W_\sigma(y)$ has an $F$-point. Under the hypothesis of C1 the sets $W_\sigma(y)$ are nonempty for suitable $\sigma$. So:

$$\textbf{A5 for } y \text{ over } F\iff \textbf{H}(\mathbb R)\text{-along-}[a,b]\ \text{(arithmetic-free)}\ \wedge\ W_\sigma(y)\cap F^{N}\ne\varnothing\ \text{for one such }\sigma.$$

Strictly, the left-to-right direction gives only the second conjunct (and nonemptiness of $W_\sigma(y)(\mathbb R)$). C1 shows
that the first conjunct is the natural way to supply nonemptiness.

The second conjunct is an instance of the wall. The wall for $F$, i.e. $F=\mathbb R_{\rm alg}$, gives
$W(\mathbb R_{\rm alg})\ne\varnothing\Rightarrow W(F)\ne\varnothing$ trivially. For $F\ne\mathbb R_{\rm alg}$ it asks for
$F$-points on a nonempty semialgebraic set defined over $k^{\rm rc}$, which is the kind of statement PRC$(F)$ supplies. This
is W3 (S89.4) made explicit: an L1 proof of the wall *is* a proof that the tower-data sets have $F$-points.

---

## 3. What an L1 proof is, after Theorems A, C and D `[proof-review]`

Fix $\theta$, a real root of $g$ over $k\subseteq F$, a family $f\in k(t)[x]$ with $f(t_K,\cdot)=g$, and a branch $y$ through
$(t_K,\theta)$, Nash on $J\ni t_K$.

1. **L1 succeeds for $(f,y)$ iff $W_\sigma(y)(F)\ne\varnothing$ for some $\sigma$ with $t_K\in[a,b]$** (Theorems A and C).
   The anchor plays no role. Under **H**$(F)$ it supplies coverage near solved $F$-points, and Theorem C shows that this
   is not what is missing.
2. **Specialisation map.** Theorem D at $t_K$ sends each $c\in W_\sigma(y)(F)$ to a constant tower over $F$ of shape
   $\le\sigma$ for $\theta$, i.e. a point of the set $W^{\rm const}_\sigma(\theta)$ of constant tower data for $\theta$.
   The map is semialgebraic: the $\gamma_j$ of Lemma P are real roots over the previous constants. By Theorems A and D it
   takes $F$-points to $F$-points.
3. **Where leverage could come from.** The family helps only if $W_\sigma(y)$ has $F$-points *for structural reasons*
   that the target set $W^{\rm const}_\sigma(\theta)$ lacks. Examples: an $F$-rational or unirational subvariety meeting
   the valid region, or a tower of P-tame covers over such a variety. Its image under item 2 then carries $F$-points
   onto the target. This is path 1 of `FRONTS/trinomial-and-PRC.md` §4.4 ("P-tame maps", Theorem G), applied to the
   data sets $W_\sigma(y)$. It is not a new mechanism.
4. **Transcendental cuts.** At an archimedean cut $t_0$, $t_0\in D_F(y)$ iff $y(t_0)\in T_\mathbb R(F(t_0))$. Over all
   families, these conditions together say that $T_\mathbb R(F(t_0))$ is real closed. That implies the wall for $F$, by
   Cor. A.2 (constants). So the full-strength node "(Nash-T) for all $y$" is at least the wall for the purely
   transcendental fields $F(t_0)$. The route is worth something only for *special* families, which is item 3 again.

**Verdict on the node.** A5 leaves the map as an independent node:
- its real-geometric half is **H**$(\mathbb R)$ along an interval (C1), which is arithmetic-free;
- its arithmetic half is $F$-points on tower-data sets (C2), which is path 1 / W3.

This is the `PLAN-wall.md` §5 row "everything reduces to W3 with no geometric leverage", with exact scope:
- *Scope.* Towers whose steps are first-order definable with fixed shape: trinomial, degree $\le8$, radical. The $P$
  toolkit is covered through $M_8$ only (`Wall-L1.md` §7).
- *Not ruled out.* Special families $y$ whose data sets $W_\sigma(y)$ carry $F$-rational structure. No such family is
  known, and finding one is a path-1 question.
- *Not ruled out either.* **H**$(\mathbb R)$ is still open and is now a purely real-algebraic question. It is not on the
  critical path of the wall: neither direction between the wall and **H**$(\mathbb R)$ or **H**$(\mathbb R_{\rm alg})$ is
  known, and C2 shows that **H** contributes only nonemptiness, never $F$-points.

## 4. A model computation: radicals and casus irreducibilis (scope check, `[proof-review]`)

This section checks that Theorem C's picture is not empty, using the one closure class where $D$ is computable: real
radicals over $F=$ the real radical closure of $\mathbb Q$.
- Take a cubic family $f(t,x)$ over $\mathbb Q(t)$ with generic group $S_3$. Let its discriminant be negative on
  $(0,t^*)$ and positive on $(t^*,1]$. Let $y$ be the real root that persists across $t^*$; the colliding pair at $t^*$
  is the complex pair becoming real.
- *On $(0,t^*)$:* Cardano with real radicals is a valid tower, so $D_{\rm rad}(y)\supseteq\{0^+\le c\le t^{*-}\}$.
- *At a transcendental $t_0>t^*$:* $f(t_0,\cdot)$ is irreducible over $F(t_0)$ with three real roots, so $y(t_0)$ is not
  in the real radical closure of $F(t_0)$ (Isaacs 1985; [cited from memory], for subfields of $\mathbb R$). Hence
  $t_0\notin D$. By openness, $D_{\rm rad}(y)\cap C[0,1]=\{c\le t^{*-}\}$ exactly.

The boundary of $D$ is the jump $t^{*-}\to t^{*+}$ at an algebraic point, and **H**$_{\rm rad}$ fails there: the germ at
$t^{*+}$ is a real algebraic series in $\sqrt{t-t^*}$ that is not radical-reachable. So in this model:
- radius fails only where a germ statement fails, never at a limit cut;
- the obstruction is a *fibre* obstruction (Isaacs) propagated by openness.

For trinomials no Isaacs-type theorem is known; that is MO 518307. This is an illustration, not evidence about trinomials.

## 5. Status changes

| Node | Before | After |
| --- | --- | --- |
| A5 radius | open; "the break point of L1"; hoped to be real-topological | **recast** `[proof-review]`: A5 for $y$ $\iff$ $F$-point on some $W_\sigma(y)$ (Thm C, C2); over real closed constants it follows from germ completeness by compactness (C1). The real half is **H**$(\mathbb R)$, the arithmetic half is path 1 / W3 |
| (Nash-T) single tower | first open case: a totally real quintic branch | replaced by the finite-cover form (Thm C.2), which is all Theorem A needs |
| L1 as a route to the wall | **H**$(F)$ + A5 | = path 1 (P-tame maps) on tower-data sets, plus **H**$(\mathbb R)$ for nonemptiness. Scoped negative: no leverage beyond W3 unless some family's data set has $F$-rational structure |
| **H**$(\mathbb R)$, **H**$(\mathbb R_{\rm alg})$ | open | open; off the critical path (they supply only nonemptiness of $W$) |

**Next (for the following session).**
- The L1 workstream is exhausted as an *independent* route. The remaining questions are path 1 (P-tame maps or rational
  structure on data sets) and the arithmetic half B.
- B1, the dissection of Moret-Bailly, is already in the ledger (`P5prime.md` §§0–1; `FRONTS/trinomial-and-PRC.md` §4.2,
  "reality control, no group control"). It need not be redone.
- The uniform question that remains open is the one in `Wall-L1.md` §8 item 2, now sharpened. *Is there a family
  $y$ through every target, of some fixed type, whose tower-data set $W_\sigma(y)$ contains an $F$-rational curve meeting
  its valid region?* A negative answer for a whole class of families would be a no-go theorem for L1 with that scope. A
  positive answer for all targets is the wall.

## Not checked / caveats

- Isaacs' theorem (§4) is cited from memory. §4 is an illustration only.
- C1's hypothesis includes germs at transcendental real points. Whether **H**$(\mathbb R_{\rm alg})$ implies it is
  `[unchecked]` (`Wall-L1.md` §4.2).
- The first-order definability of "the $i_j$-th real root is continuous on $(\alpha,\beta)$" is standard: the root count
  stays $\ge i_j$, and no fold occurs among the first $i_j$ roots. It is not written out here.
