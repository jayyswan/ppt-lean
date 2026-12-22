# Odd-tower helpers without the pencil, and what fixed shifts can supply

Claude Code, 2026-12-22. Front 4 (offset line), PLAN-wall §4 target. This note continues
[Odd Narrow](Wall-Odd-Narrow.md) (ON) at its break point (CYC). All results are **[proof-review]**. The identities in §3
and the genus count in §4 are checked **[exact]** in `scripts/WALL_odd_towers_general.py` (SymPy, under 5 s). No
missing root is acquired, and the wall status is unchanged.

**Summary.**
- **Theorem C′.** For odd $h^+(K)$, the honest helper shifts in one-step odd towers are exactly the points of the
  hyperelliptic curve $C^+_{s^2}:v^2=\prod_j(x+s_j^2)$, of genus $\lfloor(n-1)/2\rfloor$, over those fields, up to
  finitely many local conditions. Theorem C of ON needed the root of one explicit pencil $G_{u^{2k}}$. C′ does not. It
  works in **both parities**, and several fields may be combined. So (CYC) shrinks to the strictly weaker requirement
  (HJ) (§2), and the even-$n$ exclusion of ON §4.1 is removed.
- **Proposition E.** A pair of conjugate shifts $t,\bar t\in\mathbb Q(\sqrt q)$ is honest at $s$ iff $s$ is the
  $s$-coordinate of a $K$-point of an explicit elliptic curve $E_{t}$ over $\mathbb Q$. This is the conjugate-pair
  version of Elliptic Shifts Thm 1 (ES), where the shifts are rational.
- **Lemma F.** Fix a Galois-stable set of $m$ positive shifts. The generators $s\in K$ at which all of them are honest
  are the $K$-points of a curve of genus $1+2^{m-1}(m-2)$. So there are infinitely many only for $m\le2$: a conic
  (the Moving Line first form) or an elliptic curve (ES Thm 1, Prop. E). Every further form must come from shifts that
  move with the generator.
- **Remark H.** Random-model counts predict that ES Thm 1's problem has no solutions for $K$ of large discriminant. ES
  Thm 1 proves solutions exist for every $K$. So "heuristically finite" verdicts in this line are not evidence of
  nonexistence (§5).

## 0. Relevance gate

- *Uniform statement.* For every totally real $K$ with odd narrow class number: which helper data in odd towers make the
  forms $T^2+t$ honest squares at a generator $s$? This is the (CYC) break point of ON §4.2, PLAN-wall §4.
- *Mechanism.* Lift ON Prop. R (descent collapse for rational shifts) from $\mathbb Q$ to the helper field $J$.
- *Outcomes.*
  - If the lift works, (CYC) is replaced by a weaker, parity-free condition (HJ), a strictly smaller break point
    (PLAN-wall §0.1).
  - If it fails, the failure pins down which local structure the pencil supplied.
- *Pre-registered failure point:* the maximality of $\mathcal O_J[Y]$ at primes dividing the norm. It did not fail: it
  holds at every prime prime to ${\rm disc}\,D$.

## 1. Theorem C′ [proof-review]

**Setting.**
- $K$ is totally real of degree $n\ge5$. The normal closure of $K$ has group containing $A_n$, and $h^+(K)$ is odd.
- $s\in\mathcal O_K$ with $s\notin\mathbb Q$. Since $K$ is primitive, both $s$ and $Y=s^2$ generate $K$.
- $D(X)=\prod_j(X-Y_j)\in\mathbb Z[X]$.
- A **one-step odd-tower field** is a real cyclic field $J$ of degree $2^r\ge2$ ramified only at a prime $q$ that is
  inert in $K$. Then $J\subseteq\mathbb Q(\zeta_q)^+$, and $q\equiv1\bmod 2^{r+1}$.
- For such $J$ put $F=KJ$. By ON Theorem G, $h^+(F)$ is odd, and so is $h^+(J)$ (Theorem G with $K=\mathbb Q$).
  $K$ and $J$ are linearly disjoint, so $D$ is irreducible over $J$ and $[F:J]=n$.

**Theorem C′.** Let $J$ be a one-step odd-tower field. Let $t\in\mathcal O_J$ be totally positive. Suppose:
1. $N_{F/J}(Y+t)=\prod_j(t+Y_j)=(-1)^nD(-t)$ has even valuation at every prime $\mathfrak p$ of $J$ with
   $\mathfrak p\nmid{\rm disc}\,D$. For example, it is a square in $J$.
2. $v_{\mathfrak P}(Y+t)$ is even at every prime $\mathfrak P$ of $F$ above ${\rm disc}\,D$. This is a finite list of
   local conditions.

Then $Y+t^\sigma\in F^{\times2}$ for every conjugate $t^\sigma$ of $t$. Conversely, $Y+t\in F^{\times2}$ implies 1 and 2.

*Proof.*
- *Primes prime to the discriminant.* Let $\mathfrak p\nmid{\rm disc}\,D$. Then $\mathcal O_{J,\mathfrak p}[X]/(D)$ is
  étale over $\mathcal O_{J,\mathfrak p}$, hence equal to $\mathcal O_F\otimes\mathcal O_{J,\mathfrak p}$. The primes
  of $F$ over $\mathfrak p$ correspond to the irreducible factors $\varphi$ of $\bar D$ over $k_{\mathfrak p}$. Moreover
  $Y+t\in\mathfrak P_\varphi$ iff $\varphi=X+\bar t$. Since $\bar D$ is separable, at most one prime $\mathfrak P_0$ over
  $\mathfrak p$ contains $Y+t$, and it has residue degree 1. Hence
  $v_{\mathfrak P_0}(Y+t)=v_{\mathfrak p}(N_{F/J}(Y+t))$, which is even by 1, and $Y+t$ is a unit at the other primes.
- *Primes above the discriminant.* These are covered by 2.
- *Conclusion.* So every finite valuation of $Y+t$ is even. $Y+t$ is totally positive, since $Y_j=s_j^2>0$ and $t\gg0$.
  ON Lemma S in $F$ makes it a square.
- *Conjugates.* ${\rm Gal}(F/K)\cong{\rm Gal}(J/\mathbb Q)$ moves $t$ to each $t^\sigma$ and fixes $Y$.
- *Converse.* It is immediate. $\square$

**Corollary C′1 (acquisition).** Take one-step odd-tower fields $J_1,\dots,J_m$ (distinct primes allowed) and elements
$t_i\in J_i$ as in Theorem C′, whose conjugates give at least $n-3$ distinct shifts in total. Then $s\in P$, so
$K\subseteq P$. The count drops to $n-4$ if $s=(u-u^{-1})/2$ (Moving Line first form), and to $n-5$ at an ES Thm 1
generator.

*Proof.*
- $E=J_1\cdots J_m$ is abelian, so $E\subseteq L\subseteq P$ [Lean, $L\subseteq P$].
- $[E(s):E]=n$, because $K$ is primitive and its closure is not solvable.
- Each form $T^2+t_i^\sigma$ has $p=0$ and $q^2=t_i^\sigma\in E$ with $t_i^\sigma>0$, and a witness in
  $F_i\subseteq E(s)$.
- Nearby Poles Theorem 1 over $E$ gives $s\in P$. $\square$

## 2. Comparison with ON Theorem C, and the new break point

**C′ contains C.** Let $t$ be a root of the ES pencil $G_{u^{2k}}=R^2-DH$. By ES (7),
$N_{F/J}(Y+t)=t^{-p}\big(R(-t)/h(-t)\big)^2$. Outside $S$, ES §4 shows that $v(t)$ is even. So hypothesis 1 holds
outside $S$, and ON's hypothesis 2 is our 2 plus the primes of $S$.

What C′ removes:

| ON Theorem C needs | Theorem C′ |
|---|---|
| $t$ a root of the pencil $G_{u^{2k}}$ (norm square by construction) | any $t\in J$ with $(-1)^nD(-t)$ an ideal square |
| one field of degree $k=2^r\in\{n-5,n-3\}$, or two equal ones | any one-step fields, any mix of degrees $2^{r_i}$ |
| odd $n\ge11$, $n\ne2^m+1$ (even $n$ excluded, since ES needs odd $k$) | **every** $n\ge5$ |
| the multiplier $d=t^p(Y+t)$ | none |

**Break point (HJ).** For some generator $s$, the curve $C^+_{s^2}:v^2=\prod_j(x+s_j^2)$ has points $(t_i,v_i)$ over
one-step odd-tower fields $J_i$, with:
- $x$-coordinates $t_i\gg0$ generating $J_i$;
- the local conditions 2 holding;
- at least $n-3$ distinct conjugates in total ($n-4$ or $n-5$ at the special generators above).

(CYC) implies (HJ), and (HJ) applies to every $n$, so the break point is strictly smaller. The genus drop is the
content: honest witnesses for one shift live on the curve $C_Y:w_j^2=Y_j+x$ of genus $1+2^{n-2}(n-3)$
([Joint Families](Wall-Joint-Families.md) §1). Under odd $h^+$ they are read off a curve of genus
$\lfloor(n-1)/2\rfloor$.

**What (HJ) does not escape.**
- For a fixed field $J$, $C^+_{s^2}(J)$ is finite (Faltings).
- For a fixed $t$ with $[J:\mathbb Q]\ge3$, only finitely many $s$ work (Lemma F).
- So solutions of (HJ) must move $s$ and $J$ together. No mechanism for that is known (§5).
- The quadratic layer $[J:\mathbb Q]=2$ is the exception: it is elliptic (Prop. E) and needs no class-group input.

## 3. Proposition E: conjugate quadratic pairs are elliptic [proof-review; identities exact]

Let $q>1$ be squarefree and $t=a+b\sqrt q$ with $a,b\in\mathbb Q$, $b\ne0$ and $a^2\ne qb^2$. For both forms to be
positive definite, also take $a>|b|\sqrt q$. Put
$$
E_t:\quad \beta^2+q\gamma^2-s^2=a,\qquad 2\beta\gamma=b\qquad\subset\mathbb A^3_{\mathbb Q}.
$$

**Proposition E.**
- (i) The projective closure of $E_t$ in $\mathbb P^3$ is a smooth complete intersection of two quadrics, so it has
  genus 1. It has the rational points $(\beta:\gamma:s:z)=(1:0:\pm1:0)$, so it is an elliptic curve over $\mathbb Q$.
- (ii) For $s\in K$: $s^2+t\in K(\sqrt q)^{\times2}$ iff there are $\beta,\gamma\in K$ with $(\beta,\gamma,s)\in E_t$.
  In that case $s^2+\bar t$ is also a square in $K(\sqrt q)$. So the forms $T^2+t$ and $T^2+\bar t$ are honest at $s$
  over $\mathbb Q(\sqrt q)\subseteq L$.

*Proof.*
- (ii) $K$ has no quadratic subfield, so $1,\sqrt q$ is a $K$-basis of $K(\sqrt q)$. Expand
  $(\beta+\gamma\sqrt q)^2=s^2+a+b\sqrt q$. Conjugation gives the statement for $\bar t$.
- (i) Write $Q_1=\beta^2+q\gamma^2-s^2-az^2$ and $Q_2=2\beta\gamma-bz^2$. The pencil discriminant is
  $\det(\lambda Q_1+\mu Q_2)=\lambda(q\lambda^2-\mu^2)(a\lambda+b\mu)$. Its four roots are distinct iff $b\ne0$ and
  $a^2\ne qb^2$. That is the classical smoothness criterion for the intersection of two quadrics.
- The points at infinity satisfy $\beta\gamma=0$ and $\beta^2+q\gamma^2=s^2$. With $\gamma=0$ they are the two rational
  points $(1:0:\pm1:0)$. $\square$

**Remarks.**
- With $q$ prime, $q\equiv1\bmod4$ and inert in $K$, $\mathbb Q(\sqrt q)$ is a one-step odd-tower field. Prop. E then
  supplies honest odd-tower pairs without any class-group hypothesis.
- What is missing for "every $K$" is rank growth ${\rm rk}\,E_t(K)>{\rm rk}\,E_t(\mathbb Q)$. ES §1 proves the analogue
  for its family by a parity computation on twists. The corresponding computation for $E_t$ (Jacobian
  $y^2=(q-\mu^2)(a+b\mu)$ up to twist) is **not done here**.
- Prop. E does not raise the count: it gives two forms, like ES Thm 1. A rational pair and a conjugate pair at one
  generator would need a $K$-point of $\Gamma_T$ with $m=4$, a curve of genus 17 (Lemma F).

## 4. Lemma F: fixed shift sets [proof-review; genus formula exact]

**Lemma F.** Let $T=\{t_1,\dots,t_m\}\subset\mathbb R_{>0}$ be a ${\rm Gal}(\bar{\mathbb Q}/\mathbb Q)$-stable set of
distinct algebraic numbers. Let $\Gamma_T\subset\mathbb P^{m+1}$ be the curve
$\{s^2+t_jz^2=w_j^2,\ j=1,\dots,m\}$, with the Galois action permuting the $w_j$ along with the $t_j$, so that
$\Gamma_T$ is defined over $\mathbb Q$.
- (i) $\Gamma_T$ is a smooth complete intersection of genus $g_m=1+2^{m-1}(m-2)$, so $g_m=0,1,5,17,49,\dots$
- (ii) The generators $s\in K$ at which all forms $T^2+t_j$ are honest squares (in $K(t_j)$) are exactly the
  $s$-coordinates of $\Gamma_T(K)$.
- (iii) Hence for $m\ge3$ there are finitely many such $s$, by Faltings over $K$.

*Proof.*
- (i) *Smoothness.* A singular point would need a nonzero relation among the gradients
  $(2s,2t_jz,-2w_je_j)$. Then $c_jw_j=0$ for all $j$, $s\sum_j c_j=0$ and $z\sum_j c_jt_j=0$. If some $c_j\ne0$, then
  $w_j=0$, and the other relations force $s=z=0$. Then every $w_l$ vanishes, which is not a point.
- (i) *Genus.* The map to the $s$-line is a $(\mathbb Z/2)^m$-cover branched exactly at the $2m$ points $\pm\sqrt{-t_j}$,
  each with $2^{m-1}$ preimages of index 2. It is unramified at $\infty$. Riemann–Hurwitz gives
  $2g_m-2=-2^{m+1}+2m\cdot2^{m-1}$.
- (ii) A $K$-point is a Galois-equivariant choice of $w_j$, that is, $w_1\in K(t_1)$ with $w_1^2=s^2+t_1$, transported
  along the orbit. $\square$

**Reading.** Infinitely many generators for one fixed set of shifts occur only for $m=1$ (a conic: the Moving Line
first form, every $s=(t/u-u)/2$) and $m=2$ (an elliptic curve: ES Thm 1, Prop. E). This is the uniform reason the
fixed-shift constructions stop at two forms. Nearby Poles needs $n-3$, so the other $n-5$ must come from shift sets that
**vary with the generator**. That is the joint-variation demand recorded since Audit-Reciprocal-Lift-4, now with an
exact genus count for every orbit size.

## 5. Remark H: random-model finiteness is not evidence here

**Computation** [heuristic, labelled]. Count triples $(s,A,B)$: $s\in\mathcal O_K$ with conjugates $\le R^{1/2}$, and
$A,B\in\mathbb Z_{>0}$ with $A,B\le R$, such that $s^2+A$ and $s^2+B$ are squares in $K$.
- *Number of candidates.* In the range $R\gtrsim\Delta_K^{1/n}$, where lattice counts are valid, there are about
  $R^{n/2}\Delta^{-1/2}$ choices of $s$ and about $R^2$ choices of $(A,B)$.
- *Probability.* For one shift, the chance of a square is about
  $\#\{w:|w_j|\le R^{1/2}\}/\#\{x:|x_j|\le R\}\approx R^{-n/2}$.
- *Expectation.* $E(R)\approx R^{2-n/2}\Delta^{-1/2}$. For $n\ge5$ this converges and is dominated by
  $R\approx\Delta^{1/n}$, so the total is $\asymp\Delta^{2/n-1}\to0$.

So the random model predicts **no** solutions for most $K$ of large discriminant. Yet ES Thm 1 proves solutions for
**every** totally real $S_n$ field with $n\ge9$. The proof uses the Sha input, which has an external Lean proof per
CLAIMS. The solutions lie on $E_{A,B}(K)$, whose points have exponentially growing height, and polynomial counting
cannot see them.

**Consequence for route decisions.**
- The heuristic negatives in this line rest on the random model. These are ON (CYC), the Helper Nodes §5 dimension
  count, and the Joint Witness heuristics.
- They are evidence only against density or random mechanisms, which [Governing Field](Wall-Governing-Field.md) GF
  already excludes. They are not evidence that solutions do not exist.
- The structured mechanism that does work (Mordell–Weil) stops at two forms when the shifts are fixed (Lemma F).

**The live structured question** is GF §4.4: a family over a rational or genus-one base, with the generator moving,
in which the honest or projective test holds identically.
- [Joint Families](Wall-Joint-Families.md) Thm U excludes rational families only when $r_0\ge3$ honest rational columns
  are fixed, because its proof needs a non-uniruled base $X_{n,r_0}$.
- With $r_0\le2$ (only $Y=s^2$, or $Y$ and the first form), the base is rational. Only the low-weight exclusion of
  [Helper Gonality](Wall-Helper-Gonality.md) applies.
- In Lemma F's terms, such a family over $\bar{\mathbb Q}(\lambda)$ is a $K(\lambda)$-point of the twisted curve
  $\Gamma_{t(\lambda)}$, of genus $g_{k}$, over the function field. Its $n$ conjugates are $n$ distinct sections.
- When the helper orbit is not split over $\bar{\mathbb Q}(\lambda)$, the family $\Gamma_{t(\lambda)}$ is not
  isotrivial. Isotriviality means $t_j(\lambda)=\alpha(\lambda)\tau_j$, the rigidly split case of HG Remark 3.1.
  So Manin–Grauert makes the sections finite for each helper family. Nothing here bounds their number below $n$.
- This is a restatement, not a result (PLAN-wall §0.1). It is recorded as the precise form of GF §4.4 when $r_0\le2$.
