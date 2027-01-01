# Choosing the helper after the field

2027-01-01 UTC · Claude Code (Opus 5.5) · Front 4 · full $P$ · tags as marked.
Direction 2 of the directions note ([PR #34](https://github.com/jayyswan/ppt-lean/pull/34),
`notes/algebraic/Directions-Unconventional-2026-12-31.md` §2).

## 0. Target, mechanism and tests

**Missing construction.** For a totally real $S_n$ input $K$ ($n\ge5$ odd), the certificate of
[Scalar Norms §1](Wall-Scalar-Norms.md) [proof-review]: a nonrational $a\in K$ with poles at the split
tests $T$, a monic totally real helper $g$ of even degree $m\ge n-1$ with 2-group splitting field $J$,
and $v(g(a))$ even at every finite place of $K$ off $R\supseteq\{2\}\cup\{p\mid{\rm disc}\,g\}$. Then the
$m$ shifts are drawable and the root follows (Nearby Poles Theorem 1, [proof-audited]).

**Mechanism.** The INDEX fixes $g=C_m$ first. Here $g$ is chosen *after* $K$, and even after $a$,
with discriminant on primes that cost no tests. Success would turn "a lucky $a$ for one $g$" into "a
lucky pair $(a,g)$".

**Relevance gate.** Uniform statement: *for every $K$ and fixed $m$, the pairs $(a,g)$ fill a variety
that is not of general type* (so a family of certificates could exist). Outcomes: if it is not of
general type, a family route reopens; if it is, direction 2 merges with direction 1 (the count over
all $m$). Falsifiable steps: the test-count bookkeeping (§1) and a ramification count (§3), checked in
the curve case by exact computation.

**Result in one line.** The bookkeeping works (§1, decided): tests fixed by $K$ alone serve every
helper whose discriminant lies on *solitary* primes. The geometry does not: for $n\ge7$ the pairs in
each degree $m$ form a variety of general type (§3), and the natural shortcuts reduce to the same
varieties (§4). The freedom that remains is the degree $m$ itself.

## 1. Solitary primes cost nothing, so the tests do not depend on the helper [proof-review]

Call a rational prime $p$ **solitary for $K$** if exactly one prime of $K$ lies over it (inert, or
$pO_K=P^e$ with $ef=n$). For $S_n$ input the unramified solitary primes are those with Frobenius an
$n$-cycle, density $1/n$.

**Lemma 1.** Let $R_0\ni2$ be finite and $R=R_0\cup\Sigma$ with $\Sigma$ a finite set of solitary primes.
Then $C_R(\mathbb Q)=C_{R_0}(\mathbb Q)$ (notation of [Relative Tests §2](Wall-Relative-Tests.md)).

*Proof.* Let $[b]\in C_R(\mathbb Q)$ and $p\in\Sigma$ with unique prime $P$, residue degree $f\mid n$. Then
$v_p(N_{K/\mathbb Q}b)=f\,v_P(b)$. The norm is a square and $f$ is odd, so $v_P(b)$ is even. $\square$

This agrees with Relative Tests (3). Adding $p$ adds $g_p-1=0$. The class group changes by
$\langle[P]\rangle$, where $[P]^e=1$ with $e$ odd, so its 2-torsion is unchanged.

**Corollary 2 (order of choices).** Fix $K$ and $R_0\ni2$. Choose $T_0$ by
[Relative Tests §3](Wall-Relative-Tests.md) for $C_{R_0}(\mathbb Q)$ only, with $\lceil r_0/(n-1)\rceil$ primes.
Then choose $a\in K\setminus\mathbb Q$ with poles over $T_0$. Then the conclusion of Scalar Norms §1 holds
for **any** helper $g$ such that

1. $g\in\mathbb Z[X]$ is monic, separable, totally real, of even degree $m\ge n-1$, with 2-group splitting field $J$;
2. every odd prime of ${\rm disc}\,g$ outside $R_0$ is solitary for $K$;
3. every $p\in T_0$ splits completely in $J$ (all roots of $g$ lie in $\mathbb Q_p$);
4. $v(g(a))$ is even at every finite place of $K$ off $R=R_0\cup\{p\mid{\rm disc}\,g\}$.

*Proof.* Scalar Norms §1 needs $R\supseteq\{2\}\cup\{p\mid{\rm disc}\,g\}$, and $T$ outside $R$, split
in $K$ and $J$, detecting $C_R(\mathbb Q)$. $T_0$ is split in $K$ and $R\setminus R_0$ is solitary, so
$T_0\cap R=\emptyset$. By Lemma 1, $C_R(\mathbb Q)=C_{R_0}(\mathbb Q)$, which $T_0$ detects. By 3, $T_0$
splits in $J$, and $J$ ramifies only in $R$. Relative Tests §2 applies with these data. The pole step of
Scalar Norms uses only that the roots of $g$ are integral at $T_0$. $\square$

So the circularity "$T$ depends on $g$, and $g$ should depend on $a$" is gone. Discriminant primes on
solitary primes are free: an integer of size $X$ has all its odd prime factors solitary with probability
about $(\log X)^{1/n-1}$, a loss of only a logarithmic factor in the count of direction 1. This confirms
and sharpens the [heuristic] remark in the directions note ("inert primes cost nothing").

## 2. The remaining problem

For fixed $(K,R_0,T_0)$ we need a point of
$$
\mathcal P_{K,m}=\{(a,g,\delta,y):\ g \text{ as in 1–3},\ a\in K\setminus\mathbb Q,\ g(a)=\delta y^2,\ \delta\in\mathbb Q^\times,\ y\in K\}
$$
up to finitely many further twists, with $a$ having poles over $T_0$. The twists come from classes
supported on $R$. An inert solitary prime contributes the rational class of $p$, which $\delta$ absorbs.
Only the finitely many ramified primes of $K$ and the $R_0$-units give twists outside $\mathbb Q^\times$.
Over $\overline{\mathbb Q}$ write $z_1,\dots,z_m$ for the roots of $g$ and $a_1,\dots,a_n$ for the
conjugates of $a$. Let $\iota$ be $y\mapsto-y$; the rational twists $\delta$ are absorbed by the quotient
by $\iota$. The helpers are absorbed by the quotient by a Sylow 2-subgroup $W\subset S_m$ acting on
the $z_j$. The rows are twisted by the cocycle of $K$.

## 3. Geometry of the pairs

Let $\widetilde{\mathcal Y}=\{(z,a,y):\ y_i^2=\prod_j(a_i-z_j)\}$, a $(\mathbb Z/2)^n$-cover of
$(\mathbb P^1)^m_z\times(\mathbb P^1)^n_a$. Write $e_j,f_i$ for the pullbacks of a point in each factor.

**3.1. Arbitrary helpers give a rational variety [proof-review].** If $g$ may be any monic polynomial of
degree $m\ge n$, then $\widetilde{\mathcal Y}/S_m=\{(g,a,y): g(a_i)=y_i^2\}$. Given $(a,y)$, the $g$
form an affine space of dimension $m-n$ (interpolation), so the quotient is rational, also after the
twist by $K$. So **the whole obstruction sits in the 2-group condition**, which the descent of Relative
Tests §1 needs: the fixed-vector step works only for 2-groups.

**3.2. The ramification count.** After the quotient by $\iota$, the cover $\widetilde{\mathcal Y}/\iota$
is branched only along the divisors $\{a_i=z_j\}$, of class $e_j+f_i$, each with index 2. Over $z_j=\infty$
the inertia is the diagonal, which $\iota$ kills. Over $a_i=\infty$ the degree $m$ is even. Hurwitz gives
$K=\frac{n-4}{2}\sum e_j+\frac{m-4}{2}\sum f_i$. A transposition $(jk)$ is a reflection whose fixed divisor
has class $e_j+e_k$. **A 2-group contains at most one transposition through each letter**, since two such
transpositions would generate an element of order 3. For $m$ even, $W$ attains this with the $m/2$ bottom
transpositions. Hence
$$
 q^*K_{\widetilde{\mathcal Y}/\langle\iota,W\rangle}=\tfrac{n-6}{2}\sum_j e_j+\tfrac{m-4}{2}\sum_i f_i ,
 \qquad\text{versus}\qquad \tfrac{n-4}{2}-(m-1)<0 \ \text{ for } S_m .          \tag{1}
$$
Every 2-group helper family has $z$-coefficient at least $(n-6)/2$.

**Theorem 3 (fixed generator) [proof-review].** Let $n\ge7$ be odd, $m\ge2$ even and $a\in K\setminus\mathbb Q$.
The variety of 2-group helpers of degree $m$ with $g(a)\in\mathbb Q^\times K^{\times2}$ is of general type.
So no unirational (or rationally connected) family of such helpers exists for a given generator.
Under Bombieri–Lang they lie on a proper closed subset [conditional].

*Proof.* Let $\Gamma'=\{(z,w): w_iw_k\text{ with } w_i^2=a_i-z\}$, the $(\mathbb Z/2)^n/\langle{\rm diag}\rangle$-cover
of $\mathbb P^1$ branched at $a_1,\dots,a_n$. It is unbranched at $\infty$, where the inertia is the
diagonal. It has genus
$1+2^{n-3}(n-4)\ge2$. The slice $a={\rm const}$ of $\widetilde{\mathcal Y}/\iota$ is $\Gamma'^m/H'$, with
$H'$ the kernel of the sum map. A nonzero $h\in H'$ with a fixed point has at least two nonzero entries,
each an inertia element. Its age is $\ge1$, with no reflections, so Reid–Tai gives canonical
singularities. The quotient by $W$ subtracts the bottom diagonals as in (1). This leaves
$\frac{n-6}{2}\sum e_j$, which is ample for $n\ge7$. Other elements of $W$, alone or composed with
$H'$, fix loci of codimension $\ge2$ with age $\ge1$. This is the step to audit (§5). $\square$

**Fibre with prescribed values [proof-review; curve case exact].** For fixed $(a,\varepsilon)$ the
helpers with $g(a_i)=\varepsilon_i$ are $F_{a,\varepsilon}/W$. Here $F\subset(\mathbb P^1)^m$ is a
complete intersection of $n$ divisors of class $\sum e_j$, smooth for generic $\varepsilon$, including
along the boundary strata. So $q^*K=(n-2-1)\sum e_j$, and the quotient is of general type for $n\ge5$
and $m>n$. [Replay](scripts/WALL_helper_after_fibre.py)
([output](scripts/WALL_helper_after_fibre.out)) checks the count for $m=n+1$, where $F/W$ is a curve.
For $n=3,5,7$ the pencil $U_t=L+(X+t)f$ has ${\rm disc}_X$ of degree exactly $2m-2$ in $t$, squarefree
and unramified at $\infty$ [exact]. By Riemann–Hurwitz with the coset count $[S_m:W]/(m-1)$, the
genus satisfies $2g-2=(m-4)[S_m:W]$, equal to the Hurwitz prediction. At $n=3$ this gives genus 1.

**Total space [heuristic].** Letting $a$ vary adds $\frac{m-4}{2}\sum f_i$, so $K$ in (1) is the pullback
of an ample class for $n\ge7$, $m\ge6$. General type then needs canonical singularities along the
non-normal-crossing locus $a_i=a_l=z_j=z_k$, which is **not checked**. At $n=5$ the $z$-coefficient is
$-\tfrac12$. For quintics the pair variety is heuristically not of general type in the helper
directions. Degree five is already in $P$ [Lean], so this matters only as the natural end-to-end
validation case (AGENTS §5 rule 2(b)).

## 4. The shortcuts reduce to §3 [proof-review]

Two tempting ways make $g(a)$ a square identically: $g=UV$ with $U\equiv V \bmod f_a$ (two 2-group
polynomials congruent modulo the minimal polynomial of $a$), or $g=B^2-e(f_aD)^2=P\,P^\sigma$ over
$\mathbb Q(\sqrt e)$. The second is the first with $U=P$, $V=P^\sigma$.

**Lemma 4 (collision).** If $g=UV$ with $U,V$ monic coprime and $U(a)=V(a)=\beta$, then every prime $p$
below a non-pole place $P$ with $v_P(\beta)>0$ divides ${\rm Res}(U,V)$, hence ${\rm disc}\,g$.

*Proof.* Then $a$ is $P$-integral. At a prime $\mathfrak P$ of $E$ over $P$, some $z_j$ and some $w_k$
are $\equiv a$, so $\mathfrak P\mid z_j-w_k$. $\square$

With Corollary 2 these primes must lie in $R_0$ or be solitary. Then $U(a)$ has support in $R$ and the
poles, and **$U$ alone is already a helper satisfying condition 4**: its values are units off $R$. So
the shortcuts give exactly the *unit case* $U(a)=\varepsilon\in O_{K,R\cup T_0}^\times$. This is an
S-unit equation with a moving polynomial. Its fibres are the $F_{a,\varepsilon}/W$ of §3, of general
type for $n\ge5$. No shortcut escapes.

## 5. Decision

- **Decided.** Lemma 1 and Corollary 2: the tests depend on $K$ alone; helpers may be chosen after
  the generator; discriminants on solitary primes are free [proof-review]. Theorem 3: for $n\ge7$ no
  unirational family of helpers exists for a given generator in any fixed degree [proof-review].
  The shortcuts reduce to the unit case (§4).
- **Easier.** The cost side of direction 1's count is now exact: $T$ is fixed by $K$, and discriminant
  support costs a logarithmic factor only.
- **Still blocking.** Within each degree $m$ the pairs are sporadic for $n\ge7$ (total space
  [heuristic], Theorem 3 for fixed $a$). Direction 2 therefore **merges with direction 1**. The open
  question is whether the expected number of pairs, summed over all $m$ and all helpers of degree $m$
  with solitary discriminant, diverges for every $K$. By (1), raising $m$ adds helper coordinates with
  positive weight $(n-6)/2$, so this section gives no reason to expect divergence.
  *Update:* [Count Before Searching](Wall-Count-Before-Searching.md) ([PR #37](https://github.com/jayyswan/ppt-lean/pull/37))
  finds the sum converges, dominated by $m=n-1$, and tends to 0 with the discriminant [heuristic];
  solitary support enters only as a log factor. Direction 2 survives only through special curves (its §8).
- **Audit first.** The $W$-part of Reid–Tai in Theorem 3. Then canonical singularities of the total
  space at $a_i=a_l=z_j=z_k$.
- **Wall unchanged.** No new certificate; no claim for $M,M_8$.
