# Cusp engines, power-class transfer, and the four-quadric case

2026-12-21 · Claude Code (Opus) · Front 4 · Full $P$ · [proof-review]

This note assesses five proposals from a Codex session, relayed by Jason on 2026-12-21. The proposals are:
(1) cusp extraction, (2) transcendental base curves, (3) four quadrics, (4) multiplicative dependence and
(5) auxiliary covers. Codex suggested one combined session for (1)–(2), moving to (3) "if they produce another
engine with essentially identical arithmetic requirements". This note decides that test.

**Summary.**
- §1, (1) holds. Theorem C: for available $\lambda_j,p_j,q_j$, every real $t_*$ at which
  $G(t)=\sum_j\lambda_j((t-p_j)^2+q_j^2)^{-3/2}$ changes sign is in $P$. No cusp is needed. The bounding box
  of the Reciprocal Sections curve reads the extremum directly.
- §2, (1)–(2) bring no new arithmetic. Theorem T (power-class transfer) covers every engine whose equation lives
  in a radical extension $P(t)(Q_1^{1/e_1},\dots,Q_k^{1/e_k})$. At an output $t_*$ the equation splits class by class.
  All the engine contributes beyond the bare polynomial problem is a set of power-class coincidences among the
  values $Q_j(t_*)$ in $F(t_*)$, $F$ the data field of the step. For square roots, these are the simultaneous squares that Reciprocal Sections and
  Nearby Poles already require.
  - Theorem C gives no relaxation: three-halves powers impose the same square classes as reciprocal square roots.
  - The exponential and parabola bases add a rational term.
  - The sine base adds indefinite radicands. Reciprocal Sections Theorem 1 already had these (affine radicands of
    either slope).
  - The power-curve base adds odd-order Kummer classes, which is idea (4).
- §3, (4) reduces to the (B-ar) point problem. For $\gcd(m,n)=1$ the condition is a single $\gamma\in K$ with
  $\gamma^m$ and $\gamma^n$ in $F^\times\langle1,t,t^2,t^3\rangle$.
  - For each $(m,n)$ this is a bounded-dial step, in the scope of W1.
  - Valuation tools apply over the data field, but only per $(m,n)$ and per generator (corrected in §3).
- §4, (3): Lemma Q4 and Lemma K prove the common-kernel case of $P_4$ over $P$. This does not move a node.
  - $P_4$ is the bottom rung of a ladder with $P_k\Rightarrow P_{k-1}$.
  - Lazarsfeld's bound gives gonality $\ge2^{k-1}$ for smooth complete intersections of $k$ quadrics. So for every
    $k\ge5$ no change of presentation and no auxiliary cover yields a fibration of degree $\le8$ over the base.
- §5, (5): by the same gonality monotonicity, any repeated reduction must be a tower. That is the existing loop of
  PLAN-wall §0.2, with no smaller break point.

Wall status: **unchanged.** No missing root acquired. Following Codex's own stopping rule and PLAN-wall §0.1, none of
(1)–(5) should get a further session in its current form.

## 0. Relevance gate

The uniform statements tested:
- (U1) the cusp/derivative engines enlarge the set of targets reachable by offset-type drawings for **every** input
  degree, by weakening the simultaneous-square requirement of Nearby Poles §§1–4;
- (U3) the $P_k$ ladder (`FRONTS/trinomial-and-PRC.md` §1 item 7) can be climbed by low-degree fibrations.

Outcomes:
- Yes for U1 would replace the Nearby Poles demand of $n-3$ forms by something weaker in all degrees. No (Theorem T)
  is a no-go for a class of constructions, with the scope stated in §2.
- U3 either gives a uniform route or is excluded by gonality (§4.3).

Computation was used only to check the steps
([`scripts/WALL_cusp_engines.py`](scripts/WALL_cusp_engines.py)).

## 1. The derivative engine [proof-review]

Use the notation of [Reciprocal Sections §1](Wall-Reciprocal-Sections.md):
- $H_q(t)=(t,-q^2)/\sqrt{t^2+q^2}$;
- $Z(t)=-\sum_j\lambda_jq_j^{-2}H_{q_j}(t)$;
- $F=Z_y=\sum_j\lambda_j(t^2+q_j^2)^{-1/2}$.

Then [exact, script part (1)]
$$
Z'(t)=(1,t)\,G(t),\qquad G(t)=-\sum_j\frac{\lambda_j}{(t^2+q_j^2)^{3/2}},\qquad F'(t)=t\,G(t). \tag{1}
$$
Shifts $t\mapsto t-p_j$ come from shears, which are available affine maps.

**Theorem C.** Let $\lambda_j,p_j,q_j\in P$ and let $t_*\neq0$ be real with $G(t_*)=0$ and $G$ changing sign at
$t_*$. Then $t_*\in P$.

*Proof.* Take $t_*>0$; the case $t_*<0$ follows by reflection.
1. $F'=tG$ changes sign at $t_*$, so $t_*$ is a strict local extremum of $F$. Reflect if necessary to make it a
   maximum.
2. Choose rational $u<t_*<v$ such that $t_*$ is the unique maximiser of $F$ on $[u,v]$.
3. Build the guarded arc $W=RN+Z$ over $[u,v]$ exactly as in Reciprocal Sections §1, then make the final offset by
   $R$. The result is the compact constructible arc $Z([u,v])$. Every offset is applied to a regular arc, because the
   guard keeps the velocity $(1,t)(R(1+t^2)^{-3/2}+\dots)$ nonzero.
4. `box_ymax` (`Pptc/Defs.lean`) returns $F(t_*)$, the largest ordinate of the arc.
5. The horizontal line at that height meets the arc exactly at $Z(t_*)$. `inter_x` gives its abscissa.
6. The circle of radius $R$ about $Z(t_*)$ meets $W$ at $W(t_*)$ in an isolated point. This is the readout of
   Reciprocal Sections §1, and it gives $t_*$. $\square$

Codex's cusp is the same point. By (1), $Z_x'=G$, so the cusp is a strict extremum of $Z_x$, and `box_xmax` reads it
equally well.

The base curve can be replaced by any curve $\gamma_0$ parametrised by its slope, with
$\gamma_0'=(1,t)\varphi(t)$ [exact, part (2)]:

| base | $\varphi$ |
| --- | --- |
| circle | $R(1+t^2)^{-3/2}$ |
| parabola | constant |
| $y=e^x$ | $1/t$ |
| $y=\sin x$ | $-1/\sqrt{1-t^2}$ |
| $y=x^a$ | $c\,t^{1/(a-1)-1}$ |

The extremum then solves $\varphi(t)+\sum_j\lambda_j(\dots)^{-3/2}=0$. The arc endpoints are values of $\log$ and
$\arccos$, so they lie in $P_{\rm all}$, and the readout of $t_*$ is unchanged. There is one difference: the guard
must dominate $\varphi$ on $[u,v]$, which is possible on any compact interval avoiding the poles of $\varphi$.

## 2. Power-class transfer: why no engine of this kind weakens the arithmetic [proof-review]

*Prior art (added after review with Jason, same day).* The radical-flipping argument behind T is already used in
[Ampleness §1](Wall-Offset-Ampleness.md), [Moving Line](Wall-Offset-Moving-Line.md) and
[Nearby Poles](Wall-Nearby-Poles.md). That is why the offset line states its demand as simultaneous squares. T only
records the argument for arbitrary polynomial combinations and odd exponents. It is a bookkeeping generalisation,
not a new idea. The transcendental-primitive side (power / Chebyshev / Lattès) was classified in W3 §2.

**Setting.** Let $F\subset\mathbb R$ be a field containing all the data of the step: the coefficients of the
$Q_j$ and of $\Phi$, for instance the number field they generate, or the field built by earlier steps of a tower.
*Correction 2026-12-21 (same session): the first version took $F=P$. That is vacuous, since every output of a
construction already lies in $P$. The content of T is over the data field.* Let $Q_1,\dots,Q_k\in F(t)$ and
$e_1,\dots,e_k\ge2$. Let $\Phi\in F(t)[u_1,\dots,u_k]$ be reduced, i.e. of degree $<e_j$ in each $u_j$. Let $t_*$
be real with $Q_j(t_*)>0$, and let $u_j(t_*)$ be the positive real root $Q_j(t_*)^{1/e_j}$. Put
- $K=F(t_*)$;
- $e=\operatorname{lcm}e_j$;
- $K'=K(\mu_e)$.

Write $\Phi=\sum_a\Phi_a(t)u^a$ with $0\le a_j<e_j$. Call two exponent vectors $a,a'$ *equivalent at $t_*$* if
$u^a(t_*)/u^{a'}(t_*)\in K'$.

**Theorem T.** If $\Phi(t_*,u(t_*))=0$, then for every equivalence class $c$
$$\sum_{a\in c}\Phi_a(t_*)\,u^a(t_*)=0. \tag{2}$$
After dividing by one member $u^{a_c}(t_*)$, each (2) is an identity
$\sum_{a\in c}\Phi_a(t_*)\beta_a=0$ among elements $\beta_a=u^{a}(t_*)/u^{a_c}(t_*)$ of $K'$.

*Proof.* $E=K'(u_1(t_*),\dots,u_k(t_*))$ is a Kummer extension of $K'$ with abelian group $\Gamma$. Each $\sigma\in\Gamma$
acts on $u^a$ by a root of unity $\chi_a(\sigma)$. The map $a\mapsto\chi_a$ is a character of $\Gamma$, and
$\chi_a=\chi_{a'}$ exactly when $u^a/u^{a'}$ is $\Gamma$-fixed, i.e. lies in $K'$.

The left side of $\Phi=0$ is the zero element of $E$, so $\sigma(\Phi)=0$ for every $\sigma$. The coefficients
$\Phi_a(t_*)$ lie in $K$. Apply the projector $|\Gamma|^{-1}\sum_\sigma\overline{\chi(\sigma)}\sigma$ for each
character $\chi$. It keeps exactly the terms of class $\chi$. $\square$

For $e_j=2$ and real $K$ one can take $K'=K$: then $\mu_2\subset K$, the classes are square classes of $K$, and
the $\beta_a$ lie in $K$. For odd $e$, $[K':K]$ divides $\varphi(e)$, which is prime to $e$. So
$K^\times/K^{\times e}\to K'^\times/K'^{\times e}$ is injective, and the classes are $e$-th power classes of $K$
[proof-review; standard Kummer theory]. Script part (3) is a control over $\mathbb Q(\sqrt2)$: the weight of a
radical in its own class is forced to vanish.

**Consequence for target acquisition.** Let the step output $t_*$ with $[K:F]=d$.
- Suppose every class except the trivial one is a singleton, and the trivial class contains only the monomial
  $u^0$. Then (2) reads $\Phi_0(t_*)=0$, and the radicals contributed nothing: $t_*$ is a root of an $F$-rational
  function, which is the input problem itself.
- So any contribution from the radicals is a coincidence $u^a(t_*)/u^{a'}(t_*)\in K'$, i.e. a product of powers of
  the values $Q_j(t_*)$ that is an $e$-th power (for square roots, a square) in $K$.

The square requirement of Reciprocal Sections, Square Sections and Nearby Poles has exactly this form.
Theorem T says that no polynomial combination of the same radicals can avoid it. That covers products of radicals,
derivatives (Theorem C), the bases of §1, and any further combination of offsets, since offsets of slope-parametrised
curves add only terms $(t-p)^2+q^2$ under square roots.

**Answers to Codex's first tests.**
- (1): In Theorem C the $\lambda_j$ are constants and the terms are $u_j^3=u_j\cdot Q_j(t_*)^{-1}$, in the same class
  as $u_j$. So the class structure, the number of class members needed for an automatic $F$-dependence (more than
  the $F$-rank of the class span, at most $d$), and the square conditions are **identical** to those for
  $\sum_j\lambda_ju_j=0$.
- (2):
  - The exponential gives $1/t$ and the parabola a constant. Both lie in the trivial class, as the constants of
    Reciprocal Sections Theorem 1 already did.
  - The sine radicand $1-(\alpha t+\beta)^2$ has real branch points. This removes positive definiteness of the
    radicand, but not the square conditions. For a totally real target $K$ every square value is totally positive
    in any case. Theorem 1 of Reciprocal Sections already allowed indefinite radicands: affine forms in $x$ of
    either slope. The relaxation is an open condition on real parameters, in the same dimension, and has no
    arithmetic content.
  - The power curve $y=x^a$ with odd denominator brings odd-order radicals. Theorem T then asks for odd power-class
    coincidences, which is the arithmetic of idea (4) (§3).

**Scope of Theorem T.**
- *Covered:* any step whose defining equation at the output is a polynomial over $F(t)$ in real radicals of
  $F(t)$-rational functions, read at an isolated point. The only lever is the choice of $F$: earlier steps of a
  tower can enlarge it, which is what helper fields do (Elliptic Shifts).
- *Not covered:*
  - equations involving transcendental functions of $t$ itself at the output;
  - crossings of two independently parametrised curves, i.e. equations in two parameters on a curve of positive
    genus;
  - the choice of the base: T applies to each step of a tower over that step's own base $F$, and says nothing
    about which bases a tower can reach.

## 3. Idea (4): multiplicative dependence

The crossing of the Bézier $(A(t),B(t))$ with the curve $y^m=cx^n$ is the equation $B(t)^m=cA(t)^n$. Let $\gcd(m,n)=1$
and $vm+un=1$, and put $\alpha=A(t_*)$, $\beta=B(t_*)\in K$ and $\gamma=\alpha^v\beta^u\in K$. Then
$$\gamma^{m}=\alpha\,(\beta^m/\alpha^n)^u,\qquad \gamma^n=\beta\,(\alpha^n/\beta^m)^v .$$
So the condition is a single $\gamma\in K=F(t_*)$ with $\gamma^m,\gamma^n\in F^\times V_4(t_*)$, where
$V_4(t)=F\langle1,t,t^2,t^3\rangle$ and $F$ is the data field [proof-review, elementary].

Changing the generator, as Codex proposes, means asking for $(t,\gamma)\in K^2$, modulo $\gamma\mapsto\lambda\gamma$
and $t\mapsto at+b$, satisfying $2(d-4)$ linear conditions over $F$. The expected dimension is
$2d-3-2(d-4)=5$, independent of $(m,n)$. The degree grows with $m,n$.

So each $(m,n)$ is an 8-dial single-step engine: W1 scope, with Tschirnhaus-type varieties of growing degree. The
case $m=3$, $n=1$ is Row $D_K$, already in the inventory. Producing points on these varieties for every input is the
(B-ar) arithmetic-point problem in another chart. It is not a smaller break point (PLAN-wall §0.1).

*Correction (same session).* The first version said that valuation tools do not apply, because $P$ has divisible
value groups. That was the same error as in §2: the base is the data field $F$, a number field in a first step, and
there valuations, units and $S$-unit methods do apply. The assessment stands for a different reason. For fixed
$(m,n)$ these tools give finiteness, or a point on a fixed variety, for one generator. The open question is uniform:
whether $\bigcup_{m,n}$ of these varieties has a point for **every** input field. No mechanism for that is in
sight.

## 4. Idea (3): four quadrics

$P_k$ (`real-points.md` Thm B): density of points on curves cut by $k$ affine quadrics in $k+1$ variables, where the
homogenised span $\mathcal W$ (a web of quadrics on $\mathbb P^{k+1}$) contains a singular member over the base.

### 4.1 Lemma Q4 [proof-review]

Let $C$ be a geometrically integral $P_4$-curve over $P$ with a smooth real point. Suppose $\mathcal W$ contains a
member $Q_*$ over $P$ of rank 4 and signature $(2,2)$ on $P^6/\ker Q_*$. Then $C(P)$ is dense in the smooth real
locus.

*Proof.*
1. The vertex $\ell=\mathbb P(\ker Q_*)$ is a line. Projection from it maps $Q_*$ onto a quadric surface $S\subset\mathbb P^3$.
2. The discriminant of $S$ is positive, hence a square in $P$. So both rulings are defined over $P$.
3. $S$ is isotropic over the Euclidean field $P$, so each ruling is a $\mathbb P^1$ over $P$.
4. The preimage of a ruling line is a 3-space $\Lambda_s\subset Q_*$. Then $C\cap\Lambda_s$ is cut on $\Lambda_s$ by the other
   three quadrics, so it has length $\le8$ off $\ell$.
5. This defines $C\to\mathbb P^1$ over $P$ of degree $\le8$. If the map is constant, $C$ lies in one $\Lambda_s$ and needs only
   two quadrics there: the $P_2$ case.
6. At a smooth real point that is not a ramification point, nearby values $s\in P$ have real preimages. Their
   residue degree over $P$ is $\le8$, so they are $P$-points (inventory rule 3). $\square$

Indefinite members of rank 3 work in the same way: the 3-spaces through the vertex plane and a point of the conic
form a family parametrised by a conic that has a $P$-point. Semidefinite singular members force the real locus into a
proper linear subspace, and so reduce $k$.

### 4.2 Lemma K: the common-kernel case [proof-review]

Suppose $Q_1,Q_2\in\mathcal W$ over $P$ share a kernel vector over $P$, and $Q_1$ has rank exactly 5. On the 5-space
$P^6/\langle v\rangle$:
- $\det(Q_1+sQ_2)$ is a binary quintic;
- along $\cos\theta\,Q_1+\sin\theta\,Q_2$, $\theta\in[0,\pi]$, the positive index runs from $j$ to $5-j$.

Let $\theta_*$ be the first parameter after which the index exceeds 2. By continuity of eigenvalues, the member at
$\theta_*$ has at most 2 positive and at most 2 negative eigenvalues. If its rank is 4 it is $(2,2)$. If its rank is 3
it is indefinite. If it is semidefinite, use the reduction in §4.1.

The parameter $\theta_*$ is a real root of the quintic, so it is in $P$. Lemma Q4 then gives density
[numerical, script part (4): a random common-kernel pencil, its real quintic roots, a $(2,2)$ member, an isotropic
3-space verified, and length 8 for three quadrics on it by a Gröbner count].

This proves Codex's first test for idea 3. Note two things:
- The transfer of $P_2$ and $P_3$ from $M$ to $P$, used in the degenerate reductions, is *unchecked*. The proofs
  in `real-points.md` use only that the field is Euclidean, the quintic lemma and cube roots in $F(i)$, all of which
  hold for $P$.
- A general web has a common kernel only on a set of positive codimension.

### 4.3 Why this does not climb the ladder [proof-review, cited theorems]

1. **$P_4$ is a bottom rung.** Adjoining a variable $w$ and the equation $w=x_1^2$ turns a $P_{k-1}$-curve into a
   $P_k$-curve and keeps a singular member, so $P_k\Rightarrow P_{k-1}$. The wall needs all $k$; the explicit quintic
   target needs $k=34$. A proof of $P_4$ moves the first open case from 4 to 5. This is the per-degree progress of
   AGENTS.md §5.2. For general webs even $P_4$ is not reached: the rank-$\le4$ members form a zero-dimensional
   scheme of degree $\binom{7}{3}=35$ over the base (corank-2 symmetric locus in $\mathrm{Sym}^2$ of a 6-space). Its
   Galois action can leave no member over $P$, just as the genus-5 Humbert exception of Theorem A does.
2. **Gonality.** Lazarsfeld's bound (*Lectures on linear series*, Ex. 4.12; citation from memory, not rechecked here)
   gives $\operatorname{gon}(C)\ge(a_1-1)a_2\cdots a_r$ for a smooth complete intersection of type $(a_1\le\dots\le a_r)$ in
   $\mathbb P^{r+1}$. For $k$ quadrics this is $2^{k-1}$, which is 16 already at $k=5$.
   - Gonality is a birational invariant, so no change of presentation helps.
   - For a dominant map $D\to C$ one has $\operatorname{gon}(C)\le\operatorname{gon}(D)$ (push down a pencil by the norm). So
     no auxiliary cover helps either.
   - Hence for $k\ge5$ a smooth complete-intersection $P_k$-curve has **no** map of degree $\le8$ to $\mathbb P^1$
     over any field.
   - Single fibrations solved by the octic step cannot climb the ladder. Unbounded-degree steps (trinomials,
     Engine S) have the monodromy constraints of Reciprocal Extensions Prop. I.

What remains is a tower of low-degree steps on covers, which is R5's loop (PLAN-wall §0.2, Wall-Loop3) and not a new
break point.

## 5. Idea (5): auxiliary covers

Codex's first test asks for a reduction that applies repeatedly to quadratic systems of unbounded size. By §4.3(2),
each step of such a reduction cannot be a single map of bounded degree from the curve, or from any cover of it, to a
curve with fewer constraints. It must be a correspondence followed by a tower. The other operations listed are:
- reciprocal sections and cusp extraction, covered by Theorem T;
- power-curve crossings, covered by §3;
- octic projections, covered by §4.3.

None of them gives a candidate step that is not already one of these. Do not schedule (5) until a specific operation
is named that falls outside the scope of Theorem T and of §4.3.

## 6. Recommendation

- Record Theorem C as a new engine, scoped to full $P$. It has the same arithmetic as the reciprocal-square-root
  engine.
- Record Theorem T as a no-go for the class of radical-type single-point engines, with the scope in §2.
- Record Lemmas Q4 and K as settled bottom-rung cases.
- Codex's stopping rule triggers for (1)–(2). For (3) the uniform form is blocked by gonality.
- The wall-relevant open step is still the one in PLAN-wall §0.3 and Elliptic Shifts: produce the simultaneous squares
  (now known to be forced for **every** radical-type engine) for a general totally real $S_n$ input.
