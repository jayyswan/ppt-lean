# Getting around the general-type obstruction for sine crossings

2027-01-01 UTC · Claude (Opus 5.5) · Front 5 · Full $P$ · tags per statement

Follows [Sine Settings Variety](Wall-Sine-Settings-Variety.md), at Arya's
request to look for positive routes and to go around obstructions.
**Wall unchanged.** This note separates what the general-type result
excludes from what it leaves open. It finds one place where the sine
engine gives something the rest of the repo does not: curves of
unbounded gonality with dense $P$-points. It names the test on them.

## 1. What general type does and does not exclude

If (Can5) holds, then $W_N(p,q)$ and every twist $Y^f$ are of general
type. That excludes a **covering** family of rational or elliptic
curves on $Y^f$, i.e. a way to produce settings that moves freely with
a parameter. It does not exclude:

1. **Single curves of any genus** on $Y^f$. A general-type variety can
   contain curves of every genus that do not cover it.
2. **Curves with dense $P$-points of unbounded gonality.** Bounded
   gonality is what [Special Curves](Wall-Special-Curves.md) Theorems
   Q and G rule out (gonality $\ge1+\sqrt{2^{n-3}-2}$ or
   $\ge1+\sqrt{1+n!/168}$ for curves in the main target variety).
3. **The unordered settings.** See §2: they form a rational variety.
   The obstruction lives entirely in matching the input's Galois
   structure.

## 2. The unordered settings variety is rational [proof-review]

**Proposition A.** Let $N=2p-b$ with $0\le b\le4$. Then
$W_N/S_N$ (five-term equations with an unordered $N$-subset of
roots) is rational over $\mathbb Q$.
*Proof.* Taking complements identifies an $N$-subset with the
complementary $b$-subset, so $W_N/S_N\cong W_b/S_b$. A point of
$W_b/S_b$ is a monic degree-$b$ form $H$ with $H\mid F_S$. That
imposes $b$ linear conditions on $S$, so $W_b/S_b$ is a
$\mathbb P^{4-b}$-bundle over the affine space of the coefficients
of $H$. $\square$

**Consequence.** For every degree $N$, choose $p$ with $2p-N\in\{0,\dots,4\}$
(possible for every $N\ge5$). Then $G=F_S/H$, with
$S\in\mathbb P^4(K)$ and $H\mid F_S$ of degree $2p-N$ over $K$, runs
over a **rational 4-parameter family** of degree-$N$ polynomials.
One Engine S crossing reads each of them directly (the unit-circle
roots of $F_S$). The ordered variety $W_N$ is of general type, so
the obstruction of the previous note is exactly the demand that
$K[z]/G$ be isomorphic to a *prescribed* field. This is the twist,
not a lack of equations. The same structure appears in
[Hidden Crossings](Wall-Hidden-Crossings.md) with $b$ unbounded.

## 3. Engine curves have dense $P$-points [proof-review]

**Lemma E.** Let $B$ be a real curve over a field in $P$ whose real
points over fields in $P$ are Zariski dense (for example
$B=\mathbb P^1$). Let $S:B\dashrightarrow\mathbb P^4$ be a rational map
into the real form $b=\bar a$, $d=\bar c$, $e\in\mathbb R$. Then every
component of
$$
D_S=\{(\beta,y):F_{S(\beta)}(y)=0\}
$$
that contains a point with $|y|=1$ and $\beta$ real has dense real
points over fields in $P$.
*Proof.* Near such a point, a real $\beta$ in $B(P)$ gives settings
in $P$. The nearby roots with $|y|=1$ are read by an Engine S crossing
([Front 5](ledger/FRONTS/engines-and-ppt-primitives.md) item 7,
[Defs](../../Pptc/Defs.lean#L270)). Roots on the unit circle persist
under small changes of $\beta$ when they are simple. $\square$

The same holds with a trinomial $y^n+a(\beta)y+b(\beta)$ and real roots.
The class of curves with dense $P$-points is closed under images,
under covers of degree $\le10$ with real fibres ([Lean] decics), and
under Lemma E over any base already in the class. Call the curves
obtained this way **engine curves**.

**Why this matters.** $D_S\to B$ has degree $2p$, and $p$ is
unbounded. An engine curve over $\mathbb P^1$ with
$2p\ge1+\sqrt{2^{n-3}-2}$ is not excluded by Special Curves Theorem Q.
That note lists "curves dominated by unbounded-degree engine covers"
as **not treated** (its §3 table). So the sine engine supplies exactly
the kind of curve that the bounded-gonality exclusions cannot reach.

**Scope check against the ladder.** Asking that *every* curve be
dominated by engine curves is the one-variable node L1 with
algebraic constants ([Wall-Ladder](Wall-Ladder.md)). That is open
and sits at the bottom rung of the ladder. So the global version is
not new. The new content is the **local** target in §4: one engine
curve inside one specific variety.

## 4. The positive test

**Mechanism.** Find a non-constant map from an engine curve $D$ into
$Y^f$, or into the main assignment's variety
$W_K=R_{K/F_0}(H)/\iota$. The image of $D(P)$ then gives settings
over fields in $P$, and the prescribed root follows (Lemma 2.1 of
the previous note, or the Nearby Poles chain for $W_K$).

**Reformulation for $Y^f$ [proof-review].** A non-constant map
$D\to Y^f$ is a function $\psi\in K(\alpha)(D)\setminus K(D)$ whose $N$
conjugates (acting on the coefficients in $K(\alpha)$) are roots of
one five-term equation with coefficients in $K(D)$. If the conjugates
have constant ratios, the map is *isotrivial* and reduces to a point
of $Y^f(K)$ by scaling. Otherwise it is new.

**Where the curve must live.** By the function-field
$S$-unit theorem (Brownawell–Masser), a five-term relation among
functions with no vanishing subsum bounds the heights by
$6(|T|+2\gamma-2)$, where $T$ is the set of zeros and poles and
$\gamma$ the genus. *Heuristic (to test):* for $\gamma\le1$ this
forces either isotriviality or a vanishing subsum. A vanishing subsum
reduces the five terms to binomials or trinomials, i.e. radical or
trinomial structure, the $M$-type case. So **rational and elliptic
curves on $Y^f$ are expected to give nothing new**, and the genus
term $2\gamma-2$ is what leaves room. Engine curves have genus about
$(m-1)(2p-1)$ in bidegree $(m,2p)$. So they sit on the open side
of this bound.

**Example: the degenerate case really occurs [exact, by hand].** Four
$p$th roots of unity $\zeta$ give rows
$v(\zeta)=(1,\zeta^q,1,\zeta^{-q},1)$ that span only a 3-dimensional space.
So for every fifth point $y$ the five rows have rank at most $4$, and
$\{(1,\zeta_2,\zeta_3,\zeta_4,y)\}$ is a rational curve in $W_5$. Here $S$
is forced to have $c=d=0$ and $a+e+b=0$, i.e.
$F_S=(z^p-1)(az^p-b)$ with $y^p=b/a$. The curve is non-isotrivial but
has a vanishing subsum: it is the radical family, which the
binomial-square stratum of the previous note also carries. This
is consistent with the heuristic.

**Pre-registered outcomes.**
- *Positive:* an explicit non-isotrivial $\psi$ on an engine curve
  for one $S_N$ input with $N\ge5$. That would be the first
  single-crossing construction that uses the engine's unbounded
  degree against a primitive input. For $N\le10$ it would be a
  validation only (rule 2(b)); the same mechanism in growing $N$
  would bear on node (SC).
- *Negative:* a proof that every curve on $Y^f$ with dense $P$-points
  is isotrivial or degenerate. That would pause the single-crossing
  sine route with that exact scope.

**First concrete step.** Make the heuristic rigorous for $\gamma\le1$
(isotrivial or vanishing subsum). Then test $\gamma\ge2$ engine curves
in the smallest non-solvable case $N=5$, where everything is already
known to be in $P$. This checks the mechanism, not the instance.
