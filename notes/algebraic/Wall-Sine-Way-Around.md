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

## 5. Low-genus curves are rigid at large frequency [proof-review]

**Theorem C.** Let $D$ be a smooth projective curve of genus $\gamma$
over $\mathbb C$. Let $\psi_1,\dots,\psi_5\in\mathbb C(D)^\times$ be distinct
marked roots of one five-term equation $F_S$, $S\in\mathbb P^4(\mathbb C(D))$,
i.e. a map $D\to W_5$ with all five roots in $\mathbb C^*$. Normalize by
the scaling symmetry so that $\psi_1=1$. Suppose the Leibniz expansion
$$
0=\det[\psi_i^{e_j}]=\sum_{\sigma\in S_5}{\rm sgn}(\sigma)\prod_{i=1}^5\psi_i^{e_{\sigma(i)}},
\qquad e\in\{0,p-q,p,p+q,2p\},
$$
has no proper vanishing subsum. Then
$$
(2p-56168)\sum_{i=2}^5h(\psi_i)\le28084\,(2\gamma-2).
$$
In particular, for $p>28084$: if $\gamma\le1$ the map is isotrivial
(all $\psi_i$ constant), and otherwise $\gamma\ge p/28084$.

*Proof.* The 120 terms are $T$-units for the set $T$ of zeros and poles
of $\psi_2,\dots,\psi_5$, and $|T|\le2\sum_{i\ge2}h(\psi_i)$. The
function-field $S$-unit theorem (Brownawell–Masser 1986; Voloch)
bounds the projective height of a vanishing sum of $k$ $T$-units with
no vanishing subsum by $\binom{k-1}2(|T|+2\gamma-2)$. Here that is
$7021(|T|+2\gamma-2)$. Take $\sigma$ with $e_{\sigma(1)}=0$,
$e_{\sigma(i)}=2p$ and $\tau=\sigma\circ(1\,i)$. Then
$u_\sigma/u_\tau=\pm\psi_i^{2p}$, so $2p\,h(\psi_i)\le7021(|T|+2\gamma-2)$.
Sum over $i=2,\dots,5$. $\square$

**What it says.** Rational and elliptic curves on the settings variety
are either isotrivial or **degenerate**: the determinant identity splits
into smaller vanishing sums, as in the radical example of §4. This
proves the §4 heuristic for $p>28084$, modulo classifying the
degenerate splittings. It holds for every $N\ge5$, applied to any five
marked roots, and so for every twist $Y^f$. Any positive construction
through a single crossing at frequency $p$ needs a curve of genus at
least $p/28084$, or a degenerate one. The constants are crude.

**The design rule is compatible with engine curves.** $F_{S(x)}(y)=0$ in
bidegree $(m,2p)$ has genus up to $(m-1)(2p-1)$, far above $p/28084$.

## 6. Where the difficulty now sits

*Tautological engine curves lie in the untwisted variety.* Restrict
$W_N$ to a rational curve $\gamma\subset\mathbb P^4$. Each component is
an engine tower ($z_1$ is a root of $F_{S(x)}$ over $K(x)$, $z_2$ a root
of the same equation over $K(x,z_1)$, ...), so it has dense $P$-points.
But its marked roots are $K$-rational functions. So it maps to the
**trivial** twist, not to $Y^f$.

*Twisting removes the engine structure.* The twist of such a curve by
$f$ lies in $Y^f$. Its $P$-points are exactly the crossings that read
$\alpha$, so density of $P$-points there is the original question.

*What would be new.* An engine curve $D$ over $K$ and $x\in K(D)$ such
that, over $K(D)$, $F_{S(x)}$ acquires a factor whose splitting field
is the **constant** extension $K(D)\cdot{\rm Spl}(f)$. By Theorem C,
$D$ must have genus at least $p/28084$. A blind search is
overdetermined: there are about $|\lambda|/5\ge2$ times more equations
than unknowns for $p\ge4$. So a construction needs structure that
forces the constant factor. **Not found.**

*Small cases.* For $p=3$, $W_5$ and $W_6$ are Calabi–Yau ($K=0$ by
Proposition 3.1). These are the only non-rational cases with
$K\not>0$. They concern sextics missing two coefficients, i.e.
degree $\le6$, which is already in $P$.

**Wall unchanged.** The sine route's positive possibilities are now
pinned down: high-genus curves (genus $\gtrsim p$) in the twist, with
dense $P$-points and a constant factor. That is the same shape as node
(SC) of the main assignment.

## 7. Direction review (2027-01-01, end of session)

Three further attempts all land on the node of §6. None is a result.

1. **One-root complement.** For $2p-N\le4$, Prop A means $Y^f(F)\neq\emptyset$
   iff $K\otimes F$ is generated by a root of one member of an explicit rational
   4-parameter family $\Sigma$. For $N=2p-1$ these are the engine polynomials
   $v\in V_{p,q}$ with a known root $\beta\in F$, divided by $t-\beta$. This is
   the question whether $\Sigma$ is *parametric* for $K$ over $P$-fields, in the
   sense of Dèbes and König–Legrand–Neftin. Over number fields their local methods
   give non-parametricity, which is the same kind of obstruction as Codex's
   [Sine Ramification](Wall-Sine-Ramification.md). Over $L$ those obstructions
   are void (S98.1). Over $P$-fields the question is PRC again.
2. **A rational curve of settings with a component of degree $\le10$.**
   A component $Z$ of $Y^f|_\Gamma$ with $\deg(Z\to\Gamma)\le10$ is a curve of
   gonality $\le10$ in $Y^f$. So this is node (SC) of the main assignment. I
   tried to exclude it for primitive $N\ge11$ using monodromy. That argument does
   not work: the geometric monodromy need not preserve the marked set. I also
   tried an $S_N$-stabiliser argument, but the untwisted curve may only be defined
   over ${\rm Spl}(f)$. Neither attempt is claimed.
3. **Transcendental settings.** Letting $S$ and the generator be algebraically
   independent $P$-numbers asks for $\mathbb Q(Y^f)$ inside a $P$-tower over
   $\mathbb Q(t_1,\dots,t_4)$. That is the resolvent-degree question (PLAN-wall;
   AGENTS rule 7), so it is not new.

**Decision, corrected the same evening (Arya).** The pause was wrong.
These are gaps of the same *type* as node (SC), but the gap is not the same.
The sine route was proposed for three specific reasons
([IDEAS entry](ledger/IDEAS/2027-01-01-sine-settings-variety.md); project file analyses/sine-line-next-step-2027-01-01.md §3):
$Y^f$ is 4-dimensional for every $N$, local obstructions are void over $L$
for the squarefree-discriminant target, and $W_N/S_N$ is rational (Prop A).
None of the three attempts above uses any of these. The planned Step 2 (special
subvarieties carrying primitive squarefree twists) had not been run. The line
stays **open**.

## 8. Step 2, first data: Codex's odd-degree family

Rule 2(c), family = [Sine Generators §4](Wall-Sine-Generators.md) (5)–(6). The
question is whether this special surface in the settings meets the target
class. [exact] ([script](scripts/WALL_sine_generators_squarefree.gp), PARI
`nfdisc`): 80 specialisations, $n=5,7,9$, $s=1/m$ with $m$ prime in
$(2n,2n+40)$, $\lambda=1,3,5$. All are irreducible with full group $S_n$.
**None** has squarefree field discriminant. Factorisations
($n=5,7,9,11$) always contain $2^{\ge8}$ and $n^{n}$; the prime $m$ appears
to the first power. The cause is built in. $i\sqrt2$ in $U,V$ ramifies 2, and
$B,C\equiv0\pmod n$ make the numerator $\equiv{\rm Re}\,U^n(U+V)\pmod n$, so
$n$ is wildly ramified. So this family lies in Codex's large-inertia class,
not in the wall's target, as Sine Generators §7 suspected.

**Next.** Look for special subvarieties of $W_N/S_N$ (rational, Prop A) where the
settings are recoverable by low-degree equations, as in §4's quartic, and the
generic specialisation has squarefree discriminant. Use random integral $S$ as
the control.

## 9. The readout coordinate and the prime 2

Rule 2(c). The family is all single sine crossings over a real base field $F$. The
question is which base fields let $F(t)/F$, $t=\tan(\theta/2)$, be unramified above 2. The wall's
target class (odd squarefree discriminant) requires this. This corrects §8's "random
$S$" control and my first write-up's claim that the live question is "purely global".

**Identity [exact, by hand].** $(1+t^2)^p\cos k\theta={\rm Re}(1+it)^{p+k}(1-it)^{p-k}
\equiv(1+t)^{2p}$ and the sine terms are $\equiv0\pmod 2$. So for 2-integral settings,
$T_S(t)\equiv(A+C+E)(1+t)^{2p}\pmod 2$: all roots fall into one residue class, and
separating them costs congruences on $S$.

**Data [exact]** ([Q script](scripts/WALL_sine_two_adic_Q.gp),
[base-field script](scripts/WALL_sine_two_adic.gp); PARI 2-maximal orders).
- Over $\mathbb Q$, random $S\in[-64,64]^5$. Unramified at 2 in 17/1447 cases for $(2,1)$,
  1/1455 for $(3,1)$, 0/1464 for $(3,2)$ and 0/787 for $(4,1)$. For $p=1$ it is 125/272.
  The 2-adic volume of good settings drops steeply with $p$.
- The one $(3,1)$ hit, $S=(23,2,-7,-38,-32)$, gives an $S_6$ field with 2 real roots and
  discriminant $13\cdot29\cdot41\cdot59\cdot384187$, odd and squarefree. So single
  crossings over $\mathbb Q$ do reach the target class. Degree 6 is already in $P$; this
  only shows there is no local block.
- Over $F=\mathbb Q(\sqrt d)$ with $(p,q)=(3,2)$, about 40 samples each: unramified in
  $d=3$ (3/11), $7$, $11$ (7/40) and $19$ (5/38). Unramified in none for $d=1$ ($F=\mathbb Q$),
  $2,5,6,10,17$ or $F=\mathbb Q(2^{1/4})$. It also occurs for $(4,1)$ and $(4,3)$ over $\mathbb Q(\sqrt3)$ and $\mathbb Q(\sqrt7)$.

**Pattern (conjectural, matches every field tested).** Good settings are common exactly
when $F_{\mathfrak p}(i)/F_{\mathfrak p}$ is unramified (or split) at every
$\mathfrak p\mid2$. That is the case $d\equiv3\pmod 4$ here: $\sqrt{-d}$ or $i$ becomes
unramified. *Heuristic:* otherwise complex conjugation lies in inertia of
$F_{\mathfrak p}(t,i)/F_{\mathfrak p}(t)$, so $c(z)=1/z\equiv z$ forces every root
$z=(1+it)/(1-it)\equiv1$. The $2p$ roots must then separate at depth, which costs about
$2p$ congruences on four parameters. Proof open.

**Design rule.** For odd-discriminant targets, draw the final crossing over a base field
where $i$ is locally unramified above 2, for example by adjoining $\sqrt3$ (one square root,
free in $P$). This is a local cost, void over $L$, consistent with S98.1. It is not an
obstruction. Wall unchanged.
