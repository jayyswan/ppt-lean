# Unconventional research directions for the broader project

2026-12-31 UTC · agent: Claude Opus (subagent) · strategy note, full $P$ unless stated.
No computation beyond reading and grepping the repository. Nothing here is a new theorem.
Statements marked [heuristic] or *speculation* are exactly that. Repo facts carry the tag
of their source. Notation follows [AGENTS §2.1](../../AGENTS.md): $L\subseteq M\subseteq M_8\subseteq P_{\rm Alg}\subseteq\mathbb R_{\rm alg}$, $P$ = all `PConstructible` reals.

## 0. What I read, and the situation in one paragraph

Read: [INDEX](ledger/INDEX.md), [PLAN-wall §§0, 2, 3](PLAN-wall.md), [Review 12-31](Wall-Review-2026-12-31.md),
[Review 12-30](Wall-Review-2026-12-30.md), [Front 5](ledger/FRONTS/engines-and-ppt-primitives.md),
[Defs](../../Pptc/Defs.lean), [Scalar Norms](Wall-Scalar-Norms.md), [Relative Tests](Wall-Relative-Tests.md),
[Nearby Poles](Wall-Nearby-Poles.md), [Joint Variety](Wall-Joint-Variety.md), [Rank Growth](Wall-Rank-Growth.md),
[Infinite Bases](Wall-Infinite-Bases.md), [Ampleness Ladder §2](Wall-Ampleness-Ladder.md), [Wall-Arith](Wall-Arith.md),
[G1](G1.md), [H4](H4.md), [W3](W3.md), [Z9](Z9.md), [Triage-Fi-PAC](Triage-Fi-PAC.md), the
`notes/generalization/` headers, and IDEAS/CLAIMS by grep. No `Ext-Arithmetic-Tensor-Curve.md` exists in the
repo (grep for "tensor curve" finds nothing), so no direction below depends on it. User memory was not consulted.

The live route is: for each totally real $S_n$ field $K$, find **one** nonrational $a\in K$ with $C_m(a)$ (or
$g(a)$ for a 2-group helper $g$) of even valuation off a finite set $R$ and poles at split test primes $T$. By
Review 12-31 §2 these $a$ are the rational points of $(R_{K/\mathbb Q}H_m)/\iota$, of general type, so family
constructions are paused and a *sporadic* point per field is needed. The repo has already explored, and mostly
closed off, the following: transcendental closed-form routes (G1, H4, W3, Z9), CM/Heegner/Fermat special points
dominating the target's own curve (Ampleness Ladder Prop SP), Mordell–Weil families at one moving generator
(Rank Growth Thm RS, Cor MW), covering families of low gonality (BP Horizontal, Joint Families), infinite and
transcendental base fields (Infinite Bases Thm I), and PAC/PRC transfers (Triage-Fi-PAC). The directions below are
chosen to avoid repeating these; where one touches them I say what is different.

---

## 1. Count before you classify: is the "one sporadic point per field" node even populated?

**Pitch.** The current plan needs one special number $a$ inside each input field. Geometry says such numbers
are rare; it does not say whether *at least one* exists for every field. A standard counting heuristic answers
that question, and nobody in the repo has run it. If the answer is "almost never", the current assignment
should be abandoned before more sessions go into it. If the answer is "almost always, once all the free choices
are counted", a completely different kind of proof (counting/sieving, from analytic number theory) becomes the
natural attack.

**Mechanism.** Lang-style expected counts. For a fixed helper $g$ of even degree $m$ and fixed $R,T$, count
$a\in K$ of height $\le X$ (Schanuel: $\approx C_K X^{2n}$, with $C_K\approx D_K^{-1/2+o(1)}$ by Brauer–Siegel) and
weight each by the probability that $g(a)$ is a square up to the finite group $K(R,2)$ of size $2^{r+1}$,
$r$ as in [Relative Tests (3)](Wall-Relative-Tests.md). That probability is about $N(g(a))^{-1/2}\approx X^{-mn/2}$.
The sum converges for $m>4$ and is dominated by the smallest heights, giving an expected number of solutions
of order $2^{r}D_K^{-c}$ with $c=c(m,n)>0$ [heuristic, my rough exponent $c\approx m/8$; to be redone carefully].
So **for fixed $g$ the target should fail for almost all $K$** [heuristic]. Genus one ($m=4$) is the borderline
and is exactly where rank growth rescues it (Elliptic Shifts), consistent with the heuristic.

The decision is not settled by that, because the route has free choices the fixed-$g$ count ignores: the
helper $g$ (any totally real 2-group polynomial of degree $m\ge n-1$, [Scalar Norms §1](Wall-Scalar-Norms.md)),
the scalar $\delta$, the generator, and $R$ itself ("further finite exclusions are allowed"). The union over
infinitely many twists of a general-type variety can have points for every $K$ (classical example: a fixed
genus-two curve has nontrivial points over infinitely many quadratic fields). The real question is the
**convergence or divergence of the expected count summed over all helper twists $J$**, after charging for
(i) the primes of ${\rm disc}(g)$, which enter $R$ and, through $\sum_{p\in R}(g_p-1)$ in (3), the number
of test primes $T$; and (ii) the poles at $T$, which raise the height of $a$. My back-of-envelope accounting
says enlarging $R$ by primes with $g_p\ge2$ costs more in $T$ than it gains, while primes inert in $K$ cost
nothing in (3) [heuristic]. The sign of the total exponent is genuinely unclear to me, which is why it is worth a
session.

**Node.** The $r_0=0$ quotient node of [Review 12-31 §3](Wall-Review-2026-12-31.md) ("one sporadic point per
field"). This is a rule 2(a) heuristic test: the recorded route decision rests on the unstated heuristic that
such points exist.

**Why overlooked.** The repo's toolkit is geometric (Kodaira dimension, gonality, canonical forms). General type
was read as "sporadic, so search harder", not as "sporadic and expected absent". Grep of the reviews and the
assignment notes for `expected number|expected count|Silverman|almost all fields|probability` finds only an
unrelated union bound in [Global Factors](Wall-Global-Factors.md) (l. 662).

**Prior work in repo.** None on counts. Related: [Infinite Bases Cor I.2](Wall-Infinite-Bases.md) bounds
the number of forms at one generator when $s\notin P$; [Relative Tests §3](Wall-Relative-Tests.md) gives the
exact test count (3), which is the input the accounting needs.

**First falsifiable test (one session, ≤1 h compute).**
1. Write the expected-count sum with all free parameters ($a$, $\delta$, $J$ ranging over totally real 2-group
   fields of degree $m$ ordered by discriminant, $R\supseteq$ primes of ${\rm disc}\,g$, $T$ from (3)).
   Pre-registered outcomes: *convergent and $\to0$ as $D_K\to\infty$* ⇒ record that the node is heuristically
   empty for almost all $K$, pause the assignment and redesign the certificate (directions 2–4).
   *Divergent* ⇒ the node is heuristically populated for every $K$; switch to an existence proof by counting
   (sieve over the twist family, or a circle-method count on the total space with $J$ varying).
2. Empirical check of the fixed-$g$ prediction on the smallest case the theorem allows: $n=7$,
   $g=\prod_{j=0}^{5}(X-j)$ (genus two), a handful of totally real $S_7$ fields of increasing discriminant, $a$ up
   to a small height. Kill condition for the heuristic: solutions appearing at a rate that does not decay with
   $D_K$ (that would signal an unrecognised special subvariety, which is itself a lead for direction 2).
   Control: $n=5$, $m=4$ (genus one), where solutions should be plentiful.

**Odds / payoff.** High odds (≈80%) of a clear heuristic verdict in one session. Payoff: either saves many
sessions on a heuristically empty node, or converts the wall's live node into a counting problem, which the
project has never tried and for which real machinery exists.

---

## 2. Choose the helper after the field: $K$-adapted 2-group helpers with inert discriminants

**Pitch.** The current recipe fixes one helper polynomial per degree ($C_{2^r}$ or $\prod(X-j)$) before seeing
the input. The theorem it uses allows the helper to be chosen *after* seeing the input. There are vastly many
admissible helpers, and the bookkeeping cost of a helper can be made zero by choosing its bad primes to be
primes that stay prime in the input field. This turns "find a lucky $a$ for a fixed $g$" into "find a lucky
pair $(a,g)$", a much larger search space.

**Mechanism.** [Scalar Norms §1](Wall-Scalar-Norms.md) [proof-review] holds for **any** monic separable totally
real $g$ of even degree $m\ge n-1$ with 2-group splitting field $J$, provided $R\supseteq\{2\}\cup\{p\mid{\rm disc}\,g\}$.
Nothing in the statement requires $g$ to be independent of $K$. Totally real polynomials with group inside the
iterated wreath product $C_2\wr\cdots\wr C_2$ form a Zariski-dense thin set (image of the rational variety
$\mathbb A^m/G$, nested-radical parameters). By [Relative Tests (3)](Wall-Relative-Tests.md) the test count is
$\lceil r/(n-1)\rceil$ with $r=n-1+\sum_{p\in R}(g_p-1)+\dim{\rm Cl}(\mathcal O_{K,R})[2]$; **a prime inert in $K$
($g_p=1$) adds nothing**, and localizing at it can only shrink the class-group term. Inert primes have density
$1/n$ in an $S_n$ field ($n$ odd, so the $n$-cycle is even and the density is the same for $A_n$). So: pick $g$
from the dense thin family with ${\rm disc}\,g$ supported on $\{2\}\cup\{\text{primes inert in }K\}$. Then $T$ stays
at its minimum and the extra freedom (the coefficients of $g$, about $m$ dimensions minus thinness) enters the
count of direction 1 at no test cost.

**Caveat (important).** [No Rational Columns](Wall-Joint-No-Rational-Columns.md) [exact mod p] says the
$r_0=0$ quotient is of general type **for every helper group**, so for each fixed $J$ the solutions are still
sporadic. This direction does not contradict that; it is a bet that the union over $J$ is populated. It is the
constructive half of direction 1 and should follow it.

**Why overlooked.** The selling point of Scalar Norms was "a single fixed polynomial per degree", and the INDEX
inherited the fixed choice $C_m$. The inert-prime observation needs (3) from Relative Tests, written the same day.

**Prior work in repo.** [Scalar Norms](Wall-Scalar-Norms.md) and [Common Shifts](Wall-Common-Shifts.md) vary
$\delta$ but not $g$. [Relative Offsets](Wall-Relative-Offsets.md) varies the helper field as a variable of the
Joint Variety (general type per twist). Grep for `inert` together with `disc` in the assignment notes finds no
use of the zero-cost observation.

**First falsifiable test.** Write the count of direction 1 restricted to helpers with inert discriminant support
and check whether the twist-sum exponent changes sign relative to arbitrary helpers. Then, one rule 2(b)
end-to-end run: $n=7$, one $S_7$ field, search jointly over small 2-group sextic helpers with inert discriminant
and small $a$; if a pair is found, push it through Relative Tests and Nearby Poles to a drawing (validates the
whole chain on one example). Kill: the exponent stays negative, or no pair appears in a 1 h search while
direction 1 predicts many.

**Odds / payoff.** Moderate-low (≈15–25%) that this makes the node heuristically populated for all $K$. If it
does, it is the most direct constructive route in the repo, because every downstream step is already written and
partly audited.

---

## 3. Non-covering curves with dense $P$-points inside the certificate variety

**Pitch.** A variety of "general type" can still contain a few special curves on which points are easy to find.
The repo has proved there is no *family* of such curves sweeping out the whole variety, but a single special curve
would be enough. PowerPoint finds points easily on any curve that maps to a line with fibres of degree at most ten,
and on curves built from its own unbounded-degree engines. The question is whether such a curve sits inside the
certificate variety for every input.

**Mechanism.** By [Nearby Poles Thm 1](Wall-Nearby-Poles.md) [proof-audited] the certificate may be over any
$F\subseteq P$, and by [Infinite Bases Thm I](Wall-Infinite-Bases.md) any number field in $P_{\rm Alg}$ will do.
Define the class $\mathcal D$ of curves $C$ over real subfields of $P_{\rm Alg}$ whose real points of
$P_{\rm Alg}$ are Zariski dense: all curves with a map of degree $\le10$ to $\mathbb P^1$ with real fibres
([AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean]); curves dominated by fibre products of P-engine
covers (trinomials [Lean], Engine S, the unbounded-degree inverse families of
[Shear Bypass](../generalization/SHEAR-BYPASS.md) and [Legendre Trees](../generalization/LEGENDRE-TREES.md)
[proof-review]). **Uniform statement:** for every $K$ the (twisted) certificate variety contains a curve of
$\mathcal D$ with a smooth real point. This implies the wall for $P_{\rm Alg}$ via Nearby Poles. It is untouched by
the covering-gonality results ([BP Horizontal](Wall-BP-Horizontal.md), [Joint Families](Wall-Joint-Families.md)
Thms U, E), which treat covering families only, and by [Rank Growth Cor MW](Wall-Rank-Growth.md), which treats
Mordell–Weil-driven abelian families. [Governing Field §4.1](Wall-Governing-Field.md) already notes that
non-covering special subvarieties are open; this direction makes the target class explicit and enlarges it with the
Codex engines (Dec 27–28), which postdate the gonality analyses.

A concrete reformulation for the INDEX variety $W_K=(R_{K/\mathbb Q}H_g)/\iota$: a curve $C\subset W_K$ over $\mathbb Q$
whose preimage is hyperelliptic over the $x$-line is the same as $\varphi\in K(t)\setminus\mathbb Q(t)$ with
$g\circ\varphi\in\mathbb Q(t)^\times K(t)^{\times2}$. Generically this forces $\varphi^{-1}(Z)=(\varphi^\sigma)^{-1}(Z)$
for the root set $Z$ of $g$ and every $\sigma$. Pakovich's theorem on rational functions sharing the preimage of a
finite set (2019) should then force $\varphi^\sigma=\mu_\sigma\circ\varphi$ with $\mu_\sigma$ in the finite group of
Möbius symmetries of $Z$, or a common right factor. A cocycle from an $S_n$ field into such a small group factors
through the sign character. So I expect **no rational curves of this shape beyond the diagonal**, and the live part
is curves of genus $\ge1$ in $\mathcal D$ (hyperelliptic curves of large genus with an $S_n$-orbit of maps to $H_g$,
genus-one curves with rank). *Speculation; the Pakovich step is not checked.*

**Why overlooked.** The repo's exclusions are stated for covering families, and its search for low-gonality
curves was organised as "helper curves" on the open step, not as a membership class $\mathcal D$ for points.

**First falsifiable test (write-first).** (a) Prove or refute the rational-curve exclusion above via Pakovich,
uniformly in $n$ (a decided statement either way). (b) If it holds, state the genus-one and hyperelliptic
residual precisely and test it with one rule 2(c) family: $g=C_m$, small $m$, search for hyperelliptic
$C/\mathbb Q$ of genus $\le 2m$ with a non-$\mathbb Q$-rational equivariant map to $H_m$ (finite by de Franchis,
computable). Kill: (a) refuted by an explicit non-diagonal rational curve (that would be a family of solutions,
i.e. a positive result), or (b) the residual class shown empty by a uniform argument.

**Odds / payoff.** Moderate (≈50%) of a clean decided statement on rational curves; low (≈5%) of a positive
curve. A positive curve uniform in $K$ would settle the wall for $P_{\rm Alg}$.

---

## 4. Divisor certificates: feed the drawing with 2-divisible Jacobian classes instead of one generator

**Pitch.** Every certificate in the repo asks for many conditions at one number (a "common generator"), and that is
exactly what makes the varieties of general type. Groups of points on abelian varieties are easy to come by
(odd root number plus finiteness of Sha, which the repo already uses as an external input), and doubling a point
makes square conditions hold automatically. The missing piece is a drawing theorem that accepts *several* points
at once.

**Mechanism.** For a hyperelliptic curve $y^2=G(x)$ over $\mathbb Q$ with rational Weierstrass abscissae $e_i$ and any
class $Q\in J(K)$, the Mumford polynomial $u$ of $2Q$ satisfies $u(e_i)\in c_iK^{\times2}$ for every $i$ by the
$(x-T)$ descent map. So **$2g+2$ simultaneous square conditions come for free** from any $K$-point of the
Jacobian, and $K$-points outside $J(\mathbb Q)$ exist whenever the $S_n$-isotypic root number is $-1$ (the parity
argument of [Elliptic Shifts §1](Wall-Elliptic-Shifts.md), which already uses the Dec 19 Sha-finiteness preprint by
citation). The squares are attached to a degree-$g$ divisor, not to a single element of $K$. The new mathematics
needed is a **multi-point Nearby Poles**: a drawing theorem whose hypothesis is "the norms $N_{K[x]/u}(z_j-x)$ are
squares in $K$" for enough shifts $z_j$, with $u$ of degree $g$ over $K$.

**Why unconventional.** [Rank Growth Thm RS](Wall-Rank-Growth.md) [proof-review] shows Mordell–Weil cannot put
more than two forms at **one** generator. It says nothing about a theorem whose input is a divisor. The drawing
mechanism in Nearby Poles reads one abscissa; a divisor of degree $g$ would correspond to reading $g$ abscissae
at once, e.g. via a curve through $g$ points or a symmetric-function readout.

**Prior work in repo.** Rank Growth (single generator), [Global Factors (10)](Wall-Global-Factors.md) (a
2-divisibility condition on a Jacobian class, but still for a curve point), [Cyclic Torsion](Wall-Cyclic-Torsion.md).
Grep for `Mumford` or `multi-point` in the drawing notes finds nothing of this kind.

**First falsifiable test.** Write the multi-point analogue of Nearby Poles Thm 1 for $g=2$ and attempt the proof.
Pre-registered break points: (i) the drawing needs the individual points of the divisor (then the method reduces to
the single-generator case and dies by RS); (ii) the symmetric functions of the divisor suffice (then it lives).
Time box: one session, writing only.

**Odds / payoff.** Low (≈10%). Payoff high: existence of the inputs would then follow from root numbers, a source
the INDEX itself names as on-topic.

---

## 5. Transcendental uniformity: the RD meta-wall does not cover $P$'s analytic steps

**Pitch.** The only general reason the project has for believing that no single formula solves all polynomials is
an algebraic one (resolvent degree). PowerPoint is not algebraic: it measures arc lengths, inverts them, and uses
sine and exponentials. Hermite solved the quintic with elliptic modular functions for exactly this reason. The
project has looked for such a formula and found specific missing pieces; some of those findings are older than
newer positive results in the repo and should be re-checked.

**Mechanism.** [Wall-Arith](Wall-Arith.md) l. 30–31 states that the transcendental primitives are **out of
scope** of the generic-point transfer, and [Wall-RD](Wall-RD.md) repeats this for Theorem W. A uniform
(L0) $P$-construction is an analytic superposition of functions of bounded arity built from $P$'s operations.
The relevant obstruction is therefore the **analytic** form of Hilbert's 13th problem for algebraic functions,
which is open in the literature (Arnold–Shimura's survey; Vitushkin's entropy argument covers generic analytic
functions, not algebraic ones) [recalled, check before citing]. So **no known theorem, even conditional,
excludes a uniform transcendental $P$-construction**.

Concretely, [Z9 §4](Z9.md) blocks the Umemura route at: (U1) no drawable curve has the target as branch locus,
(U2) no complete genus $\ge2$ periods, (U3) no Abel–Jacobi inversion, (U4) no theta evaluation. Since then:
[Power Periods](../generalization/POWER-PERIODS.md) [proof-review] gives full period matrices in every genus (CM
family) and so partly contradicts (U2) as stated; [Modular Values](../generalization/MODULAR-VALUES.md)
[proof-review] evaluates modular forms at $\tau$ with $j(\tau)\in P$, beyond Z9's "only $\theta_3^2=2K/\pi$";
[Sextic Abel](../generalization/SEXTIC-ABEL.md) gives a holomorphic genus-two integral; `offset` and `box_*`
are now constructors. My own check of (U1): arc-length speeds are norms $x'^2+y'^2=(x'+iy')(x'-iy')$, so a real
root can never be a branch point, but the target can enter as $f(it)$, i.e. hodograph $x'+iy'=f(it)$, which needs a
drawable polynomial curve of degree $n+1$; only the cubic Bézier is available, so (U1) still blocks [my check,
consistent with Z9].

**Why overlooked.** It was examined (G1, H4, W3, Z9) and closed route by route; the meta-level point that RD does
not apply was recorded but not turned into a search for the operation that would beat it.

**First falsifiable test.** A refreshed (U1)–(U4) table against the current constructors, then one concrete target:
the degree-35 auxiliary of [Legendre Shears §5](../generalization/LEGENDRE-SHEARS.md), which has **exactly one real
root**. On the set of polynomials with one real root, that root is a single-valued real-analytic function of the
coefficients, so there is no real monodromy to obstruct an analytic readout (e.g. as the unique crossing of two
drawable transcendental curves whose shapes depend on the coefficients). Kill: a proof that every $P$-readout of
bounded arity on that locus is algebraic of bounded RD (would be a genuinely new no-go covering transcendental
steps), or (U1) re-established for every current constructor.

**Odds / payoff.** Low (≈5%) for a construction; moderate (≈30%) for a new decided statement about transcendental
uniform constructions, which the ladder ([PLAN-wall §2.2](PLAN-wall.md)) currently lacks.

---

## 6. Parametric extensions: decide the INDEX target rigorously via Riemann–Roch

**Pitch.** The INDEX target can be restated as "the input field shows up in a specific, explicit list of number
fields built from one curve". There is a modern theory (Dèbes, König, Legrand, Neftin) of when such lists contain
*every* field with a given symmetry. Applying it could prove, unconditionally, either that the current target
must fail for some input (cheaply ending the line) or reveal the structure that would make it work.

**Mechanism.** With $m\ge n-1$, the curve $H_\delta:\delta y^2=g(x)$ has genus $g_H=m/2-1$ and $n\ge2g_H+1$, so
by Riemann–Roch every class in ${\rm Pic}^n(H_\delta)(\mathbb Q)$ carries a linear system $\mathbb P^{n-g_H}$ of
degree-$n$ divisors. A point $a\in K$ with $g(a)\in\delta K^{\times2}$ is exactly a degree-$n$ divisor with residue
field $K$. Explicitly: $\delta B(x)^2-g(x)=F(x)G(x)$ with $\deg B\le n-1$, $F$ of degree $n$ defining $K$. So the
admissible $K$ are the specializations of countably many rational families (indexed by $\delta$ and Mordell–Weil
classes) of dimension $n-g_H=(n+3)/2$ for $m=n-1$. This exceeds the Buhler–Reichstein lower bound $\lfloor n/2\rfloor$
for the essential dimension of $S_n$, so dimension alone does not forbid every $S_n$ field appearing. Versality
over all fields fails (no nonconstant equivariant map from a linear representation into $H^n$, since $g_H\ge2$),
which matches [Wall-Arith](Wall-Arith.md); **parametricity over $\mathbb Q$** is the open, decidable-looking question.

**Prior work in repo.** Parametricity appears for trinomial covers ([P1′](P1prime.md) l. 175–224,
[Wall-Loop](Wall-Loop.md) l. 40, [Z7](Z7.md)), never for this divisor family. Grep for `Riemann.Roch` together with
$H_m$ finds only [Quadratic Completion](Wall-Quadratic-Completion.md) l. 241, which moves the base, not the field.

**First falsifiable test.** Apply the branch-cycle / inertia-type obstructions of König–Legrand–Neftin to one
component family. Kill (of the INDEX target): an inertia or ramification type that every $S_n$ field with odd
squarefree discriminant can have but no specialization of the family can; that would be an unconditional scoped
negative. Survival: a structural reason the family is parametric on the required class. Time box: one reading
session plus one writing session.

**Odds / payoff.** Moderate (≈35%) of an unconditional negative for the fixed-$g$ target; this is the rigorous
counterpart of direction 1 and decides whether to keep the current assignment.

---

## 7. Use the CM structure of the assignment's own curve

**Pitch.** The curve in the current assignment, $y^2=C_m(x)$, is secretly a quotient of a Fermat-type curve, so
its arithmetic is unusually computable. That makes it possible to *decide*, field by field, whether the needed
number exists, and to search for it with methods far stronger than enumeration.

**Mechanism.** With $x=z+z^{-1}$, $C_m(x)=z^m+z^{-m}$ (induction on $C_{2d}=C_d^2-2$), so
$H_m\cong\{Y^2=Z^{2m}+1\}/(Z\mapsto Z^{-1},Y\mapsto YZ^{-m})$ [exact, by hand]. Hence ${\rm Jac}(H_m)$ is a quotient
of a Fermat Jacobian and has CM by subfields of $\mathbb Q(\zeta_{4m})$ (Koblitz–Rohrlich). Its $L$-functions over
$K$, twisted by the standard representation of $S_n$, are Hecke-character $L$-functions times Artin factors, so
analytic ranks over $K$ are computable, and Chabauty–Coleman over $K$ (or restriction-of-scalars Chabauty) becomes
practical. This is a tool, not a route: it gives the empirical arm of directions 1, 3, 6 a rigorous decision
procedure for small $K$, and it finds the sporadic point when it exists.

**Different from repo.** [Ampleness Ladder Prop SP](Wall-Ampleness-Ladder.md) excludes CM/Fermat curves
dominating the *target's* curve $C_f$. Here the CM curve is the *helper* curve; nothing excludes using its
structure. Grep finds no note that identifies $H_m$ as a Fermat quotient.

**First falsifiable test.** Confirm the quotient map and the CM type for $m=8$; compute the rank of
${\rm Jac}(H_{8,\delta})(K)$ for one totally real $S_9$ field and a few $\delta$; run Chabauty if the rank is small.
Kill: ranks too large for Chabauty in every case tried (then the tool is impractical and the idea stops).

**Odds / payoff.** High odds as a tool (≈70%); low direct payoff for the wall, high indirect payoff as the
decision procedure the other directions need.

---

## 8. Automation that changes how research is done

**Pitch.** Two pieces of software would change what the project can do: a Lean pipeline that turns any found
certificate into a machine-checked membership proof, and an explorer that builds thousands of random PowerPoint
constructions and flags outputs with surprising algebraic structure.

**Mechanism.**
- **(8a) Certified pipeline.** Formalize [Nearby Poles Thm 1](Wall-Nearby-Poles.md) (audited) and the
  [Scalar Norms](Wall-Scalar-Norms.md) + [Relative Tests](Wall-Relative-Tests.md) chain (proof-review) so that a
  certificate (rational data) produces `PConstructible s` automatically. This removes the audit bottleneck that
  [AGENTS §3.1](../../AGENTS.md) "limit unaudited dependencies" keeps flagging, and makes any search result in
  directions 1–3 immediately a [Lean] fact.
- **(8b) Construction explorer.** Sample random construction DAGs from the constructors in
  [Defs](../../Pptc/Defs.lean) (including `offset`, `box_*`, `arc_of_length`, `text`) with small rational settings,
  evaluate numerically to high precision, detect algebraic outputs with LLL/PSLQ, and record degree and Frobenius
  cycle types. Purpose under rule 2(c): find an engine with unexpectedly many dials or an unexpected small
  Galois group in a family, which would point to uniform structure. No such tool exists in the repo (grep for
  `random construction|enumerat.*construction|program search` finds nothing; H4 used LatticeReduce for minimal
  polynomials of hand-chosen values only).

**Prior work.** Lean formalization was parked ([IDEAS](ledger/IDEAS.md) Lead G; [Front 6](ledger/FRONTS/lean-queue.md)).
This proposal is narrower: only the chain the current route depends on. Unparking needs the user's decision.

**First falsifiable test.** (8a) State the Lean theorem for Nearby Poles Thm 1 in `Scratch/` and check that its
hypotheses match the paper statement (catches mis-stated hypotheses, the risk §3.1 worries about). (8b) A one-hour
prototype over depth-≤4 DAGs; kill if every detected algebraic output lies in an already catalogued family.

**Odds / payoff.** (8a) high odds, moderate payoff. (8b) low odds of a discovery (≈10%), but it is the only
experimental style the repo has not used, and its cost is small.

---

## 9. Considered and dropped (with reasons)

| Idea | Why dropped | Evidence |
| --- | --- | --- |
| o-minimal / Pfaffian definability to separate $P_{\rm Alg}$ from $\mathbb R_{\rm alg}$ | every real algebraic number is 0-definable in the real field, so definability cannot separate; Khovanskii bounds count real solutions per format, not degrees, and parameters range over $P$ | [W3](W3.md) l. 223–228, [G1](G1.md) l. 215 |
| Kolmogorov-complexity / counting disproof | description length of a degree-$n$ polynomial is $\asymp n\log H$, matching construction counts; no gap | my estimate |
| Points over transcendental $F\subseteq P$, then descend | over $\mathbb Q(\pi)$ a point is a rational curve (excluded); over genus-one function fields, double covers already have dense $P_{\rm Alg}$ points, so transcendence adds nothing beyond direction 3 | [Infinite Bases](Wall-Infinite-Bases.md) Thm I, [Nearby Poles](Wall-Nearby-Poles.md) l. 375 |
| Residue / contour integral reformulation ($P_{\rm Alg}=\mathbb R_{\rm alg}$ iff $\frac1\pi\int_{\mathbb R}R\,dt\in P$ for $R\in\mathbb Q(t)$) | equivalent restatement (rule 7); arc lengths only produce residues at points at infinity of drawable curves, and the drawable closed curves with rational speed are circles and their offsets | my check; [Offset-Length Cancellation](../generalization/OFFSET-LENGTH-CANCELLATION.md) |
| Kolmogorov–Arnold superposition with drawable 1-variable functions | the inner functions must be non-smooth; drawable functions are piecewise analytic (Vitushkin) | standard |
| Heegner/CM points on modular or Shimura curves mapping to the target's curve | excluded for groups $\supseteq A_D$, $D\ge6$ | [Ampleness Ladder Prop SP](Wall-Ampleness-Ladder.md) |
| PAC/PRC transfer for $P$ or $\mathbb Q^{\rm solv}$ | same wall in another form | [Triage-Fi-PAC](Triage-Fi-PAC.md) |
| Hermite–Klein elliptic resolvents in all degrees | elliptic division values only give ${\rm PSL}_2(p)$ composition factors | [H4](H4.md) §0.4 |

## 10. Ranked shortlist

1. **Direction 1 (count before you classify).** Cheapest and most decision-relevant: it says whether the current
   assignment is heuristically viable at all, and if so it opens a counting/sieve route that the repo has never
   used. One session, mostly writing.
2. **Direction 2 ($K$-adapted helpers, inert discriminants).** The constructive follow-up to 1. It uses a freedom
   already present in an audited-in-part theorem (the choice of $g$) and a zero-cost observation in Relative
   Tests (3). If 1 says "divergent", this is where the point should be found.
3. **Direction 3 (non-covering curves with dense $P$-points).** The cleanest *uniform* question left on the node,
   untouched by the covering-family no-gos, and it enlarges the target class with the unbounded-degree engines.
   Its first step (rational curves via Pakovich) ends in a decided statement either way.

Best bet outside the current framing: **direction 5**, because it is the only all-degree strategy that no known
theorem excludes, even conditionally; its first test (the one-real-root degree-35 auxiliary) is concrete and lies
in the separate degree-11/12 track, so it is not subject to the wall gate.
