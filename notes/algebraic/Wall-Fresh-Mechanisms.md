# Fresh eyes on the square-certificate wall: the five suggested mechanisms decided, the 2-adic/Pythagorean route closed, three new proposals

2026-12-23 · Claude Code (subagent: fresh eyes) · Front 4 · [proof-review]

Notation as in [Nearby Poles](Wall-Nearby-Poles.md) and [Certificate](Wall-Offset-Certificate.md), with the 2026-12-22 names:
$P$ = all PConstructible reals, $P_{\rm Alg}=P\cap\overline{\mathbb Q}$. Standing data: $F\subseteq P$ closed under positive square
roots (so $F$ is Euclidean and $F(i)$ is quadratically closed), $s$ real algebraic, $n=[F(s):F]$, $K=F(s)$, $f$ the monic minimal
polynomial, $Q_\zeta(X)=(X-\zeta)(X-\bar\zeta)=(X-p)^2+q^2$ for $\zeta=p+iq\in F(i)\setminus F$. "Honest" means $Q_\zeta(s)\in K^{\times2}$.
New statements are [proof-review]; identities are checked in `scripts/WALL_fresh_identities.py` (output `.out`) [exact].
No Lean. No per-instance computation.

## 0. Gate and summary

**Uniform statement.** (SCP) For every $F\subseteq P$ and every $K=F(s)$ with group $\supseteq A_n$, some generator of $K$ carries
$n-3$ honest positive definite forms over some $F'\subseteq P$. By Nearby Poles Thm 1 (audited) this suffices; over $F=P$ it is
equivalent to the wall (Certificate Thm P).

**Outcomes registered before work.** Each suggested mechanism (a)–(e) either produces forms for every $K$ (moves SCP) or is
settled by a scoped no-go (removes a candidate). Pre-registered failure for the main attempt (route (e), §4): the 2-adic smallness
of $P$ concerns abelian varieties with $P$-rational 2-torsion only, while $J_f[2]$ is irreducible; and Pythagorean-type properties
of $P$ are the wall itself. **That failure occurred**, in decided form.

**Results.**
1. §1: one-line map of the mechanisms already tried.
2. §2: (a) closed (Lemma ER with G0 for families; Witness Traces T2 for entangled witness towers). (b) and (d) are exact
   reformulations (Joukowski description; norm torus = Witt torsion). (c) closed in the offset-crossing framework (Prop. C):
   composita are free, Möbius transfer is a bijection, forms at non-Möbius-related generators cannot share columns.
3. §3: three proposals (odd-torsion witnesses; transcendental generic points; more moving columns), each with its decisive test.
   The third is closed by toolkit inventory; the first is heuristically dead with a named exact test; the second reduces to the
   R5 tower question.
4. §4, the attempt, route (e): **Theorem B** (via Becker): wall $\iff P_{\rm Alg}$ hereditarily Pythagorean $\iff
   \mathrm{Gal}(P_{\rm Alg}(i))$ abelian $\iff p(P_{\rm Alg}(X))=2$; and a finite real extension $K\ne P$ is never Pythagorean.
   **Lemma W**: every trace-form transfer of the honesty class is hyperbolic over $P$. **Prop. J** (odd $n$): honest $\iff
   R_\zeta\in2J_f(F)$; for $s\notin P$ each class of $J_f(F)/2J_f(F)$ carries at most $n-2$ real points, so the group is infinite;
   odd torsion is honest; no abelian variety with finite $A(F)/2A(F)$ is odd-isogenous to $J_f$. **Scoped no-go:** route (e) has
   no leverage short of the wall (§4.5).

**Not done.** No form is produced for any input; no target moves. The wall map is unchanged except that candidates (a)–(e) are
removed with the scopes stated.

## 1. Map of mechanisms already tried (one line each)

| Mechanism (file) | Closing note | Scope |
| --- | --- | --- |
| Solvable shift certificates (`Wall-Offset-Ampleness.md`) | $3D-10$ solvable shifts suffice (with Nearby Poles) | open as (A4)/(A5); special points excluded (Prop. SP, `Wall-Ampleness-Ladder.md` §2) |
| Form surface, Thm P (`Wall-Offset-Certificate.md`) | over $P$ equivalent to the wall; G0, L, BDELU | no rational/elliptic curves, no curves of degree $<D$, no low-gonality covering families |
| Kummer structure (`Wall-Offset-Kummer.md`) | $S_f\cong{\rm Sym}^2C_f/V$; Thm W degree bounds | curves only; §7.3 (2-descent) is answered over Euclidean bases in §4 below |
| Offset Gonality (`Wall-Offset-Gonality.md`) | no curves of gonality $\le D$ except sign lines | $D\ge28$; pencils of Moving Line for $D\ge96$ |
| Offset Towers (`Wall-Offset-Towers.md`) | single steps of degree $\ge D$ needed; aux. covers need $e(d-1)\ge L_D$ | isolated choices and unbounded towers open (R5 loop) |
| Reciprocal Sections/Extensions, Square Sections, Double Offsets | positive constructions for special classes; descending conjugate drawings $\iff$ wall (RE Thm D) | (RD$_f$) excluded for $n\ge26$ (`Wall-Reciprocal-Lift.md` §§1–3) |
| Nearby Poles Thm 1 (audited) | $n-3$ honest pd forms at one generator draw $s$ | the only drawing engine for SCP; $\le n-2$ real, $\le2(n-4)$ nonreal shifts if $s\notin P$ |
| Reciprocal Lift + Audit-RL-4 | one orbit of $k$ forms; product square only | fixed $u$: finite census |
| Joint Witness | formula search retired | thin sets; unbounded arithmetic choices open |
| Elliptic Shifts Thm 1 | two shifts by rank parity + Sha (external Lean proof) | open step (CV$_K$) |
| Cusp Engines Thm T | radical engines impose power-class coincidences only | (B-ar) |
| Joint Variety / Joint Families | general type; no rational/elliptic families (Thm U, E) | points stay possible |
| Governing Field Thm GF | density methods work only on generically vanishing families | none at a fixed generator |
| Helper Nodes / Helper Gonality | family route confined (nodal strata, weight bounds) | high weight, rigid helpers open |
| Odd Narrow / Odd Towers General | odd $h^+$: honest = projective; Prop. E; Lemma F | break point (HJ) |
| Quadratic Layer (R-c) | finite at each generator, family-free | stopped |
| Entry-Steps Thms A, C (audited) | witness collapse; entry step degree $\ge n$ | two arenas left |
| Witness Traces Thm T | trace field inside every witness field | Arena E retired (Cor. T2/T3) |
| RD meta-walls (`Wall-Arith.md`, `Wall-Ladder.md`) | base-agnostic proofs excluded | conditional on RD unbounded |
| L1, A5, H (`Wall-L1.md`, `Wall-A5.md`) | specialisation exact; one-variable nodes are bottom rungs | arithmetic residue |
| Wall-Sym, Wall-Members | target class: one root of each totally real $S_d$ over $\mathbb Q$, $d\ge m$ | member choice = points on curves |
| Isaacs Thm I; Tschirnhaus, Chebyshev Moment, Engine S Conductor | decisive steps; one-step exclusions | single steps (W1) |

## 2. The suggested candidates (a)–(d)

### 2a. (a) Trinomial engines of all degrees inside witness towers: closed

*Entangled witness towers.* If $\sqrt{Q(s)}\in E(s)$ for a field $E\subseteq P$, the trace field lies in $E$, and for totally real
$f$ it lies in $P$ iff the $O$-roots do (Witness Traces Cor. T2). A trinomial step that produces the witness therefore already
contains the target. Nothing to add.

*Families.* **Lemma ER (engine rationality).** Every engine in `ledger/FRONTS/engines-and-ppt-primitives.md` §1 is a polynomial
$E(x;d_1,\dots,d_k)$ of degree 1 in some dial $d_{j_0}$, with coefficient nonzero on the engine's domain: the constant term of a
degree-$\le8$ polynomial, $b$ in $x^N+ax+b$, $c$ in $T_p+aT_q+c$, $E$ in Engine S
($A\cos p\theta+\dots+E$), the constant of $x^D=$ cubic/quartic, a control point of a Bézier in a Bézier crossing (the crossing
equations are linear in each control point). So $\{E=0\}$ is birational to $\mathbb A^k$ (coordinates $x$ and $d_j$, $j\ne j_0$),
and a tower whose dials are free parameters has a purely transcendental function field over the base. *Proof:* solve for
$d_{j_0}$; induct on the steps. $\square$

**Corollary.** A free-dial engine family (any degrees, trinomials included) gives a rational map from a rational variety to
$S_f$, whose image is a point or lies in $\ell_0$ and its sign translates (G0). So no family of this kind supplies positive
definite forms. Dependent dials (functions of earlier outputs) give arbitrary function fields; these are the tower cases
(Offset Towers, R5) and the isolated choices (B-ar), already on the map. **Scope:** families with free dials; pointwise dial
choices are not touched.

### 2b. (b) Special generators: exact reformulation

$Q_{p,q}$ is honest at $t$ iff $t\in H_{p,q}:=p+q\,X(K^\times)$, $X(u)=(u-u^{-1})/2$ (identity (1) of the script; conversely
$w^2=(t-p)^2+q^2$ gives $u=(w+t-p)/q$). So the generators carrying $m$ given forms are $\bigcap_jH_{p_j,q_j}$, i.e. the $K$-points
of the curve of Lemma F ([Odd Towers General](Wall-Odd-Towers-General.md); genus $1+2^{m-1}(m-2)$), and with varying forms the
joint varieties. The odd maps $X(u)\mapsto X(u^m)$ move the generator and keep the form.

**Lemma S (no symmetric generators).** For $n\ge6$ and group $\supseteq A_n$, no nontrivial Möbius map preserves the set of
roots of $f$. *Proof.* The finite group $\Gamma$ of such maps acts faithfully on the roots and is normalised by the Galois image
$G\supseteq A_n$. So $\Gamma\cap A_n\trianglelefteq A_n$. $\Gamma\supseteq A_n$ is impossible, since a finite Möbius group has order
$\le\max(2n,60)<n!/2$. Hence $|\Gamma|\le2$, and a normalised subgroup of order 2 is centralised by $A_n$, so it is trivial. $\square$

So no generator is special by symmetry; "special" can only mean arithmetic membership in $\bigcap H_{p_j,q_j}$.

### 2c. (c) Forms at different generators or over different fields: closed in the offset-crossing framework

**Prop. C.**
- (C1) *Composita are free.* Forms honest over $F_1,F_2\subseteq P$ at the same $s$ are honest over $F_1F_2$. If
  $[F_1F_2(s):F_1F_2]=d<n$, Nearby Poles needs only $d-3$ forms, and $d\le8$ gives $s\in P$ directly.
- (C2) *Möbius transfer.* For $g=(aX+b)/(cX+d)\in PGL_2(F)$, $Q_{p,q}$ is honest at $g(s)$ iff
  $R(X)=(aX+b-p(cX+d))^2+q^2(cX+d)^2$ is honest at $s$ (identity (5)). $R$ is a positive multiple of a positive definite form
  (leading coefficient $>0$, discriminant $-4q^2(ad-bc)^2$). This is a bijection between honest pd forms at $g(s)$ and at $s$.
- (C3) *No pooling across non-Möbius generators.* In a crossing of two offset curves, each support column is a function of its
  curve's slope parameter $T$, and its value at the crossing slope must lie in $K$; so every form column is honest at that slope.
  An affine map of the plane acts on slopes by a Möbius map. The rank-$\le2$ placement of Nearby Poles §2 needs the two curves to
  share $m=n-3$ columns, hence forms at Möbius-related slopes, which (C2) identifies with forms at one generator. Without shared
  columns the placement is $\det(B_1-(1+\lambda)B_2)=0$ for unrelated $N\times N$ matrices, a degree-$N$ equation with no reason
  to factor ($N=n-1\ge8$).

**Scope.** (C3) covers two-curve offset crossings with support-function columns (all of Nearby Poles). It does not cover a
drawing mechanism built on other curve operations; none is in the toolkit (§3, N3).

### 2d. (d) Norm torus / Hilbert 90: exact reformulation

**Lemma D.** $Q_\zeta$ is honest iff $[s-\zeta]=0$ in $G_K:=K(i)^\times/(K^\times K(i)^{\times2})\cong T(K)/T(K)^2$,
$T=R^1_{K(i)/K}\mathbb G_m$, and $G_K\cong\Sigma_2(K)^\times/K^{\times2}$ via the norm. Real $\zeta$ map to $0$; the map is
Möbius-equivariant. *Proof.* Hilbert 90 for $K(i)/K$: if $N(s-\zeta)=b^2$ then $(s-\zeta)/b=v/\bar v=v^2/N(v)$. $\square$

$G_K=0$ iff $K$ is Pythagorean, so (d) feeds directly into §4 and adds nothing else.

## 3. Proposals of genuinely different positive mechanisms

**N1. Odd-torsion witnesses with a moving generator ($n$ odd).**
- *Uniform statement.* Every totally real $S_n$ field $K$ has a generator $t$ with $n-3$ positive definite classes $R_\zeta$ of odd
  order in $J_{f_t}(P)$ (Prop. J3 then makes them honest).
- *Why it might work.* Odd torsion is 2-divisible for free: no rank, character or Sha input. Generators of $K$ modulo $PGL_2$
  dominate $M_{0,n}$ over $\bar P$, so fixed-curve finiteness (Raynaud on $W_2$; $J$ simple by Zarhin) does not bound the
  supply over all generators. Example: $f=a^2-cQ^m$ with $m=(n+1)/2$ odd, $c>0$ makes $Q$ honest, since
  $Q(s)=\big(a(s)/(\sqrt c\,Q(s)^{(m-1)/2})\big)^2$.
- *Obstacle (heuristic).* An $m$-torsion pair is a Pell identity $a^2-fb^2=cQ^m$, $\deg b\le m-(n+1)/2$. The locus has dimension
  $3+(n-1)/2$ among monic $f$, i.e. codimension $(n-5)/2$ in moduli. $k$ simultaneous forms have expected dimension
  $(n-3)-k(n-5)/2$, so $k\le2+4/(n-5)$, far below $n-3$. Heuristics are not evidence (Odd Towers General, Remark H), so this
  is not a closure.
- *Cheapest decisive test.* Exact elimination (msolve/Singular, rule 2(c), one hour) of the system "four odd-torsion pd classes"
  for $n=9$, $m\le9$, expected empty. A non-empty component with $S_9$ monodromy would show excess intersection and open the
  route; emptiness closes it for $n=9$ only (drift stop applies).

**N2. Transcendental generic points (pointer for the transcendental-primitives subagent).**
- *Uniform statement.* If $S_f$ has a positive definite $P$-point whose coordinates have transcendence degree $\ge1$, built by a
  tower that is algebraic over the field of the transcendental values used, and these values are algebraically independent,
  then $s\in P$.
- *Why.* Specialise the transcendental values to nearby rationals. Simple real roots persist, and the tower specialises to a tower
  of the same shape ([L1](Wall-L1.md) Lemma B, Thm D). This gives infinitely many positive definite $P_{\rm Alg}$-points, hence $n-3$
  forms. [proof-review, sketch.] Without independence the specialisation needs $P_{\rm Alg}$-points on the relation variety.
- *Consequence.* Transcendental primitives help SCP exactly when they draw the generic point of a curve on $S_f$ by a tame tower.
  Kobayashi–Ochiai rules out a nondegenerate entire map $\mathbb C^2\to S_f$, since $S_f$ is of general type. Offset Gonality and
  Offset Towers bound tame curves in their ranges. So N2 reduces to R5.
- *Cheapest decisive test.* Do the toolkit's transcendental curve operations change the gonality inventory on $S_f$? Offset
  Gonality Thm 1 already says no for single steps when $D\ge28$.

**N3. More moving columns (lower the demand $n-3$).**
- *Idea.* $k\le8$ pole-dependent columns would give a degree-$k$ placement equation inside the degree-$\le8$ rule, and lower the
  demand to $n-1-k$.
- *Decided negative by inventory.* Linearly free pole columns per toolkit curve are at most 2:
  - cuspidal cubic Bézier: $g_z,k_z$;
  - affine parabola: $(T-z)^{-1}$;
  - affine images of $y=x^{k/(k-1)}$: support $\propto(c+dT)^k(a+bT)^{1-k}$, whose polar coefficients lie on a cone
    (e.g. $\gamma_2^2=\tfrac83\gamma_1\gamma_3$ for $k=4$), not on a linear space;
  - a general cubic Bézier: support involves $\sqrt{D(T)}$, a form column that needs honesty.
- Offsets add exactly one $\sqrt{Q_A}$ column each. This matches Nearby Poles' remark "three pole-dependent columns would cut to
  $n-4$". It would be exception-shaving anyway (§0.1).

## 4. The attempt: route (e), honesty from the 2-adic and real structure of $P$

Mechanism: use that $P$ is Euclidean, that $P(i)$ is quadratically and radically closed, and that $A(P)/2A(P)$ is small for
split 2-torsion, to force $Q(s)\in K^{\times2}$ without producing points one by one.

### 4.1 Theorem B (Pythagorean form)

**Cited (Becker 1978; stated as Thm 6.4 and Thm 6.1 in Becher–Daans–Grimm–Manzano-Flores–Zaninelli, arXiv:2302.11425, read
in the source).** For a real field $K$ the following are equivalent: $K$ is hereditarily Pythagorean; every finite nonreal
extension contains $\sqrt{-1}$; $\mathrm{Gal}(K(\sqrt{-1}))$ is abelian. Moreover $p(K(X))\le2$ iff $K$ is hereditarily
Pythagorean ($K$ real).

**Theorem B.**
1. If $K/P$ (or $K/P_{\rm Alg}$) is a finite real extension and $K$ is Pythagorean, then $K=P$ (resp. $P_{\rm Alg}$).
2. The wall $\iff P_{\rm Alg}$ hereditarily Pythagorean $\iff\mathrm{Gal}(P_{\rm Alg}(i))$ abelian $\iff p(P_{\rm Alg}(X))=2$.

*Proof.*
1. In a Pythagorean field every nonzero sum of two squares is a square, so every positive definite $Q$ over the base is honest.
   Take $n-3$ distinct ones and apply Nearby Poles Thm 1. (If $K\ne P$ then $n\ge9$, since real roots of degree $\le8$ lie in $P$.)
2. $P_{\rm Alg}(i)$ contains all roots of unity and is radically closed: real $m$-th roots of positive elements, and $\cos(\theta/m)$
   by the Chebyshev engine. So it has no nontrivial abelian (Kummer) extension. Then $\mathrm{Gal}(P_{\rm Alg}(i))$ abelian $\iff$
   it is trivial $\iff P_{\rm Alg}$ real closed. The other equivalences are Becker's theorem. $\square$

**Scope.** This decides every argument that derives honesty from a Pythagorean or "sums of squares" property of $P$ or of
$K=P(s)$: such a property is the wall itself (part 2), or holds only for $K=P$ (part 1). It says nothing about producing
specific forms. For $P$ with transcendentals the same argument gives "hereditarily Pythagorean $\iff$ real closed", which is
stronger than the wall.

### 4.2 Lemma W (trace forms are blind)

Honesty is $\langle1,-Q(s)\rangle=0$ in $W(K)$. This element has signature 0 at every ordering, so it is torsion. $W(P)\cong\mathbb Z$
(signature), because $P$ is Euclidean. So the Scharlau transfer of $\langle1,-Q(s)\rangle$ along any nonzero linear functional is
hyperbolic over $P$, for every positive definite $Q$. **No trace-form or transfer invariant over $P$ detects honesty.** The
torsion group $W_t(K)$ vanishes iff $K$ is Pythagorean (back to 4.1).

### 4.3 Prop. J (2-descent over Euclidean bases, $n$ odd)

Let $H:y^2=f(x)$, $J=J_f$, $\infty$ the point at infinity, and $R_\zeta=[(\zeta,\eta)+(\bar\zeta,\bar\eta)-2\infty]\in J(F)$ with
$\eta\in F(i)$, $\eta^2=f(\zeta)$. The $x-T$ map $\delta:J(F)/2J(F)\to K^\times/K^{\times2}$ is injective for odd $n$ (Schaefer,
J. Number Theory 51 (1995); the cohomological proof works over any field of characteristic 0, since
$J[2]\hookrightarrow R_{K/F}\mu_2$ splits for odd $n$). This is Certificate Remark 2.4, lifted to $F$.

- **(J1)** $Q_\zeta$ honest $\iff R_\zeta\in2J(F)$. Indeed $\delta(R_\zeta)=Q_\zeta(s)$ (identity (4)).
- **(J2)** Let $s\notin P$. For $x\in F$ with $f(x)>0$ put $P_x=(x,\sqrt{f(x)})$. Each class of $J(F)/2J(F)$ contains at most
  $n-2$ of the points $[P_x-\infty]$. Hence $J(F)/2J(F)$ is infinite.
  - *Proof.* Suppose $x_1,\dots,x_k$ lie in one class. Then $(x_j-s)(x_1-s)\in K^{\times2}$. With $t=1/(s-x_1)$ and
    $w_j=1/(x_j-x_1)$, $(x_j-s)(x_1-s)=(s-x_1)^2(x_j-x_1)(w_j-t)$ (identity (2)), and $x_j-x_1\in\pm F^{\times2}$. So
    $\pm(t-w_j)\in K^{\times2}$, and $w_2,\dots,w_k,\infty$ are $k$ real projective shifts of the generator $t\notin P$.
  - Nearby Poles §4 allows at most $n-2$ (its Möbius step is identity (3)). There are infinitely many $x\in F$ with $f(x)>0$,
    since $f$ is monic of odd degree. $\square$
- **(J3)** If $R_\zeta$ has odd order $m$, then $R_\zeta=2\cdot\tfrac{m+1}2R_\zeta\in2J(F)$, so $Q_\zeta$ is honest.
- **(J4)** Let $s\notin P$, and let $A/F$ be an abelian variety with $A(F)/2A(F)$ finite. Then there is no isogeny $\psi:A\to J$
  of odd degree $d$. *Proof.* From $\psi\hat\psi=[d]$ and $1=ad+2b$ we get $J(F)=\psi(A(F))+2J(F)$, so $J(F)/2J(F)$ would be finite,
  contradicting (J2). $\square$
- **Lemma E.** If $F$ is Euclidean and $A[2]\subseteq A(F)$, then $A(F)/2A(F)\hookrightarrow(F^\times/F^{\times2})^{2\dim A}$ has
  order $\le2^{2\dim A}$. This is the coordinator's "$E(P)/2E(P)\le(\mathbb Z/2)^2$". For $J_f$, $J_f[2]$ is the irreducible
  sum-zero module of $A_n$, so the lemma does not apply, and by (J4) no odd isogeny can make it apply.

### 4.4 Where the free 2-divisibility is

The Euclidean structure gives 2-divisibility for free in only two places:
- points of abelian varieties with split 2-torsion (Lemma E), which by (J4) never reach $J_f$ while $s\notin P$;
- odd torsion (J3), which is proposal N1.

The real points of $H$ give, after one Möbius step, real shifts at another generator; (J2) shows that they spread over infinitely
many classes. So 2-descent over $P$ can prove finiteness of nothing that would help: "$J_f(P)/2J_f(P)$ finite" already implies
$s\in P$ by (J2). This answers [Kummer](Wall-Offset-Kummer.md) §7.3 for Euclidean bases. Over $P$ the twist count asked
there is moot: if $s\notin P$, all positive definite $P$-points of $S_f$ together give at most $n-4$ forms (Nearby Poles),
whichever twists carry them. By (J2), the real points of $H$ spread over infinitely many classes.

### 4.5 Verdict on route (e)

**Scoped no-go, decided.** Every argument that forces honesty from the field structure of $P$ alone falls under one of the
following, and none produces forms:
- Pythagorean or sums-of-squares properties (Theorem B): the wall itself;
- Witt and trace invariants (Lemma W): blind to honesty;
- 2-descent finiteness or transfer of Euclidean 2-divisibility (Prop. J): equivalent to $s\in P$, or impossible for $s\notin P$.

**Scope.** It covers arguments that do not construct specific points. It does not cover:
- odd-torsion points (N1);
- arithmetic choices over subfields (Arena B);
- anything over $M$ or $M_8$.

There is no smaller break point: the route ends at the SCP itself.

## 5. What is new, errors found, next

**New relative to the repo.**
- Theorem B: the Becker connection. "Hereditarily Pythagorean" does not occur in the repo before this note.
- Lemma W.
- Prop. J2–J4 and Lemma E: the 2-descent picture over Euclidean bases. J1 is Remark 2.4 lifted.
- Lemma ER and its corollary.
- Lemma S.
- Prop. C3, the scope of pooling.
- Proposals N1–N3 with their tests.

**Errors or gaps found.** None of substance. Two stale counts:
- `Wall-Offset-Kummer.md` §2 (Distance form) still uses $n-2$ points and "at most $n-3$" (Ampleness Lemma 2). After Nearby Poles
  the numbers are $n-3$ and at most $n-4$.
- `Wall-Sym.md` Cor. S3 says $\deg_Yh$ is "at least $d_k$". Reducing the target class to other infinite degree sets (odd degrees,
  primes, multiples of $N$) would need the exact degree. Do not read Cor. S3 as allowing that.

**Next step (recommended).** Run the N1 test: exact elimination of "four odd-torsion pd classes" at $n=9$, time-boxed to one
hour. Otherwise return to Arena B with a named arithmetic mechanism. Do not reopen (a)–(e).
