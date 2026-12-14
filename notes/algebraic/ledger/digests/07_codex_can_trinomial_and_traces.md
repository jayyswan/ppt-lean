# Digest 07 — Codex `2026-12-12_can` (Part A): trinomials, decisive curves, trace systems

**Source.** `notes/imports/codex-2026-12/workspaces/2026-12-12_can/outputs/`, files `HANDOFF.md`,
`decisive-curves.md`, `local-traces.md`, `six-traces.md`, `seven-traces.md`, `arbitrary-traces.md`,
`independent-auxiliaries.md`, `inverse-trees.md`, `orderings.md`, `real-points.md`,
`sparse-degrees.md`, `two-squares.md`, `unbounded.md`. Results `HANDOFF.md` reports for notes outside
this scope (`a9.md`, `nonic-levels.md`, `offset-nonics.md`, `translated-offset.md`, `voight-nonics.md`,
`nonic-b5.md`, `real-octics.md`, `quartic-descent.md`) are tagged **[ptr]** and not audited here.
Nothing was posted; no repo edits were made.

**Notation.** $L=\mathbb R\cap\mathbb Q^{\rm solv}$; $M$ = closure of $L$ under field operations and
all real roots of $X^n+aX+b$ (MO 518307); $M_8$ = same with all real octic roots free; $P$ = same with
all repository (PowerPoint) primitives free. $[a]=\operatorname{Tr}_{E/F}(a)$, $p_j(a)=[a^j]$,
$\mathbb Q^{\rm tr}$ = totally real numbers. $F$ *Euclidean* = positive elements are squares.

**Status tags.** **[P]** complete proof asserted, no independent review; **[R]** note calls itself an
argument for review with a named unverified step; **[C]** exact/certified computation passed;
**[CC]** checker covers only a sub-part (combinatorics, ranks, certificates); **[O]** open.

---

## 1. Executive Map of `2026-12-12_can`

`HANDOFF.md` is newest-first and is not a claim of solution. Its framing: *"The user requested
sustained effort toward a positive or negative answer, currently with arbitrary real octic roots
available at each step. Do not treat the partial results below as a completed goal. The full problem
remains open in this work."*

### 1.1 Three questions

**(Q1)** Is $M=\mathbb R_{\rm alg}$? (original). **(Q2)** The same for $M_8$. **(Q3)** The same for $P$.

### 1.2 Breakthroughs in the handoff's own order

| # | result | content | status |
|---|---|---|---|
| a | free auxiliary degrees **and** signatures | for any unbounded degree set and any admissible signature, one $S_n$ auxiliary per degree, splitting fields jointly linearly disjoint; one real root of each + $L$ + square roots + trinomials $X^{2p}-uX+u$ ($p$ odd prime) generate $\mathbb R_{\rm alg}$. Sparse primes, unique real root allowed. Pre-trinomial closure is **PRC** with totally real part $=$ solvable totally real. §3.6 | [R], "No full proof" |
| b | one independent field $F$ | a single $F$ with $F\cap\mathbb Q^{\rm tr}=\mathbb Q$, $(LF)_{\le k}\cap\mathbb Q^{\rm tr}=L_{\le k}\cap\mathbb Q^{\rm tr}$ for every $k$, yet one trinomial over $F$ suffices for every target. §3.5 | [P]/[R] |
| c | degree-20 auxiliary for **any** totally real nonic | irreducible rational $R$, $\deg R=20$, two real roots, group $S_{20}$, disjoint from any $B$; either real root builds every conjugate via field ops + cubics + cubic Bézier $\times$ cubic graph. Explicit $R$ for $q_3$; roots in $(1/2,1)$, $(3,4)$. §3.5 | [P]+[C] |
| d | A9 benchmark **[ptr]** | all nine roots of LMFDB `9.9.11729467378561.1` (Klüners–Malle 9T33) explicitly constructed; `check_a9.py` passed; independent of earlier $S_9$ examples | [C] |
| e | nonic levels **[ptr]** | any totally real nonic reduces to crossing a cubic Bézier against $dy^2=x^3+x^2+\varepsilon$, all data in one totally real solvable octic $Q(\varepsilon)$ with conjugate $-4/27-\varepsilon$; smooth crossing missing | [R] |
| f | offset construction **[ptr]** | cubic offset $\to$ proved inverse with a sextic and a cubic; $888\times888$ determinant of weight 1638 cuts the translated locus, simple zero transverse to the orbit at an explicit totally real $S_9$ nonic; older translated determinant has projective degree $\ge2430$ generically | [C]+[R] |
| g | Voight nonics **[ptr]** | global B5 generators found for all six primitive totally real nonics with root discriminant $\le14$; other five are cubic towers; all six $S_9$, linearly disjoint after normal closure; 54 conjugates recovered | [C] |
| h | B5 local input in degree 9 **[ptr]** | nine partition types exhausted for $p=2,3,5,7$ (PARI 2.17.3 `padicfields`, exact witnesses); 6 302 Hensel inequalities checked; global point conditional on Colliot-Thélène | [C]+conditional |
| i | two squares | every totally real nonic admits two fixed positive definite forms with dense simultaneous-square solutions over a field $B$ of degree $\le3$; six forms + two open rank tests would suffice; four forms missing. §3.7 | [P]+[C] |
| j | inverse trees | all-depth construction in $M$ with exact sequential cost; all-real alternating family in $P$; independent trees over any prescribed totally real field | [P]+[C] |
| k | orderings, degree 72, unbounded exponents | density of complete orderings for signatures (13,3),(12,2),(11,1),(11,3); pointwise degree-72 solve at $q=31/63$ with 14 real roots and group $S_9\wr S_8$; exponent gap $n=3p$ | [P]+[C], [R] |
| l | trace ladder | 4, 6, 7 leading coefficients removed (and arbitrary fixed $k$), with bounded-degree operations only | [P]/[R]+[CC] |
| m | decisive curves | first-group-drop vs first-root separation; block tables to $n=30$; exact labelled norm criterion; no rational/elliptic block families; $24217\mid N(N-1)$ | [P]/[R]+[CC] |
| n | real points | genus 2–5 density with one explicit genus-5 exception; $M=\mathbb R_{\rm alg}$ iff $P_k$ for all $k$; $P_1,P_2,P_3$ proved; "34 quadrics in 35 variables" | [P]/[R]+[CC] |

### 1.3 Architecture

Trace-killing (4,6,7 traces) and the trace ladder feed *polynomials with a short tail*; inverse trees
give *lower bounds on sequential cost*; orderings give *bounded-degree density statements*; decisive
curves give the *structural map*. All four terminate at one missing primitive: **one reachable
auxiliary root / one smooth cubic crossing / one point on the decisive curve.** The independent-field
and sparse-degree results convert that primitive into full closure.

Recurring structural statement, made in four notes: **no bounded-degree operation can finish.**
`seven-traces.md` §7: "the earlier bounded-degree obstruction still prevents concluding real
closedness from these steps alone." `arbitrary-traces.md`: "$k=n-2$ violates the dimension rule."

### 1.4 The handoff's list of missing steps

(1) obtain the auxiliary root of `independent-auxiliaries`/`sparse-degrees` by a permitted
construction — "root configuration open sets alone do not imply exact trinomial specialization";
(2) a reachable generator on the translated hypersurface with $r>0$; (3) the smooth cubic crossing;
(4) the rational point on the B5 curve; (5) one totally real $A_9$/$S_9$ splitting field via $M_8$
alone; (6) three nonreal pairs chosen simultaneously (deg 13 with one real root, deg 14 with two);
(7) a genuinely nonsplit twist over $M_8$; (8) the four additional square forms.

---

## 2. Trinomial Closure / Decisive Curves / Orderings / Real Points

### 2.1 `decisive-curves.md` — where a totally real target can first enter

**Setup.** $m=5$ for $M$, $m=9$ for $M_8$. $f\in\mathbb Q[Y]$ totally real, group $S_m$, splitting
field $E$, root $y$. Real roots through degree $m-1$ available. **Lemma.** $\operatorname{Gal}(EL/L)=
A_m$: $L$ contains the square root of the positive discriminant and $E\cap\mathbb Q^{\rm solv}$ is
exactly the discriminant field, $A_m$ being perfect. One root $\Rightarrow$ all, by the remaining
degree-$(m-1)$ equation.

**Galois bookkeeping.** $H=\operatorname{Gal}(EF/F)\hookrightarrow A_m$; for $T=F(\tau)$,
$J=\operatorname{Gal}(ET/T)$, $D=T\cap EF=(EF)^J$:
$$q=[D:F]=[H:J],\qquad [T:F]=qr,\qquad r=[T:D].$$
Ordinary finite Galois correspondence over $F$; $F$ need not be a number field. All $F$-embeddings of
$D$ are real; the polynomial of $\tau$ over $F$ is the norm of its minimal polynomial over $D$, roots
splitting into $q$ blocks of size $r$.

**Theorem (first change of group).** If $J\ne A_m$ at the first step (so $H=A_m$): $q\ge m$ (else
simple $A_m\hookrightarrow S_q$ with $q<m$, impossible by order); the normal closure of $D/F$ is $EF$
by simplicity, so the step's splitting field contains $EF$ and $A_m$ is a quotient of its group — an
operation of degree $\le m-1$ cannot do this. The decisive polynomial is a **separable** trinomial
$X^n+aX+b$: $ab=0$ gives solvable group; a repeated root is rational and is the only multiple root,
and a repeated-root trinomial's remaining real roots are absent (even $n$) or a unique other real root
(odd $n$), which cannot give $q\ge5$ totally real blocks. $r$ is **even**, **exactly one block has two
real roots**, all others none, and $n\ge qr\ge2m$. The specialized group is neither $S_n$ nor $A_n$.
[P]

**Theorem (first acquisition of a root).** At the first step containing a conjugate $y'$, the previous
$H$ has no fixed letter **but need not be the original group**. Use $D_0=F(y')$, $q_0=[D_0:F]$ (the
orbit length), $r_0=[T:D_0]$. If $q_0<m$ a factor of $f$ of degree $<m$ already existed, so a bounded
step sufficed; at the first *failure of transitivity* all orbits are $<m$ and all roots come out by
bounded steps. If $q_0=m$ then $r_0$ is even $\ge2$ and the splitting field contains $EF$ by
faithfulness — but only the quotient $H$ is guaranteed. **Counterexample to the naive inference:**
$A_5$ has a transitive dihedral subgroup of order 10; its degree-six fixed field is acquired without
producing a quintic root. [P]

**Block/padding table (numerical envelopes, $n\le30$).**

| $m$ | $q$ | $J$ up to conjugacy | orbits | $r$ |
|---:|---:|---|---|---|
| 5 | 5 | $A_4$ | $1,4$ | 2,4,6 |
| 5 | 6 | dihedral, order 10 | $5$ | 2,4 |
| 5 | 10 | $S_3$ | $2,3$ | 2 |
| 5 | 12 | $C_5$ | $5$ | 2 |
| 5 | 15 | $C_2^2$ | $1,4$ | 2 |
| 9 | 9 | $A_8$ | $1,8$ | 2 |

Proof ingredients: for five letters an intransitive subgroup lies in a point or two-set stabilizer
(orders 12, 6); inside $A_4$ the only proper subgroup of order $\ge4$ is $V_4$; inside $S_3$ none; a
transitive subgroup contains a Sylow 5-subgroup, all six $\Rightarrow A_5$, else it lies in the
order-10 normalizer. For nine letters, transitive imprimitive has index $\ge9!/((3!)^3 3!)=280$;
proper primitive has index $\ge5!/2=60$ (Bochert); intransitivity without a singleton costs $\ge
\binom92=36$; a proper subgroup of a point stabilizer has index $\ge8$ inside it. [P]

Orbit-size partitions at first-root level: $m=5$: $5$, $3+2$. $m=9$:
$9,\,7{+}2,\,6{+}3,\,5{+}4,\,5{+}2{+}2,\,4{+}3{+}2,\,3{+}3{+}3,\,3{+}2{+}2{+}2$. For a trinomial step
$1\le r_0\le\lfloor30/q_0\rfloor$; even $\Rightarrow$ one two-real-root block; odd $\Rightarrow$
$q_0\in\{2,3\}$ and every block has one real root ($q_0=2$: padding has 0 or 1 real root by parity;
$q_0=3$: exponent odd, padding has none). A repeated-root trinomial adds no such case.

**Crucial caveat.** At minimal exponent $2m$ the unique irreducible polynomial over $F$ is a norm of a
quadratic over the root field, and "usually it does **not** factor into $m$ quadratics over that one
field": the conjugate quadratics live over conjugate fields and only coexist over the normal closure.

**Exact point criterion.** For the literal first-root event take $K=F(y')$, true degree $q_0$, monic
$g\in K[X]$ of degree $r_0$, and ask
$$X^n+aX+b=h(X)\,N_{K/F}\,g(X) \tag{2.1}$$
with monic padding $h$, separable left side, and a **real** root of the norm factor. This is a curve
after common scaling. For $G=N_{K/F}g$, $\rho$ a real root of $G$, $Q=G/(X-\rho)$, $B=K[X]/g$,
$u=X\bmod g$:
$$\boxed{\ \frac{\operatorname{Tr}_{B/F}\bigl(Y\,Q(u)\bigr)}{G'(\rho)}\ } \tag{2.2}$$
Only the slot of $\rho$ survives; it returns the corresponding conjugate of $y$, enough for all roots.
**Irreducibility of $g$ is unnecessary.** Hence $y\in M_*$ **iff** some earlier allowed $F\subset M_*$
with no target root has such a **sign-admissible** point. There is an equivalent version at the first
*failure of transitivity* ($J$ intransitive, norm point labelled by $H/J$). For a fixed full labelling
one may use $F[Y]/f$ even after it splits: if the target is missing, **no separable point with a real
root in the labelled norm** exists (same projector); if present, the labelling algebra splits and one
pairs roots of $X^{2m}-1$ with the two real ones together. "A claim about every real or $M_*$-point,
disregarding the sign, is unwarranted. In particular a real point with no real trinomial root supplies
no projector."

**The explicit curve.** $f(Y)=Y^5-7Y^3-2Y^2+8Y-1$, $K=\mathbb Q[Y]/f$. PARI/GP 2.17.3
(`quintic.gp`): irreducible, Sturm count 5, polynomial and field discriminants both
$24217=61\cdot397$, group $[120,-1,1,\texttt{"S5"}]$; real roots $\approx-1.85294,-1.76009,0.13128,
0.90716,2.57459$. Let $T$ = multiplication by $Y$ on $1,Y,\dots,Y^4$ (subdiagonal ones, last column
$(1,-8,2,7,0)^t$), $U=\sum u_iT^i$, $V=\sum v_iT^i$; in weighted projective space (five weights 1,
five weights 2) impose the eight equations
$$[X^j]\det(X^2I+UX+V)=0,\qquad 2\le j\le9 . \tag{2.3}$$
The smooth projective normalization of the closure of the separable locus is the **labelled-pair
twist** $C_K$; over $\bar F$ it is $X_{10}/(S_2)^5$, $X_n$ the ordered-root curve = Galois closure of
$t=Z^n/(Z-1)$ (distinct roots give the five unordered pairs assigned to the five embeddings); the
unlabelled curve further divides by $S_5$. The pair-sum resolvent alone is insufficient: five selected
pairs must be *disjoint*, and a five-cycle on five of the ten vertices gives five pairs covering half
the vertices; a criterion must also test the product of the reconstructed quadratic factors.

**Real-root condition.** For normalized $Z^n-tZ+t$, $n=2m$, $T_n=n^n/(n-1)^{n-1}$: away from branch
values the exact condition is $t<0$ or $t>T_n$ (unique critical point); impose over a Euclidean field
by adjoining $v$ with $v^2=t(t-T_n)$, excluding zero. The normalized parameter misses the projective
binomial fibers.

**Genera and real components.** $D=(2m)!/2^m$; branch permutations at $0,\infty,T_n$ of types
$(2m),(2m-1)(1),(2)(1)^{2m-2}$, group symmetric by double transitivity plus the transposition. Cycle
counts on labelled matchings:
$$\frac{D+m!}{2m},\qquad \frac{D}{2m-1},\qquad \tfrac12\Bigl(D+\frac{D}{2m-1}\Bigr),\qquad
g=1+\tfrac12\bigl(D-\textstyle\sum c_i\bigr).$$
Unlabelled: degree $D/m!$; for the first count a rotation of order $\ell$ has $a=2m/\ell$ cycles and
$B_\ell(a)=\mathbf1_{2\mid\ell}B_\ell(a-1)+(a-1)\ell B_\ell(a-2)$, $B_\ell(0)=1$.

| $m$ | labelled degree | labelled genus | unlabelled degree | unlabelled genus | labelled real circles |
|---:|---:|---:|---:|---:|---:|
| 5 | 113 400 | **13 225** | 945 | 106 | **12** |
| 9 | 12 504 636 144 000 | **2 227 132 897 921** | 34 459 425 | 6 136 613 | **20 160** |

**Real gluing.** The twist is split over $\mathbb R$ (all target embeddings real). At ordinary real
parameters a fixed labelled matching consists of the conjugate pairs plus, when present, the real pair;
$m!$ sheets per interval. At the simple branch the colliding pair is matched to itself (no
ramification); at infinity the index $2m-1$ is odd; at zero the two real normalizations are
$X^{2m}-1$ and $X^{2m}+1$, each a fold, labellings related by negating roots. "There is no fixed
labelled real matching under negation for $m=5,9$." Index the negative side by $0$ (real pair) and
$1,\dots,m-1$ by increasing upper-half-plane argument: negation induces $i\mapsto-i \bmod m$; through
infinity the nonreal list reverses (large roots approach the $(2m-1)$-st roots of $t$, bounded root
$\to1$); the positive side ordering is $0,m-1,\dots,1$ and the second fold induces $i\mapsto1-i$. The
two involutions generate a dihedral group of order $2m$ acting freely, giving $m!/2m$ real components
($12$ for $m=5$), each meeting the sign region for every choice of real label; fixed sign interval and
real label give $(m-1)!$ open sheets.

**Automorphisms.** Over the parameter line the geometric automorphism group is
$N_{S_{2m}}((S_2)^m)/(S_2)^m=S_m$; over the ground field centralize by the label Galois action in
$S_m$ (trivial for $A_m$, $S_m$). "This does not determine the full abstract geometric automorphism
group."

**Obstruction 1 (no rational/elliptic moving block family).** For $q\ge5$, $r\ge2$, $n\ge qr$, even
the *unlabelled* curve of a partition of $qr$ roots into $q$ blocks of size $r$ (rest ignored) has
$$\text{gonality}\ \ge\ \Bigl\lceil\frac{(n-2)!}{2\,(r!)^q\,q!\,(n-qr)!}\Bigr\rceil\ \ge\ 6 ;
\qquad 630\ \text{(quintic, labelled)},\quad 20\,432\,412\,000\ \text{(nonic)}. \tag{2.4}$$
Proof machine: the curve is $X_n/B$, $B=(S_r\wr S_q)\times S_{n-qr}$; pull a degree-$e$ function back
to $X_n$; if symmetric, $e|B|\ge n!$; otherwise some transposition changes it and, above the simple
branch, fixes $(n-2)!$ points (cosets of the inertia group in its centralizer), so pulling back the
diagonal of $\mathbb P^1\times\mathbb P^1$ gives $(n-2)!\le2e|B|$. Hence rational and elliptic families
with a **moving normalized parameter are excluded**, even when the block field varies — but isolated
points and higher-genus bases are not. A source dominating $C$ has gonality $\ge$ that of $C$ (push a
pencil forward as divisors: linearly equivalent by the norm of rational functions), so a tower of
covers of the line with **product** of degrees $<630$ cannot dominate the labelled degree-10 curve.

**Obstruction 2 (no map from another ordered trinomial curve).** With $K$ the Section-4 quintic and
$F'$ a coefficient field whose **normal closure over $\mathbb Q$ misses $E$** (this includes $L$;
stronger than $y\notin F'$), any nonconstant map over $F'$ from $X_N$ (another trinomial's ordered
curve or an ordinary permutation quotient) to $C_K$ requires
$$24217\mid N(N-1). \tag{2.5}$$
Same for a map to a curve dominating $C_K$ when both maps are over $F'$. **Every $N<794$ is excluded**;
the four classes are $0,1$ and the mixed classes $794$, $23424$ mod $24217$. Sketch: over $\mathbb Q$
use $C_0=X_{10}/(S_2)^5$; for odd $p\nmid N(N-1)$, $X_N$ has good reduction; use elementary symmetric
functions $e_1=\cdots=e_{N-2}=0$ (a repeated root of $X^N+aX+b$ satisfies $(N-1)aX+Nb=0$ and the
second derivative excludes higher multiplicity); row $j$ of the Jacobian evaluates a degree-$(j-1)$
polynomial with leading coefficient $(-1)^{j-1}$, so Vandermonde gives relative smoothness. Fix
$p\in\{61,397\}$, $p\nmid N(N-1)$: proper smooth base change (unramified-cohomology form) makes all
inertia at $p$ act trivially on $H^1(\mathbb Q_\ell)$, $\ell\ne p$, and the same for $C_0$ by
injection under pullback. With $I$ the closed normal subgroup generated by these inertia groups and $U$
its fixed field: $\phi:X_N\to C_0$ induces injective $H^1$-pullback; for $\sigma\in I\cap G_{F'}$,
descent makes $\sigma\phi$ equal $\phi$ followed by the label permutation, which must act trivially on
$H^1(C_0)$ — but the label action is faithful on $H^1$ (a nonidentity finite-order automorphism acting
trivially would give a same-genus quotient via invariants on differentials, contradicting
Riemann–Hurwitz). So $I\cap G_{F'}$ fixes $E$, i.e. $E\subset UF'$: impossible since $U$ is unramified
at $p$ while $E$ ramifies there, and a compositum of two Galois fields neither containing an
$S_m$-extension $E$ ($m\ge5$) cannot contain it (commuting restriction kernels would give nontrivial
commuting normal images in $S_m$, each containing nonabelian $A_m$). Degree 18 works with any ramified
odd $p\nmid18\cdot17$. **It obstructs maps over the coefficient field, not points.**

**No fixed finite menu of sources.** For any finite list of smooth projective sources over $\mathbb Q$
(high genus allowed) there is a totally real $S_m$ target whose $C_K$ none of them dominates: take an
odd $p\nmid2m(2m-1)$ good for all sources (spreading out), a monic degree-$m$ polynomial Eisenstein at
$p$ with distinct real roots, and squarefree patterns $(m-1,1)$, $(2,1^{m-2})$ at two other large
primes (weak approximation); transitivity, double transitivity, a transposition $\Rightarrow S_m$; the
splitting field ramifies at $p$; apply the inertia argument to each source. "This still allows a source
chosen in response to the target's ramification."

**Remaining plausible map searches.** (i) Higher-genus towers of pullbacks with variable coefficients
(needs enough gonality, a good-reduction model at either test prime gives the same obstruction under
the normal-closure hypothesis, and an accessible real arc mapping into the two-real-root region).
(ii) A single different $X_N$ or quotient: first impose (2.5), then test $H^1$ inclusion (Frobenius
polynomials at common good primes); cohomological inclusion alone gives neither a map nor accessible
real points. (iii) Rational/elliptic block families — **excluded** by (2.4). "Neither the first-contact
table nor the map obstructions establish absence of individual arithmetic points over the permitted
union of coefficient fields."

### 2.2 `orderings.md` — complete orderings by one scalar, and a pointwise degree-72 solve

**Ambient.** $F$ closed under all real roots of polynomials through degree eight **and** all real
roots of $X^n+aX+b$ over $F$; main example $M_8$; $B=F(i)$.

**Result 1 (pointwise).** A rational one-parameter family of degree-72 equations all of whose real
roots are obtainable; at $q=31/63$ irreducible over $\mathbb Q$, **14 real roots**, group
$$S_9^8\rtimes S_8$$
(full wreath product). None of the 14 roots is reachable from $L$ by real octics alone; the
construction uses a real octic followed by a real degree-13 trinomial. Group and real count persist for
infinitely many rational inputs.

**Result 2 (density).** In the ordered-root space of real separable degree-13 trinomials with three
real roots, configurations with **all thirteen roots** in $B$ and coefficients in $F$ are dense, with
any prescribed labelling of conjugate pairs; one may require the residual nonic to have group $S_9$
over the field generated by the normalized quartic coefficients. Also degree 12 with two real roots,
degree 11 with one or three. "The density statement varies the trinomial. The degree-72 result is
pointwise… Neither asserts that the ordering of an arbitrary fixed trinomial can be recovered."

**Mechanism.** For four roots with nonzero sum, divide by that sum: $Q(X)=X^4-X^3+qX^2-rX+s$,
$q=e_2/e_1^2$. With $h_0=1$, $h_j=0$ for $j<0$,
$$h_j=h_{j-1}-qh_{j-2}+rh_{j-3}-sh_{j-4},\qquad G_n(X)=\sum_{j=0}^{n-4}h_jX^{n-4-j},$$
the quotient of $X^n$ by $Q$. Remainder coefficients of $X^3,X^2$ are $f=h_{n-3}$,
$g-f=h_{n-2}-h_{n-3}$, so $Q$ divides a trinomial exactly when $f=g=0$, and then
$QG_n=X^n-h_{n-1}X-(h_n-h_{n-1})$. $R_n(q,r)=\operatorname{Res}_s(f,g)$:

| $n$ | $\deg_r$ | leading coeff |
|---:|---:|---:|
| 11 | 6 | $1$ |
| 12 | 7 | $27$ |
| 13 | 8 | $-18(6q+1)$ |

Both equations have degree $\le2$ in $s$ ($n=13$: coefficients of $s^2$ in $h_{10},h_{11}$ are
$6-3q$, $10-12q+3r$; $n=11,12$: in $h_8,h_9$ they are $1,3$), so a real solution with $q\in F$ and
nonzero leading coefficient gives $r\in F$, then $s\in F$. [C]

**Over the scalar field.** $n=13$: $a=[s^2]f$, $b=[s^2]g$, $ag-bf=Us+V$; in $F[r]/(R_{13})$ with
$U$ a unit set $s=-V/U$ and form
$$P_q(X)=\operatorname{Norm}_{F[r]/(R_{13})/F}G_{13}(X)$$
(the product of the eight monic nonics at the eight roots of $R_{13}$). Each real root $x$ of $P_q$
occurs in **just one** factor; conjugation preserves $x$, hence fixes that index, so $r$ is a real
octic root and $s\in F$; $QG_{13}$ recovers $x$ directly. Algorithm: enumerate real indices, recover
$s$, take real trinomial roots, retain those with $G_{13}=0$. Works when some indices are nonreal. [P]

**The example.** $q=31/63$; $D$ = primitive integral multiple of $R_{13}$, $P$ = primitive integral
multiple of $P_q$ with positive leading coefficient (`polynomial72.txt`): $D$ has eight distinct real
roots, $P$ degree 72, squarefree, 14 real roots. Factor degrees (`check_orderings.py` [C]):

| poly | prime | index | factor degrees |
|---|---:|---:|---|
| $D$ | 67 | — | $8$ |
| $D$ | 23 | — | $1,7$ |
| $D$ | 17 | — | $1,2,5$ |
| $G_{13}$ | 29 | 12 | $9$ |
| $G_{13}$ | 53 | 29 | $1,8$ |
| $G_{13}$ | 103 | 101 | $2,7$ |
| $P$ | 881 | — | $1,1,1,1,2,3,7,7,49$ |

Group reasoning: rows 1–3 give a transitive group with a seven-cycle (fifth power in row 3) and a
transposition; double transitivity from the seven-cycle; conjugation gives $S_8$. Rows 4–6 give $S_9$
over $\mathbb Q(r)$. Blocks are preserved and permuted as $S_8$; a block stabilizer gives all of $S_9$;
the **147th power of Frobenius at 881 is a single transposition** inside one block, and conjugating by
the stabilizer then the full group gives every individual block transposition — full wreath product,
hence irreducibility.

**Octics alone cannot reach these roots.** Any finite tower from $L$ descends to one over a finite
solvable extension of $\mathbb Q$; the new kernel at each step embeds in a product of copies of $S_8$,
and no subgroup of such a product has $A_9$ as a simple quotient (filter by coordinate kernels,
$|S_8|<|A_9|$); the property passes to extensions and quotients. The normal closure of any one of our
roots has $A_9$ as a section. [P]

**All labels from two pairs (real sextic fact).** Every complex root of a real sextic over $F$ lies in
$B=F(i)$: after removing real roots, a residual quadratic or quartic splits over $B$ by adjoining the
sum and product of an unordered conjugate pair ($\le6$ choices) then the quadratic formula; for a
sextic with no real roots, conjugation is three disjoint transpositions, the outer automorphism of
$S_6$ turns it into a single transposition, in which action four letters are fixed by conjugation;
their stabilizer fields are real of degree $\le6$, hence $=F$; so the splitting field has degree two and
equals $B$ (positive elements of $F$ are squares). Then choose two conjugate pairs as the quartic, split
it over $B$, adjoin all real trinomial roots, and at most six nonreal roots remain per signature.

**Why $q$ is a local coordinate.** Monodromy of $X^n-X-t$ is $S_n$ (its $n-1$ simple critical points
have distinct critical values; finite loops are transpositions); over $\mathbb C$ any nonzero linear
coefficient scales to $-1$, so the ordered family is irreducible. The sum of a given four roots cannot
vanish identically (permuting one label forces two roots equal); $e_2/e_1^2$ cannot be constant: if it
were $c$, fix three roots of sum $u\ne0$ and second symmetric function $v$, then every remaining root
$z$ satisfies $v+uz=c(u+z)^2$, impossible for $\ge3$ distinct $z$. Hence the scalar is a local
coordinate outside finitely many points, also on the real form by local analytic continuation; pick
nearby rational scalars on any real arc, imposing finite-prime conditions in degree 13. [P]

**Missing.** "This construction coordinates the entire ordering when the prescribed action on the
labels over $F$ is just complex conjugation. In the trace-curve reduction for an arbitrary target, the
labels must also transform under the field embeddings of that target. The quartic chosen here need not
be invariant under that action, and its normalized scalar need not be available."

### 2.3 `real-points.md` — real points from real trinomial operations ($M$ side)

**Theorem A.** For $C/M$ smooth projective geometrically integral of genus $2,3,4$ or $5$, $C(M)$ is
dense in $C(\mathbb R)$, **with one possible exception in genus five**: in the projective space of a
totally real quintic $K/M$,
$$x^2\in u\langle1,\theta\rangle_M,\qquad K=M(\theta),\quad u\in K^\times ,$$
$x\ne0$ in $K$ up to $M^\times$ (a system of three quadrics). "The exception is a remaining question,
not a counterexample." For a canonical net over $L$ with geometrically integral determinant the
construction uses at most one real Bring radical over $L$, then degrees $\le4$.

**Theorem B.** Let $P_k$ be: *if a geometrically integral affine curve over $\mathbb Q$ is cut out
scheme-theoretically by $k$ equations of degree $\le2$ in $k+1$ variables, and for $k\ge3$ the linear
span of the homogenized quadrics contains a nonzero singular quadric over $\mathbb Q$, then $M$-points
are dense in the smooth real locus.* Then
$$M=\mathbb R\cap\overline{\mathbb Q}\iff P_k\ \text{for all }k .$$
$P_1,P_2,P_3$ hold unconditionally, **even with coefficients and the singular member over $M$**. This
settles the first three cases of the version where one equation is a graph $z=q(x,y)$ of any quadratic
(its homogenization omits a coordinate and is singular). For three equations the extra hypothesis can
be dropped unless the curve is birational to the Theorem-A exception. [P]

**Low-degree toolkit.** $M$ is Euclidean; $B=M(i)$ has square and cube roots of every element (for
modulus one solve $4u^3-3u=\operatorname{Re}z$, $|u|\le1$, choose the sign of $\sqrt{1-u^2}$), so $B$
contains the roots of every cubic and quartic over $B$, and real roots of quartics over $M$ lie in $M$.
"In fact $B$ has no nontrivial finite Galois extension with solvable group of order divisible only by 2
and 3." Lemma: a nonconstant morphism of smooth curves over $F$ of degree $\le4$ to $\mathbb P^1$ gives
density on the source's real locus (vary in a small real interval, pick an $F$-value; residue degree
$\le4$).

**Quintic lemma.** Every real root of a quintic over $F$ with some nonreal root belongs to $F$. For
$K=F(y)$, on the trace-zero space take $Q(z)=\operatorname{Tr}(z^2)$, $T(z)=\operatorname{Tr}(z^3)$
and seek a nonzero common zero. One real embedding: $Q$ has signature $(2,2)$, so a projective line on
$Q=0$ plus the binary cubic suffices. Three real embeddings: signature $(3,1)$; over $B$ take a line on
the split quadric and $P$ with $T=0$; if $P$ is nonreal, the line $P\bar P$ is over $F$ and not on the
quadric, planes through it cut conics with two of six intersections known; the five embedding values at
$(1,-1,0,i,-i)$ give independent differentials, so there is a smooth real arc and a smooth geometrically
integral curve; the pencil map is nonconstant (not planar); a transverse $F$-plane gives a smooth conic;
$P\bar P$ is positive definite, so its orthogonal complement is $(1,1)$ and at most two planes give
singular conics; the conic is $F$-parametrizable and the residual divisor has degree four. Any nonzero
$z$ generates $K$ and Newton gives $X^5+aX+b$. [P]

**Plane quintics.** For geometrically integral $D/F$ with a smooth real point, the line through a
nonreal point and its conjugate, perturbed, gives a transverse $F$-line with a nonreal pair; the residual
odd real count is positive, so the quintic lemma gives a smooth $F$-point; projection from it has degree
$\le4$. Hence density on **all** smooth real arcs, including components missed by the first line.
"At degree five, geometric integrality or a separate argument is essential."

**Net of quadrics (genus 5).** For $A(\lambda)=\sum\lambda_iA_i$, $\Delta:\det A(\lambda)=0$: rank
$\le2$ impossible (vertex of dim $\ge2$ meets the other quadrics); at rank 4 the derivative is a
nonzero scalar times $v^tHv$, $v$ spanning the kernel; at rank 3 the two complementary binary quadratics
on the kernel have no common projective zero and the Schur complement shows the two zeros are ordinary
nodes. Traversing half the circle from $A$ to $-A$, the positive-eigenvalue count goes $j\to5-j$ in
steps of one, so some crossing is rank four of signature $(2,2)$ on the quotient. Then: if $\Delta$
splits over $F$, factors have degree $\le4$ and the crossing is approximable; if geometrically integral,
use the plane-quintic machinery; if irreducible over $F$ but geometrically reducible, five distinct
conjugate lines, one fixed by conjugation (there is a smooth real point), a generic $F$-line gives an
irreducible quintic section with one point per line, and the quintic lemma gives an $F$-point — absurd;
**only the five transitively conjugate real lines case remains**, and it contains no $F$-point (one
would lie on all five lines, singularities being nodes). Otherwise project from the vertex to the split
quadric surface and a ruling; fibers are cut on planes by the other two quadrics, length four by Bézout.
"In particular the existence of **any** singular member defined over $F$, of any signature, excludes the
outstanding case." [P]

**The five lines, explicitly.** On any of the five lines each entry of $\operatorname{adj}(A)$ is a
binary quartic vanishing at the four distinct intersections, so all entries are multiples of one quartic;
rank-four members share a kernel vector up to scale; the five directions are independent; the net is
diagonal. The field $K$ of one line is totally real of degree five over $F$; identify the $F$-space with
$K$ by $x\mapsto\operatorname{Tr}_{K/F}(xv)$; the diagonal equations become three independent linear
conditions on $x^2\in K$; the common two-dimensional subspace has basis $u,u\theta$ with $\theta\notin
F$, so $F(\theta)=K$. (Humbert curves.) [P]

**Three affine quadrics (Theorem B, unconditional part).** With $r$ = dim of the projective span, $d$ =
degree: $d\le2^{r-1}$ by affine Bézout, so $r\le3$ gives a degree-$\le4$ map ($P_1,P_2$). For $r=4$,
$d\le8$ and Castelnuovo gives $g(C)\le3\binom m2+m\epsilon$, $d-1=3m+\epsilon$, $0\le\epsilon<3$ — at
most five, five only at $d=8$; there $H$ has $\ge5$ sections, $K_C-H$ has degree zero by Riemann–Roch,
so $H$ is canonical and the coordinate sections give the full canonical system, and the singular member
excludes the exception. Genus zero: conic. Genus one: $d=5$ (hyperplane through a nonreal conjugate
pair, perturb, quintic lemma, double gives a degree-2 pencil); $d=6,8$ (a $B$-point $P$ with $dP\sim H$:
over $\bar F$ these form a nonempty $J[d]$-torsor, Galois action in the affine group with translations
$(\mathbb Z/d)^2$ and linear part $\mathrm{GL}_2(\mathbb Z/d)$, solvable with prime divisors only 2,3
since $\mathrm{GL}_2(\mathbb F_2)\simeq S_3$, $\mathrm{PGL}_2(\mathbb F_3)\simeq S_4$; use $P+\bar P$);
$d=7$ (two general homogenized quadrics meet in a degree-4 surface; a surface component of the third
would be at infinity, leaving degree $\le6$; so a proper complete intersection of degree 8 with residual
line $\ell$ over $F$ at infinity; connectedness gives a meet with $Y$; hyperplanes through $\ell$ pull
back with fixed part $D$ of degree $<7$; $\gcd(7,\deg D)=1$ gives a degree-one divisor; Riemann–Roch).

**The explicit quadratic system.** For $y$ of degree $d\ge5$ over $\mathbb Q$, choose $\delta\in
\mathbb Q(y)$ positive at the chosen embedding, negative at all other real embeddings, with valuation
one at a finite place (weak approximation). Then $E=\mathbb Q(y)(\sqrt\delta)$ has degree $n=2d$ with
**exactly two real embeddings, both sending $y$ to the chosen value**. Take $p_1(z)=\cdots=p_{n-2}(z)=0$
in $\mathbb P(E)$: over $\bar F$ the coordinates are a root list of some $X^n+aX+b$ with at least $n-1$
distinct entries (a common root of polynomial and derivative satisfies $(n-1)aX+nb=0$, not triply
repeated when $ab\ne0$), so the power-sum Jacobian has rank $n-2$ everywhere, the curve is a smooth
complete intersection (nonempty from $X^n-X$), geometrically integral, with a real point of distinct
coordinates. In the chart $\operatorname{Tr}(\sqrt\delta\,z)=1$, with $h=(n-2)/2$ and trace-zero
$z_1=z,\dots,z_h$:
$$z_j=z_1z_{j-1}\ (2\le j\le h),\qquad \operatorname{Tr}(z_hz_j)=0\ (1\le j\le h),$$
isomorphic to the chart scheme-theoretically: $h(n-1)-1$ variables, $n(h-1)+h$ quadratic equations —
**one fewer equation than variables**; each first multiplication omits later variables, giving the
singular homogenized member.

**One point anywhere suffices.** For nonzero $z$ over $M$ with characteristic polynomial $P(X)=X^n+aX+b$:
at least two real entries (two real embeddings), at most two (one real critical point; a nonzero repeated
root is only double). Take **any** real root $\rho$ of $P$ in $M$; with multiplicity $m$,
$H=P/(X-\rho)^m$, $Y$ the element $y$ in $E\otimes M$:
$$\boxed{\ y=\frac{\operatorname{Tr}_{E\otimes M/M}\bigl(Y\,H(z)\bigr)}{m\,H(\rho)}\ }$$
"without discarding the discriminant locus."

**The exact test case.** $f(Y)=Y^5-215Y^4-6880Y^3+52890Y^2+105780Y-52890$, $y$ = largest root,
Eisenstein at 5, sign changes in $(-40,-30),(-3,-2),(0,1),(5,10),(215,260)$; $\delta=y-100$ nonsquare by
the signs; $E=\mathbb Q[Y,S]/(f,S^2-Y+100)$, basis $Y^aS^b$ ($a<5,b<2$): the chart becomes **34 quadrics
in 35 variables**, equivalently four trace-zero $z,w,v,r$ with $\operatorname{Tr}(Sz)=1$,
$w=z^2$, $v=zw$, $r=zv$, $\operatorname{Tr}(rz)=\operatorname{Tr}(rw)=\operatorname{Tr}(rv)=
\operatorname{Tr}(r^2)=0$. **Even one $M$-point is equivalent to all five roots lying in $M$** (converse:
over $M$ the algebra is $M^2\times M(i)^4$ and the ninth roots of unity lie in $L(i)$).
`trace_quadrics.py` builds `quadrics.json` exactly and checks at 140 digits (largest scaled residual
$<10^{-140}$) — "It presupposes numerical access to the very roots being sought", so **circular as an
accessibility proof**. [CC]

**Unbounded gonality family.** Adjoin successively $x_j^{n_j}+a_jx_j+b_j=0$ with regular coefficients
to a curve with the density property; explicit family $x_j^n-x_j=t+4j$ ($1\le j\le r$, $n\ge5$, $r\ge2$)
has smooth projective model of gonality $\ge n^{r-1}/2$ and dense $M$-points (the branch sets of the $r$
maps are disjoint since critical values of $X^n-X$ have modulus $<1$, so monodromy is $S_n^r$; a
transposition in one factor fixes $(n-1)!(n!)^{r-1}$ points, bounding $2e((n-1)!)^r$). "Thus unbounded
gonality by itself is compatible with the desired real-point construction."

**Missing.** "The curve of Section 4 instead requires an **entire ordering** of roots, with its
coordinates transformed by the embeddings of the prescribed field $E$. Choosing one real branch in each
of several independent equations does not supply this ordering. The graph variables only translate the
problem into quadrics; they do not reduce the number of equations to three."

**Concrete smaller question.** For totally real $K/F$, $F=M$, $K=F(\theta)$, in an interval where
$u(s-\theta)$ has the same nonzero sign in every embedding, is there $s\in F$ with
$u(s-\theta)\in F^\times K^{\times2}$? "Even an affirmative answer for every interval would require
further work for density in each prescribed branch of the square roots. A negative instance, with a
nonempty real interval, would prove $M$ is not real closed."

### 2.4 `inverse-trees.md` — two explicit inverse trees, exact costs

$$g(X)=X^9-64X,\quad t_g=\tfrac2{67};\qquad
f(X)=16X^9-576X^7+6264X^5-20496X^3+16641X,\quad t_f=\tfrac{1036}{229}.$$

**Theorem.** At every depth $m\ge1$: (1) $g^{(m)}(X)-t_g$ is irreducible of degree $9^m$ with $3^m$
real roots, **all in $M$**; the group fixing the preceding level contains $9^{m-1}$ independent copies of
$A_9$ on the bottom sets of nine children. (2) $f^{(m)}(X)-t_f$ is irreducible of degree $9^m$, **all**
roots real and in $P$, splitting group the full depth-$m$ iterated wreath product of $A_9$, and the same
after adjoining normal closures of arbitrary real octic towers over $L$. [P]+[C]

**Costs.** Start from $L$; field arithmetic free; one operation for adjoining **one real root** of any
polynomial of degree 9 through 80; any number of real root steps through degree eight free. Then for
either polynomial, one real root at depth $m$ costs **exactly $m$**; all real roots cost exactly
$(3^m-1)/2$ for $g$ and $(9^m-1)/8$ for $f$. "Even the lower bounds allow complex choices in the
algebraic tower. The upper bounds for $g$ use only real degree-nine trinomials as the counted steps. For
$f$, the counted algebraic step has a legal implementation by a single curve crossing in the full
toolkit."

Hence strict successive stages with a fixed maximum exponent 9–80; **even allowing all polynomials of
degree $\le80$, no uniform number of steps above degree eight suffices for all of $M$.** The count is
sequential.

**Unrestricted exponents.** If a tower of real trinomials of exponents $n_j$ plus free real octics
recovers a specified set of leaves of the totally real $f$-tree, then
$$\sum_j\max\{0,\lfloor\log_9(n_j/2)\rfloor\}\ \ge\ N,$$
$N$ = number of distinct internal vertices on the paths ($N=m$ for one leaf). So the field obtained with
all exponents through 17 misses every leaf of this explicit totally real tower, although all leaves lie
in $P$. Upper bounds on $g$ are **unconditional in $M$**; $f$ uses the larger toolkit; no lower bound
here limits an arbitrary PowerPoint construction; and nothing decides whether the $f$ roots lie in $M$ or
$M_8$.

**Real constructions.** $g$: on $-3,-1,1,3$ values are $-19491,63,-63,19491$; the derivative has two
real zeros; each $y\in[-3,3]$ has exactly three real preimages in the same interval; real leaves have
real ancestors. $f$: on $-5,-4,-3,-3/2,-1,1,3/2,3,4,5$ values alternate in sign starting negative and all
exceed 5 in modulus; $f(X)=XQ(X^2)$; intersect $v=Q(u)$ with $v=\pm yu^{-1/2}$ ($u>0$), take
$X=\pm\sqrt u$; no tree preimage is zero; each crossing is isolated by a rational rectangle. Uses the
repository's graph, power law, scaling, restriction and intersection rules.

**Irreducibility.** With $\ell=67$ or $229$, $v(t_F)=-1$; the polynomial is integral with unit leading
coefficient; preimages of a negative-valuation point have one-ninth the valuation; a level-$m$ point has
valuation $-1/9^m$, forcing degree $\ge9^m$. Hence each vertex stabilizer is transitive on children.

**Local fixed-point test (all depths, no good reduction of iterates needed).**

| map | prime | residue | degrees |
|---|---:|---:|---|
| $g$ | 29 | $-3$ | $1,1,2,5$ |
| $g$ | 29 | sibling $-5$ | $1,2,6$ |
| $f$ | 11 | $-1$ | $1,1,7$ |
| $f$ | 191 | $-23$ | $1,3,5$ |
| $f$ | 7 | $0$ | $1,1,1,3,3$ |
| $f$ | 7 | sibling $3$ | $9$ |

Lift the simple residue root by Hensel at every level in $\mathbb Q_p$; optionally lift $b\ne a$ with
$F(b)=a$ for a sibling. An element lifting local Frobenius fixes both vertices and acts with the displayed
permutations on children (separability of those reductions). $g$: $1,1,2,5$ gives a transposition and a
five-cycle; degree nine transitive with a five-cycle is primitive (only block system is three threes,
stabilizer order prime to 5); primitive with a transposition is symmetric. $f$: seven-cycle for primitivity
plus a three-cycle from $1,3,5$; primitive with a three-cycle contains $A_9$. Every local action is
**even**, by the identity
$$\operatorname{disc}_X\bigl(f(X)-Y\bigr)=
\Bigl[16^4\,3^9\bigl((Y^2+256\cdot1749154)^2-80000^2Y^2\bigr)\Bigr]^2,$$
with the roots ordered at each parent so the Vandermonde product equals the indicated square root over
$16^8$, the same convention throughout. (Discovery: pair the eight critical points of the odd nonic
$XP(X^2)$; derivative up to scale
$\bigl((X^2+L+kd)^2-(1+d)X^2\bigr)\bigl((X^2+L-kd)^2-(1-d)X^2\bigr)$; equal values on each pair give two
equations linear in $d^2$; on one branch $L=-(52k^3-102k^2+57k-10)/(8k^3-6k^2-30k+13)$; limit
$L=-13/2$, $d\to0$, $(kd)^2\to63/2$; multiply by 144 and integrate. Not needed for the proof.)

**Independence.** With $G_j$ the group through level $j$ and $N_j$ the restriction kernel, inductively
$$N_j\supseteq A_9^{\,9^{j-1}} \tag{2.6}$$
(equality for $f$). Ingredient: the stabilizer of a level-$j$ vertex has **no quotient $A_9$ or $S_9$**.
Induct: the stabilizer surjects onto the parent stabilizer (kernel transitive on children); in that
kernel there is a normal product of an $A_8$ at the parent and $A_9$'s elsewhere, with abelian sign
quotient; a surjection onto $A_9$/$S_9$ either kills the product or maps one simple factor onto $A_9$;
not $A_8$; and no single $A_9$ factor can be selected since any other vertex can be moved to a sibling
while fixing the parent; so the kernel's image is abelian, hence trivial — contradiction. The commutator
subgroup of $N_m$ is a subdirect product, i.e. diagonal groups on an invariant partition of the parents;
if any parents are coupled, two siblings are, and level transitivity plus local double transitivity
couple **all** sibling pairs — but at the sibling-row prime one element fixes a sibling pair and acts on
their children with different orders (10 vs 6 for $g$, 3 vs 9 for $f$), impossible on two coupled simple
factors (the conjugation order on $A_9$ equals the permutation order, the centralizer on nine letters
being trivial). Hence the full group is the iterated alternating wreath product: perfect, only $A_9$
composition factors, trivial splitting-field intersection with normal closures of solvable and octic
towers.

**Lower bound.** Order internal vertices by depth; at each record the permutation group on its children of
the subgroup fixing all previously inspected children pointwise, then pass to the kernel. A vertex is
**active** if the recorded group contains $A_9$; all are active over $\mathbb Q$ by (2.6), and they stay
active over $L$ (finite solvable normal extension: the new tree group is normal with solvable quotient;
intersecting successive kernels keeps $A_9$ at each recorded factor). Adjoining one root of degree $\le d$
gives index $\le d$ equal to the product of recorded indices; a vertex losing activity contributes index
$\ge9$; hence at most $\lfloor\log_9d\rfloor$ losses, none regained; an obtained leaf forces every ancestor
inactive. Upper bounds: follow one path, or process all real parents and get the remaining real children
of a real parent by free octics after dividing out one linear factor.

**Trinomial refinement.** For $f$, $q=[H:J]=\deg\bigl(K(\tau)\cap EK\bigr/K)$; that intersection is
totally real; each embedding contributes an odd number of real embeddings of $K(\tau)$ if the remaining
degree is odd; a trinomial step has at most three real embeddings by Rolle. Activity loss has $q\ge9$,
so the remaining degree is even and the exponent $\ge2q$.

**§6 Attaching trees to a prescribed totally real $K$.** $D$ = normal closure, $\Omega$ = embeddings,
$G=\operatorname{Gal}(D/\mathbb Q)$, and a fixed finite Galois $B\supset D$. **Theorem.** There are
rational $a\ne0,b$ and a primitive $u\in K$ with $F=af+b$ such that for every $m\ge1$: (1) all roots of
$\prod_{\sigma\in\Omega}(F^{(m)}(X)-\sigma u)$ are real, an irreducible rational polynomial of degree
$[K:\mathbb Q]9^m$; (2) its splitting group is $W_m^{\Omega}\rtimes G$ ($W_m$ the full $m$-stage
alternating wreath product) and its splitting field meets $B$ in exactly $D$; (3) from one available
embedding of $K$ in $P$, **every descendant is accessible in $P$**, and if $D\subset P$ the whole splitting
field is in $P$. For $F=ag+b$: irreducible, $[K:\mathbb Q]3^m$ real roots, and over $M$ all real
descendants of a real copy of $K$ are in $M$. Selecting the local tests: arithmetic and geometric group
$J=A_9$ or $S_9$; two rational $y,z$ with joint group $J^2$ over $B$ (Hilbert twice); Chebotarev at
primes splitting completely in $B$; $a=1$, $b=c-y$ (test rows) or $a=(d-c)/(z-y)$, $b=c-ay$ (sibling
rows); then $u\in K$ by weak approximation (bracket interiors at real embeddings, residue $c$ at each test
prime, valuation $-1$ at exactly one place above a further prime $\ell$, which also proves primitivity).
Starting from $K=\mathbb Q$ and successively avoiding previous normal extensions gives **pairwise
independent totally real alternating extensions in $P$**, even with full infinite towers independent. "It
does not assume a way of obtaining $K$ from the rationals." [P]

### 2.5 `unbounded.md` — three real roots in unbounded degrees, with an exponent gap

$p>8$ prime, $n=3p$, $m=n-2$; $u=1+it$, $v=1-it$, $H_j=\sum_{a=0}^ju^av^{j-a}$,
$D_t(X)=X^m+H_1X^{m-1}+\cdots+H_m$ (real rational formulas in $t$; recursive
$H_0=1,H_1=2,H_j=2H_{j-1}-(1+t^2)H_{j-2}$). Then
$$(X^2-2X+1+t^2)D_t(X)=X^n-H_{n-1}X+(1+t^2)H_{n-2},$$
so **all real roots come from one exponent $n$**; there is an open interval with three real roots (take a
nonreal conjugate pair of $(n-1)$-st roots of unity with positive real part, rescale $X^n-X$ by their
common real part; all roots simple; the trinomial is determined by its pair).

**Sharpness for one chosen exponent.** From the variable input with arbitrary algebraic constants,
allowing arbitrarily many degree-$\le8$ steps and arbitrarily many trinomial steps **all of the same
exponent $e$**, even with complex choices, no $e<n$ gives a root over $\overline{\mathbb Q}(t)$; one may
also use $m,m+1$ together and any $j$ with $p\nmid j(j-1)$.

**Geometric group $S_m$.** $X^n-X-b$ has group $S_n$ over $\mathbb C(b)$; the $\lambda$-scalings with
$\lambda^{n-1}=1$ commute with permutations; the ratio field is the fixed field of these scalings and has
group $S_n$ over $\mathbb C(b^{n-1})$; marking two roots with ratio $w$ gives $Z^n-1-A(Z-1)$,
$A=(w^n-1)/(w-1)$, recovering $b^{n-1}$; the ordered-pair stabilizer $S_{n-2}$ acts faithfully on $n-2$
remaining roots, giving equality; $w=u/v$ is fractional linear in $t$ and rescaling gives $D_t$. Same over
$\mathbb Q(t)$. For $e<m$ the group alone excludes the tower (no $A_m$ simple section in a normal closure
built from subgroups of products of $S_{m-1}$).

**Valuation.** $v_p(p)=1$, $\pi^{p-1}=p$, $w=1+\pi T$, Gauss valuation in $T$, residue field
$k=\overline{\mathbb F}_p(T)$. **Preservation fact:** over residue characteristic $p>8$, each step through
degree eight gives separable residue extension and ramification index prime to $p$ (fundamental
inequality); likewise for a root of $X^j+cX+d$ if $p\nmid j(j-1)$ — henselize, scale $X$ by an element of
value $\min\{v(c)/(j-1),v(d)/j\}$ using a $(j-1)$-st or $j$-th root, obtaining an integral monic with a
unit lower coefficient whose reduction has no root of multiplicity $>2$ (first two derivatives at a nonzero
root, unit condition at zero), so distinct residue roots are separable (an inseparable one would have
multiplicity $\ge p$); Hensel factorization then leaves factors of degree $\le2$. Now
$\overline{A/p}=3(1+T^{p-1})$ (only the first and $p$-th binomial terms of
$((1+\pi T)^{3p}-1)/(\pi T)$ have value one; $\binom{3p}{p}\equiv3$), the reduction is $(Z^3-1)^p$, pick $z$
reducing to a primitive cube root $\zeta$ (neither marked root reduces there), put $d=z-\zeta$; in
$(\zeta+d)^{3p}-1=A(\zeta-1+d)$ the terms indexed $1,\dots,p-1$ have value $>1$ and the $p$-th has strictly
smallest value among those $\ge p$, so $v(d)=1/p$; with $\rho^p=p$,
$$\overline{(d/\rho)}^{\,p}=\bar\zeta^{\,p}(\bar\zeta-1)(1+T^{p-1})$$
is **not** a $p$-th power in $k$ (differentiate), so the residue extension is inseparable — a contradiction
throughout any such tower. "Irreducibility allows any proposed root to be sent to the chosen one by a
base-field embedding… The use of a transcendental residue is what allows even all algebraic constants."

**Specializations with a fixed finite supply.** For a finite solvable number field $K$ (solvable normal
closure) and $p>8$ unramified there, infinitely many rational inputs with three real roots and group $S_m$
need least single exponent $3p$ over $K$: take $v_p(t)\ge1$; over the unramified extension adjoining
$i,\zeta$, $v_p(w-1)\ge1$ so $A/p$ reduces to 3 and $v_p(d)=1/p$; the base value group is $\mathbb Z$, so the
ramification part excludes $m,m+1$ and other prime-to-$p$ adjacent products, smaller exponents being excluded
by the simple-section argument over $\mathbb Q$. Existence: rational $t_0$ in the interval with
$v_p(t_0)\ge1$ (weak approximation), substitute $t=t_0+p/(1+pU)$, apply Hilbert irreducibility in integral
form.

**Scope.** "The sharper distinction between $m,m+1$ and $m+2$… uses a fixed finite supply of constants. In
$L$ one already has $p^{1/p}$. Also, a tower mixing smaller exponents divisible by $p$ with larger ones is
outside the single-exponent comparison. **No counterexample to real closedness follows.**"

---

## 3. Trace-Killing & Auxiliary Results

All of these have the shape: *given a target algebra of prescribed signature, produce a generator with
the first $k$ traces zero, at the price of a finite list of bounded-degree root extractions.* None
removes enough coefficients to reach a trinomial.

### 3.1 `local-traces.md` — four traces, *locally at a prescribed trinomial*

**Ambient.** $F\subset\mathbb R$ closed under real roots through degree **six** (so $M_8$ qualifies);
$E/F$ finite étale of dimension $n\ge9$.

**Local theorem.** Let $z\in E\otimes_F\mathbb R$ be **any** assignment of the distinct roots of
$X^n+aX+b$, $a\ne0$, to the embedding slots, respecting conjugation. In a neighborhood of $z$ on
$p_1=p_2=p_3=p_4=0$ the generators belonging to $E$ are dense; the neighborhood in slot coordinates
depends only on the real data. "In particular the assertion holds **for every prescribed field or
algebra of that signature**, even if none of its roots is known over $F$."

Equivalently: every nonempty real open box of coefficients in
$$X^n+c_5X^{n-5}+c_6X^{n-6}+\cdots+c_{n-1}X+c_n \tag{3.1}$$
inside the neighborhood contains an equation over $F$ with root algebra $\cong E$ and the prescribed
local labelling; all $n-4$ parameters vary independently. "Only the first four vanished coefficients and
the isomorphism of algebras are asserted exactly."

**Generalization.** Same at any distinct-entry list with $p_1=\cdots=p_7=0$, $s\ge3$, $r\ge1$, provided
$p_8\ne0$ or $n\ge10$. At a simple nonic binomial one gets approximation by a limit from $a\ne0$.
**Improvement:** when $s\ge7$ the result runs over the **original $M$** (no octic operation), covering
prescribed targets in every degree by padding with complex pairs.

**The problem to solve.** The earlier proof furnished a real open piece from two disjoint supports; here
the target is a *specified* configuration. "At the exact target, the obvious line $\langle z,z^2\rangle$
lies on the common quadric and cubic, but the quartic has zero derivative along it. We construct a
different line through the same $z$."

**Required line.** Seek $Y$ with
$$[Y]=[zY]=[z^2Y]=[Y^2]=[zY^2]=[Y^3]=0,\qquad [z^3Y]=1 \tag{3.2}$$
and $1,z,z^2,Y,zY,Y^2$ independent. Then $z,Y$ span a line on $p_1=p_2=p_3=0$ with quartic derivative 4
at $z$, and the equations persist nearby (implicit function theorem), derivative staying nonzero.
Construction: $W=1^\perp$, $U=\langle z,z^2\rangle$, $R=U^\perp_W/U$ nondegenerate of dimension
$(n-1)-2-2=n-5$; in $R$, $e=z^3$, $k=z^4$ are independent, $e$ null, $[ek]=0$, $[k^2]=p_8$; choose null
$d$ with $[ed]=1$, $[kd]=0$; $B=\langle e,d\rangle^\perp_R$ contains $k$; fix a linear lifting. For $u\in B$:
$$A=d+u-\tfrac12[u^2]e,\qquad t=-\tfrac12[zA^2],\qquad Y=A+tz^2,$$
giving $[A^2]=0$, $[z^3A]=1$, $[z^4A]=[ku]$, all of (3.2) automatic except
$$C(u)=[A^3]+3t[z^2A^2]+3t^2[ku]=0 \tag{3.3}$$
(since $p_5=p_6=0$). The first five differentials are independent, so a simple real zero along a
one-dimensional variation of $u$ suffices.

**Three rescalings.** Choose $w,v\in B$ with $[kw]=1$, $[kv]=0$, $Q=[v^2]\ne0$ (possible: if $p_8\ne0$
the complement of $k$ in $B$ is nondegenerate of dim $\ge1$; if $p_8=0$ use $n\ge10$); when $p_8=p_9=0$
also require $s_0=[z^5v]\ne0$. With $J=[zv^2]$, large $x$, bounded $y$:

| case | $u$ | power | leading coefficient |
|---|---|---:|---|
| $p_8\ne0$ | $xv+yw$ | 6 | $\bigl(-Q^3p_9+3Q^2p_8(Qy-J)\bigr)/8$ |
| $p_8=0$, $p_9\ne0$ | $x^3v+x^2yw$ | 18 | $-Q^3p_9/8+3Q^2y^3/4$ |
| $p_8=p_9=0$ | $x^2v+xyw$ | 11 | $3Q^2(y^3-2s_0y)/4$ |

Each leading polynomial has a simple real zero; divide by the power of $x$ and apply the implicit function
theorem at $1/x=0$ (last row: $A$ starts $-Qx^4e/2$, $t$ starts $Qyx^5/2$, $[z^2A^2]$ starts
$-Qs_0x^6$; the degree-12 term of $[A^3]$ vanishes). "In the trinomial case the only exceptional dimension
was nine, where $p_8=-8a\ne0$." `check_local_traces.py` expands all three rows with formal trace moments
[C].

**Replacing the fourth equation.** If $p_8=0$, $n\ge10$, $p_9=0$: use the third row with either sign of
$v$, make $s_0>0$, and get a branch with $y\to\sqrt{2s_0}$. The good directions $Y$ together with $z$ span
all of $T=\langle1,z,z^2\rangle^\perp$ (if $\ell$ kills $z$ and all such $Y$: $u=x^av+x^byw$ with $a>b$,
$y\to$ nonzero; the $tz^2$ term grows like $Qyx^{2a+b}z^2/2$, exceeding $x^{2a}$ in $A$, so
$\ell(z^2)=0$, then $\ell(e)=0$; varying $v$ kills $k^\perp_B$, then $\ell(w)=\ell(d)=0$). Hence for **any
homogeneous $H$ over $F$ of degree $\le8$** with $H(z)=0$ and $dH_z\ne0$ on $T$, the octic field
approximates $z$ with $p_1=p_2=p_3=H=0$ exactly. "It does not impose a fifth one."

**Line descent (degree bookkeeping).** Take $P$ with $p_4(P)\ne0$; approximate it on the two quadrics via
a quadric line transverse to the cubic, then nearby $F$-lines (null directions in
$P^\perp_W/\langle P\rangle$ span; $P^2\ne0$ there; index $\ge3$ on both sides from the signature
assumption). Second directions in $\langle1,P,P^2\rangle^\perp/\langle P\rangle$ satisfy two quadrics and
a cubic, continued by independence; a general $P$ gives a regular pencil with simple roots; slice to five
variables; a signature change gives rank four $(2,2)$ off the vertex (quintic); the vertex misses the
intersection; on the split cone a ruling over $F$ varying along the arc; approximate its parameter, then a
conic and cubic in a plane with an isolated real intersection of degree $\le6$; finally take the nearby
simple real zero of the quartic (cost $\le4$; use $\deg H$ for the replacement). All $\le6$. Distinct
entries persist; Vandermonde Jacobian nonsingular; Newton matches the first four moment conditions with the
first four missing coefficients.

**Prescribed target and the gap.** For $y$ real algebraic of degree $d\ge5$ over $\mathbb Q$,
$K=\mathbb Q(y)$, choose $\delta$ positive at the selected real embedding, negative at all other real
embeddings, nonsquare (plus weak approximation at a finite place). Then $E=K(\sqrt\delta)\otimes F$ has
dimension $2d$ and two real embeddings, both sending $y$ to the same chosen value. Apply the theorem at
$X^{2d}-X$: every sufficiently nearby open box of the form (3.1), **even one excluding all trinomials**,
contains an equation over $F$ from which **either real root recovers the exact original $y$**:
$$y=\frac{[Y_0D(z')]}{G'(\rho)},\qquad D(X)=G(X)/(X-\rho),\quad Y_0=y\otimes1 .$$
"All coordinates of the computation except $\rho$ are over $F$." Criterion: for the octic variant it
suffices to solve (3.1) over $M_8$ on **any** nonempty open box inside the neighborhood in each even degree
$2d$, $d\ge9$, **even if boxes shrink arbitrarily fast and need not meet the trinomial locus**; conversely
real closedness gives every box. "Approximation by points over a noncomplete field does not give an exact
point on the thinner trinomial locus. **That remains the gap.**"

**§6: removing the extra root operations when $s\ge7$.** The line is built with quadratics and cubics, and
the final quartic is available over $M$ by the real cubic resolvent: for $x^4+cx^2+dx+e$ with $d\ne0$ take
a positive solution $u$ of $u((c+u)^2-4e)=d^2$ and factor as $(x^2+\sqrt u\,x+v)(x^2-\sqrt u\,x+w)$ with
$v+w=c+u$, $w-v=d/\sqrt u$ ($d=0$: biquadratic).

*Two real quadrics.* If $q,b$ are real quadratic forms on an $N$-space such that every nontrivial
combination has $\ge2$ positive and $\ge2$ negative squares, then for any nonzero $\ell$ there is a common
zero off $\ell=0$ with independent gradients. ($b$ takes both signs on the null cone of $q$, else a
semidefinite combination exists; on an indefinite two-plane with $q=X^2-Y^2$, $b=AX^2+2BXY+CY^2$ one has
$A+C\ge2|B|$. Both signs occur on the smooth null cone with $\ell>0$, which is connected; the union of
pencil kernels has dim $\le N-3$ and is removed with codimension $\ge2$, so paths can be perturbed.)

*Approximation on two quadrics.* Over a real field closed under positive square roots, smooth common zeros
are approximable when both indices are $\ge2$: choose a line on $q=0$ transverse to $b=0$, approximate the
point by diagonalization and rational projection leaving radical coordinates free, continue the null
direction, intersect with $b=0$ by a quadratic.

*Application.* $q(v)=[v^2]$, $b(v)=[Pv^2]$; every nontrivial combination has both indices $\ge s$ (on a
complex pair it is $2\operatorname{Re}((\alpha+\beta P_i)v_i^2)$, signature $(1,1)$). Restrict to
$D=\langle1,P,P^2,Y,PY\rangle^\perp$ (each index drops by $\le5$); $[Y^2v]\ne0$ on $D$; get a common null
$v$ with independent gradients; $Y+tv$ stays on both quadrics and $[(Y+tv)^3]$ has a simple zero at 0.
Approximate $P$ (degrees $\le3$), continue $Y$, approximate it, continue $v$, then restore the cubic.
**Padding:** for $m\ge\max(d,8)$ replace $E$ by $E\times F(i)^{m-d}$; then $n=2m$, $s=m-1\ge7$, and the
criterion holds over the **original $M$** in an unbounded sequence of even degrees.

### 3.2 `six-traces.md` — six traces, with the quadratic extension *chosen*

**Ambient.** $F$ closed under real roots of polynomials of degree $\le8$; $K=F(y)$ of degree $d\ge9$ with
a distinguished real embedding.

**Theorem.** There are $A,W\in K$ with $W>0$ at the distinguished embedding and $W<0$ at every other real
embedding such that, in
$$E=K[S]/(S^2-W),\qquad z=A+S,$$
$z$ generates the étale $F$-algebra $E$ and $\operatorname{Tr}_{E/F}(z^j)=0$ for $1\le j\le6$. If $K$ has
$\ge2$ real embeddings, $E$ is a field. Then
$$P(X)=N_{K/F}\bigl((X-A)^2-W\bigr)=X^{2d}+\sum_{i=0}^{2d-7}a_iX^i$$
has degree $2d$, **exactly two real roots**, no repeats, and $B(\rho)=y$ for **either** real root. [P]

"The auxiliary quadratic extension from the sign-selection argument is chosen **during** the calculation;
it does not require that a predetermined extension have the asserted generator." For a totally real nonic
this gives $X^{18}+a_{11}X^{11}+\cdots+a_0$ (the four-trace tail started at degree 13). "This theorem does
not claim a five- or six-trace transformation inside the original nonic field."

**Equations.** With $H_j=\operatorname{Tr}_{K/F}\bigl(\sum_{k\le j/2}\binom{j}{2k}A^{j-2k}W^k\bigr)$ (half
the $j$-th power sum of the $2d$ values $A_i\pm\sqrt{W_i}$) and $[A]=0$:
$$\begin{aligned}
0&=\operatorname{Tr}(A^2+W),\quad 0=\operatorname{Tr}(A^3+3AW),\quad
0=\operatorname{Tr}(A^4+6A^2W+W^2),\\
0&=\operatorname{Tr}(A^5+10A^3W+5AW^2),\quad
0=\operatorname{Tr}(A^6+15A^4W+15A^2W^2+W^3),
\end{aligned} \tag{3.4}$$
i.e. **two affine linear equations, two quadrics, a cubic** in $W$ (naive Bézout after slicing: 12).

**Transverse real solution with signs.** From roots of $X^{2d}-1$, pairs $u,v$ give
$A_i=(u+v)/2$, $W_i=(u-v)^2/4$; assign $1,-1$ to the distinguished embedding, conjugate pairs to the other
real embeddings, two conjugate blocks per nonreal pair. Need rank five of the $W$-gradients of (3.4): the
pair contribution to $H_j$ is $\frac j2\frac{u^{j-1}-v^{j-1}}{u-v}=\frac j2h_{j-2}(u,v)$,
$h_k=\sum_{l\le k}u^{k-l}v^l$. Cases ($r+2s=d$): $r\ge6$ — five nondistinguished real embeddings,
$u=e^{i\theta}$, $h_k=U_k(\cos\theta)$, five distinct cosines; $s\ge3$ — adjacent upper-half-plane pairs at
indices $(1,2),(3,4),(5,6)$ of $e^{ij\pi/d}$, columns $(c_ke^{ik\phi})_{k=0}^4$ with
$c_k=\sin((k+1)\pi/2d)/\sin(\pi/2d)\ne0$ and six distinct midpoint angles, so any five columns form a
rescaled Vandermonde matrix; $d=9,r=5,s=2$ — the eight upper-half-plane roots give eight columns spanning a
five-space, the distinguished column is nonzero, choose four to extend it. Real implicit function theorem
gives nearby trace-zero $A$ with the same ranks, signs and distinct values over a real open set. "We do not
need the particular root-of-unity values to belong to $K$."

**Regular pencil on a four-dimensional slice.** The first two affine constraints have independent linear
parts, common solution of dim $d-2$; choose an affine four-space with a transverse real solution (open).
Pencil condition with five simple determinant roots is a nonempty Zariski open condition, checkable once
over $\bar F$ (parameter space geometrically integral, $F$-parameters dense in each real chart). Certificate
in split coordinates: $A=(-4,-3,-2,-1,0,1,2,3,4,0,\dots)$, $W_i=0$ for $i\ge7$, variables
$W_3,\dots,W_6$, $W_1,W_2$ eliminated:
$$\det(H-\lambda Q)=-36\bigl(3485\lambda^5+15900\lambda^4+457\lambda^3-60984\lambda^2-49218\lambda+1260
\bigr),$$
whose bracket reduces mod 7 to $-\lambda(\lambda^4-3\lambda^3-2\lambda^2+1)$ — degree five, coprime to its
derivative. "Extra zero slots do not change the calculation." [C]

**Field point on the slice.** Half-circle from a nonsingular matrix to its negative; positive eigenvalue
count $j\to5-j$ in unit steps; a crossing between two and three gives rank four of signature $(2,2)$; its
parameter is a real root of a quintic over $F$, hence in $F$, and splits over $F$. The cone's vertex is off
the intersection (the determinant derivative is proportional to the other form at the kernel vector), so
projection to the split quadric surface is finite there. Near the transverse real solution the two quadrics
and cubic cut a smooth real arc; a ruling gives a nonconstant map to $\mathbb P^1$; approximate its
parameter over $F$; the fiber lies on a plane of the cone over $F$, where the other quadric and the cubic
have an isolated transverse real intersection of residue degree $\le6$ by Bézout. "The only auxiliary root
extractions needed are a quintic, square roots and a degree-at-most-six equation", so degree-six closure
suffices.

**Recovery and scope.** Nonzero $W$-values make $E$ étale; a second real embedding with negative sign makes
$W$ a nonsquare; the $2d$ distinct $z$-values make $1,z,\dots,z^{2d-1}$ an $F$-basis; exactly two values
are real; both real embeddings restrict to the specified one; Newton finishes. The same approximation works
near **any** distinct pair choice with the right signs and rank-five $W$-Jacobian — for a totally real
nonic, points over $F$ arbitrarily close to a fully ordered solution of all **sixteen** trace conditions.
"**Exact vanishing of traces seven through sixteen remains open.**" And: "The field need not be closed in
the ordinary topology."

### 3.3 `seven-traces.md` — seven coefficients via two planes, threshold $d\ge14$

**Ambient.** $F$ closed under real roots of polynomials of degree $\le7$ (so $M_8$); $K=F(y)$ **totally
real** of degree $d\ge14$.

**Theorem.** There are $A,W\in K$, $W>0$ at the designated embedding and $<0$ elsewhere, with
$$P(X)=N_{K/F}\bigl((X-A)^2-W\bigr)=X^{2d}+\sum_{j=0}^{2d-8}a_jX^j$$
irreducible with precisely two real roots, and $B(\rho)=y$ for **both** real roots. For $d\ge17$, degree-six
closure suffices. "The result does not prove the analogous reduction in degree 18 for a totally real
nonic." [P]

**Method.** Fixing $A$ leaves two quadrics and two cubics in $W$; put one quadric and one cubic on a common
plane and solve the remaining pair there; build the first plane as a line plus a plane of directions (15
slots: seven-dimensional pencil; 17 slots: one vector at a time).

**Identities.** $H_m=[\sum_k\binom{m}{2k}a^{m-2k}w^k]$; for $[a]=0$, homogenizing $H_2=H_3=0$ gives
$$V=\{(W,h):[W]+h[a^2]=0,\ [aW]+h[a^3]/3=0\},\qquad\dim V=d-1,$$
origin $R=(w,1)$, general element $hR+(x,0)$ with $[x]=[ax]=0$. With $J,C$ the homogenizations of
$H_5/5,H_7/7$ and $C(X,X,X)=C(X)$, put
$$j=aw+a^3,\ f=3aw+5a^3,\ c=3aw^2+10a^3w+3a^5,\ q=w+3a^2,\ g=w^2+10a^2w+5a^4;$$
$$J(x,z)=[axz],\quad J(R,x)=[jx],\quad C(x,z,t)=[axzt],\quad 3C(R,x,z)=[fxz],\quad
3C(R,R,x)=[cx],\quad dH_4(x)=2[qx],\quad dH_6(x)=3[gx]. \tag{3.5}$$

**Real certificate conditions.** With $p,y_0,v,u$ independent and $[\,\cdot\,]$ orthogonal to
$\mathbf1,a$, $U=\langle p,y_0\rangle$: (1) the plane $\langle p,y_0,R\rangle$ lies on $J=C=0$ with
nonsingular Jacobian of $H_4,H_6$ along $p,y_0$ at $R$; (2) $D_0$ cut by the five conditions
$J(p,T)=J(y_0,T)=C(p,p,T)=C(p,y_0,T)=C(y_0,y_0,T)=0$, containing $U$, and on $D=D_0/U$ the forms $J(T)$,
$C(p,T,T)$ descend and vanish on $\langle v,u,R\rangle$; (3) on that plane the conditions
$C(y_0,T,T)=C(T)=0$ have nonsingular Jacobian in $v,u$ at $R$; (4) the row list
$$\mathcal L=(\mathbf1,a,ap,ay_0,ap^2,apy_0,ay_0^2,av,apv,au,apu,j,fp) \tag{3.6}$$
has full row rank through entry 9 (15 slots) / 13 (17 slots), giving $\dim D=d-8$; (5) at 15 slots the
pencil generated by $J(T)$ and $3C(p,T,T)$ has simple determinant roots with $J$ nonsingular. The two
Jacobian conditions are the nonvanishing of
$$\det\begin{pmatrix}[qp]&[qy_0]\\ [gp]&[gy_0]\end{pmatrix},\qquad
\det\begin{pmatrix}[fy_0v]&[fy_0u]\\ [cv]&[cu]\end{pmatrix}. \tag{3.7}$$

**Approximation rule used throughout.** If a system has independent differentials in the variables to be
chosen, the nearby real solution persists under perturbation of earlier data; if the product of the
nonlinear degrees is at most the permitted degree, choose a complementary affine slice over $F$ transverse
near the solution; the resulting real point is isolated over $\bar F$ by transversality, of degree $\le$
that product by Bézout, so its real coordinates lie in $F$. Linear equations are eliminated first; the
rule applies in projective charts; "the use of the implicit function theorem throughout concerns ordinary
real data and open conditions, not closure of $F$ under limits."

- **Line (§4.1).** Approximate $a$ with $[a]=0$; choose $p$ with $J(p)=C(p)=0$ at degree six (rows
  $\mathbf1,a,ap,ap^2$). For fixed $p$ solve $J(p,y_0)=C(p,p,y_0)=J(y_0)=C(p,y_0,y_0)=0$ (two linear, two
  quadratic, plus brackets; gradients independent by the first six rows of (3.6) reordered) and also
  $C(y_0)=0$ (seventh row). To avoid a degree-12 step use a line on the two quadrics: at the real solution
  $v$ also satisfies everything plus $J(y_0,v)=C(p,y_0,v)=0$, so the quadrics contain the line through
  $y_0,v$ with $C(y_0,y_0,v)=0$ initially; vary $v$ at infinity keeping all but that condition to make
  $C(y_0,y_0,v)\ne0$ (first nine rows of (3.6)); approximate the first point by the degree-four rule and
  the varied direction with the two extra polar conditions likewise, then take the nearby simple real root
  of $C$ as $y_0$. This variation serves **only** line selection; the original $v$ returns in §4.2.
- **Plane (§4.2).** 17 slots: choose $v$ at infinity in $D_0$ on $J(T),C(p,T,T)$ (nine rows), then $u$
  imposing also $J(v,u)=C(p,v,u)=0$ (eleven), then a vector near $R$ in the chart $h=1$ with both polar
  conditions (thirteen) — each step degree $\le4$. 15 slots: use the pencil lemma, $D$ varying continuously
  in rational matrix charts. Then lift to $D_0$ over $F$; on the plane impose $C(y_0,T,T)=C(T)=0$ (degrees
  two and three, transverse, degree-six rule); the whole plane of $\langle p,y_0,T\rangle$ lies on
  $J=C=0$ by polarization.
- **Completion (§4.3).** On that plane impose $H_4=H_6=0$ (degrees two and three, transverse near $R$, by
  the first determinant of (3.7)). Then $z=A+\sqrt W$ has $2d$ distinct values, $K(\sqrt W)$ is a field
  ($W<0$ somewhere), $z$ generates it, $y$ is a polynomial in $z$, both real embeddings restrict to the
  given one, Newton gives the coefficients.

**Seven-dimensional pencil lemma (§5).** $B=F(i)$ has square and cube roots of everything, so contains the
roots of polynomials through degree four. *Splitting observation:* every separable degree-seven polynomial
over $F$ splits over $B$ — remove real roots; if six nonreal remain with group $G\le S_6$, conjugation is
three disjoint transpositions, the outer automorphism of $S_6$ turns it into one transposition, four letters
are fixed by conjugation, each stabilizer field is real of degree $\le6$, hence $F$; so $G$ fixes all four
and has order $\le2$; the splitting field is nonreal, so it is $F(i)$. *Lemma:* on a seven-dimensional space
with $Q$ nonsingular and $\det(H-tQ)$ separable, each real common-null three-space persists under small real
perturbations and is defined over $F$ if the forms are. Proof: diagonalize via $T=Q^{-1}H$ with distinct
$\lambda_i$ and $Q$-orthogonal eigenvectors of weights $q_i$; $L+TL\subseteq L^{\perp_Q}$ of dim 4, so
$L_1=\{z\in L:Tz\in L\}$ has dim $\ge2$; the map $L_1\to L/L_1$ has nonzero kernel, giving $0\ne z$ with
$z,Tz,T^2z\in L$ and $\sum_iq_iz_i^2\lambda_i^m=0$ for $0\le m\le5$; the $6\times7$ Vandermonde kernel is
spanned by $(1/f'(\lambda_i))_i$, so up to scale
$$z_i^2=\frac1{q_if'(\lambda_i)},\qquad L=\langle z,Tz,T^2z\rangle .$$
All entries nonzero $\Rightarrow$ independent; every sign choice works; the spaces are distinct modulo
simultaneous sign reversal (write a candidate as $h(T)z$, $\deg h\le2$; $T^2h(T)z\in L$ plus independence
of the first five iterates forces $h$ constant). These **64** choices continue locally; conjugation
preserves the continued real space; over $F$ everything is over $B$; a conjugation-invariant space defined
over $B$ descends to $F$ by reduced row echelon form.

**Certificates (§6).** Rows $(a_i,w_i,p_i,(y_0)_i,v_i,u_i)$; the 49 scalar equations are $H_1,\dots,H_7$
plus the brackets of $x,\ ax,\ jx,\ cx$ for $x=p,y_0$; $ab,\ fb,\ ap^3,\ ap^2y_0,\ apy_0^2,\ ay_0^3$ for
$b=p^2,py_0,y_0^2$; $x,\ ax,\ jx,\ fpx,\ apx,\ ay_0x,\ ap^2x,\ apy_0x,\ ay_0^2x$ for $x=v,u$; and
$ab,\ apb$ for $b=v^2,vu,u^2$. The checker freezes the 49 variables, differentiates the Lagrange
interpolant at nodes $0..7$ exactly, and certifies inverse norms in exact fractions via
$\|I-B'M\|_\infty<1/2$, $\|M^{-1}\|_\infty\le2\|B'\|_\infty$:

| slots | residual $<$ | radius $\epsilon$ | Jac. inv. | rank minor | second | first |
|---|---|---|---|---|---|---|
| 15 | $10^{-72}$ | $10^{-60}$ | 635 | 572 | 12 | 2 |
| 17 | $10^{-40}$ | $10^{-24}$ | 414 | 508 | 33 | 2 |

Hence $x\mapsto x-(D_0')^{-1}G(x)$ is a contraction on the box with a fixed point; minors stay nonsingular;
sign margins $10^{-3}$; centers separated by $>10^{-6}$. Pencil test: the bordered determinant
$$d(t)=\det\begin{pmatrix}H-tQ&L^t\\ L&0\end{pmatrix},\quad
Q=\begin{pmatrix}\mathrm{diag}(a)&j\\ j^t&0\end{pmatrix},\quad
H=\begin{pmatrix}3\,\mathrm{diag}(ap)&fp\\(fp)^t&0\end{pmatrix}$$
is a nonzero multiple of the determinant on $\ker L$, degree $\le7$; truncation (48 or 55 decimals),
inverse-norm bounds and Sylvester bounds (13×13, inverse norm $<10^{18}$) prove the true degree is seven
with simple roots. `check_seven.py` with `seven-15.json`, `seven-seed.json` [C]; `work/audit_flags.py`
independently matched the 49 equations and 21 rank entries [C].

**Enlarging and limits (§7).** Append zero slots, perturb added ones to small negative $w_i$ with distinct
new real centers (original 49 variables compensate by the implicit function theorem); for 16 slots restrict
$D$ to a seven-space through $\langle v,u,R\rangle$ and use the pencil lemma; $d\ge17$ uses the 17-slot
construction. More generally $K\times F^k$ with $\ge15$ real slots and any number of complex pairs; the
algebraic construction works in an $F$-basis; the polynomial may be reducible, of degree $2([K:F]+k)$.
"**The result does not require any unbounded-degree trinomial operation. Thus the earlier bounded-degree
obstruction still prevents concluding real closedness from these steps alone.**" For totally real degree 15
the polynomial has degree 30 with tail from degree 22; the next trace is quartic in $W$.

**§8: degree 14.** With 14 slots only six coordinates remain in $D$; save one by a line at infinity
parametrized by an element and its centered square, with $a$ satisfying an extra cubic chosen **before**
the line. Take $[p]=0$, $[p^2]=14$, $y_0=p^2-\mathbf1$, and
$$[ap^k]=0\ (0\le k\le6),\qquad [a^3(p^2+\mathbf1)]=0 . \tag{3.8}$$
Then every polynomial of degree $\le6$ in $p$ is orthogonal to $a$, so $p,y_0\in V$ and their line lies on
$J=C=0$. The identity, valid in the full homogenized $V$ including finite points:
$$3C(p,p,T)-3J(y_0,T)=3[aW]+h[2a^3p^2+3a^3]=2h[a^3(p^2+\mathbf1)]=0$$
(using $3[aW]=-h[a^3]$). "Merely making the leading terms proportional at infinity would not suffice." The
six rows cutting out $D_0$ are $\mathbf1,a,ap,ap^2,ap^3,ap^4$, so $\dim D_0=9$ and $\dim(D_0/U)=7$.
Approximation: $p$ on hyperplane and sphere (cost $\le$ quadratic), then $a$ via (3.8) (cost $\le$ cubic),
with rows $\mathbf1,p,p^2,p^3,p^4,p^5,p^6,a^2(p^2+\mathbf1)$. Output: **irreducible degree 28, tail from
$X^{20}$**. Certificate: 44 equations in 70 variables, radius $10^{-70}$, residual $<10^{-82}$, inverse
norms $2182,21,52,2$; `seven-14.json`; `work/audit14.py` confirmed row-span equality with the 49 old
equations after substitution, and checked the homogeneous identity and cubic [C].

### 3.4 `arbitrary-traces.md` — any *fixed* $k$ vanishing traces

**Correction at the head (see §5).** The construction works, but "the conclusion already holds for all
sufficiently large dimensions over the real solvable numbers $L$… Thus the fixed-$k$ theorem does not by
itself distinguish $M$ from $L$."

**Theorem.** $F\subset\mathbb R$ closed under real roots of $X^j+aX+b$ for all $j\ge2$. For any $k\ge2$
there is an effective $N_0(k)$ such that with $n=N+1$, $N\ge N_0(k)$, for **any** finite étale $E/F$ of
dimension $n$ with the real signature of $X^n-X$, and any conjugation-compatible assignment of the roots of
$X^n-X$ to the slots, the generators in $E$ are dense in a real neighborhood of that list on
$$[x]=[x^2]=\cdots=[x^k]=0, \tag{3.9}$$
the neighborhood depending only on the slots. Hence every sufficiently small open box near $X^n-X$ in
$$X^n+c_{k+1}X^{n-k-1}+\cdots+c_n \tag{3.10}$$
contains an equation over $F$ with exactly the prescribed root algebra. [P]/[R]

**Recursion.** For scalar equations $[c_ix^{d_i}]=0$, select $h$ of maximal degree $d\ge2$ and solve it
**last** along $x+ty$: (1) find $y$ with $[c_iy^{d_i}]=0$ for $i\ne h$; (2) with $y$ fixed find $x$ with
$$[c_iy^jx^{d_i-j}]=0\ (i\ne h,\ 0\le j<d_i),\qquad [c_hy^jx^{d-j}]=0\ (2\le j<d). \tag{3.11}$$
Then the line solves all unselected equations and the remainder is
$$[c_hy^d]t^d+d[c_hx^{d-1}y]t+[c_hx^d]=0, \tag{3.12}$$
which division by a nonzero leading coefficient makes a permitted trinomial. If real roots through degree
$b$ are available, omit the second row when $d\le b$ ($b=3$ original, $b=8$ octic, $b=4$ possible via the
quartic formula). The count vector decreases lexicographically.

**Dimension rule.** $B=\sum_i(d_i+1)$ including linears; $B_*$ = its max over the tree starting from
$1,\dots,k$; a sufficient bound is
$$N_0(k)=1+k\binom{B_*+1}{2}.$$
Base list $z$ = one zero plus all $N$-th roots of unity; **exponent** $a$ = the vector taking $\zeta^a$ on
nonzero slots and $0$ on the zero slot (and $1$ for the constant vector, exponent 0, value 1 at the zero
slot). Invariant: $x_0$ has exponent $r$ and vanishes at the zero slot, coefficients have exponents
$\gamma_i$, and $a_i=\gamma_i+d_ir$ are nonzero and mutually distinct (initially $a_i=i$). Reference
equations vanish by summing roots of unity, and gradients are independent because $c_{i,0}x_0^{d_i-1}$ have
distinct exponents $a_i-r$ (invertible Fourier matrix, nondegenerate trace pairing). Choose $s$ so
$$a_i+js\qquad(0\le j\le d_i,\ \text{all }i) \tag{3.13}$$
has no repetition or zero: equal slopes never conflict; two different slopes give $\le k$ forbidden residues
mod $N$.

**Sizes.** `check_arbitrary_traces.py` visits **both** children at every node for two $k=5$ examples: with
$b=4,N=4095$ it checks **8 663 nodes** including a genuine degree-five trinomial step; with $b=8,N=511$ it
checks **503 nodes**; sufficient dimensions **4096** and **512**, "not minima. The script checks only the
combinatorics of the reference choices." [CC]

**Simple trinomial root.** At reference vectors every mixed moment in (3.13) vanishes, "which is why a
direct substitution of roots of unity would fail." The one-variable-$y$ map into
$[c_ix^{d_i-j}y^j]$ has gradients $jc_{i,0}x_0^{d_i-j}y_0^{j-1}$ with residues (3.13) minus $r+s$, hence
independent; by the real implicit function theorem one can prescribe any sufficiently small list, in
particular zero except for small nonzero entries at $(h,1),(h,d)$. Works for $d=2$.

**Descent.** Induction claim: at every node there are coefficient and point neighborhoods such that any
real solution in the point neighborhood is approximable arbitrarily closely by $E$-valued solutions for the
**same** coefficients, neighborhoods taken in the fixed real slot model independently of $E$. Choose $y$,
apply the first child to get $y'\in E$, continue the second child's solution near $x$, approximate it by
$x'\in E$, take the simple real root of the selected equation on $x'+ty'$; all coefficients in $F$, result
in $E$. "Reference powers of roots of unity and intermediate real witnesses were used only for existence
and transversality. They were never assumed accessible as elements of the prescribed algebra."

**Prescribing.** For $y$ of degree $d$, $K=\mathbb Q(y)$, $\delta$ as in §3.1, any even $n\ge2d$ meeting the
rule, and
$$E=(K(\sqrt\delta)\otimes_{\mathbb Q}F)\times F(i)^{(n-2d)/2},$$
every sufficiently nearby box of (3.10) contains $G$ with **either** real root giving
$$y=\frac{[YD(u)]}{G'(\rho)},\qquad D(X)=G(X)/(X-\rho).$$
For $F=M$ this gives an arbitrarily long initial run of zero coefficients with a prescribed target and
arbitrary control of the rest, "at the cost of the large degree". **Gap:** "no way to take the last real
root of (3.10) in general. In particular choosing $k=n-2$ violates the dimension rule, and a limiting
argument in $\mathbb R$ would not prove membership in $M$."

### 3.5 `independent-auxiliaries.md` — one independent field, then one trinomial

**§1.** For $m\ge5$ set $D_m=2(2m-2)!/2^m$ ($D_5=2520$, $D_9=81\,729\,648\,000$).
**Theorem.** For $\alpha$ real algebraic of degree $d$, $m\ge d$ with ($\#$real conjugates of $\alpha$) $+
(m-d)\ge3$, $m\ge5$, and any finite Galois $B/\mathbb Q$, there is a rational irreducible $H$ of degree
$D_m$ with: exactly **two real roots**; group $S_{D_m}$; splitting field linearly disjoint from $B$; and for
**either** real root $t$, the trinomial $Z^{2m}-tZ+t$ is separable with exactly two real roots, and for
**either** of those $\rho$, $\alpha\in\mathbb Q(\rho)$ with a **single rational recovery formula valid for
all four choices**. One may include the normal closure of the target in $B$ and arbitrarily many previous
auxiliary fields. [P]/[R]

**Consequence.** For $F\subset\mathbb R_{\rm alg}$ containing $\mathbb Q$ and closed under the real
trinomial operations: $F=\mathbb R_{\rm alg}$ **iff** for an unbounded set of $m$, with a fixed excluded
$B_m$ at each, **every** rational polynomial of degree $D_m$ with group $S_{D_m}$, exactly two real roots
and splitting field disjoint from $B_m$ has at least one root in $F$. One may test just an arbitrary
nonempty real open patch of monic polynomials of this signature per $m$. "It is the **last** trinomial that
introduces the target. The reduction supplies no reason to think that an arbitrary polynomial of this
signature and group is directly solvable."

**§2.** $n=2m$, $A=\mathbb Q[\alpha]\times\mathbb Q^{m-d}$ with the identity embedding as distinguished
label. $X_n\subset\mathbb P^{n-1}$ = first $n-2$ elementary symmetric functions zero, a smooth geometrically
integral complete intersection of degree $(n-2)!$ (at most one double entry, no higher multiplicity; zero
list excluded; power sums cut the same scheme with full-rank Vandermonde Jacobian; connectedness gives
integrality). Divide by the $2^m$ pair swaps with the label twist, using coordinates
$$a_i=\frac{x_{i+}+x_{i-}}2,\quad d_i=\Bigl(\frac{x_{i+}-x_{i-}}2\Bigr)^2,\quad
\bigl[(a_ia_j)_{i\le j}:(d_i)_i\bigr],$$
which have no common zero on $X_n$ and give a rational model (write $a\otimes a$, $d$ in rational bases of
$\operatorname{Sym}^2A$, $A$). Setting $a_k=1$ recovers all $a_i/a_k$, $d_i/a_k^2$: the generic fiber has
$2^m$ points, so the image $C$ is geometrically integral of degree $2\deg(X_n)/2^m=D_m$, smooth on the open
set with nonzero center vector and distinct roots.

**Real section.** No real point of $C$ has all $a_i=0$ (else the $d_i$ would be distinct roots of $Y^m+b$
with $\ge3$ real entries, and $b\ne0$). A positive definite form on $A\otimes\mathbb R$ gives $q(a)=1$ as a
compact real affine model ($q$ nonzero on the real curve since a rank-one product tensor with nonzero center
vector scales to $a\otimes a$ with $a$ real, and then $d$ is real). The distinguished $d_*>0$ somewhere
(take a simple real trinomial with two real roots, group them at this label, conjugate pairs elsewhere, two
conjugate blocks per complex-label pair; parity allows this). On $d_*>0$ both real roots are in the
designated pair and the region is smooth. **Two real intersections:** start with the height $d_*$ and
perturb; by compactness maxima stay in the positive region; make the maximum unique and nondegenerate
(incidence $\ell v'(s)=0$ is smooth since $v'(s)\ne0$; Sard for the height projection; ties broken by
varying the height); cut just below the maximum: exactly two transverse real intersections, stable under
small perturbations.

**Monodromy and specialization.** Full symmetric sectional monodromy (Kadets, arXiv:1809.07293) on the
integral image in its span, so geometric $=$ arithmetic group and the generic splitting field is regular.
On $ab\ne0$ the function $t=a^n/b^{n-1}$ (*a* = the trinomial's linear coefficient) is scaling-invariant
and generically finite; a general hyperplane separates $t$-values. Take $H$ = polynomial of those
$t$-values; apply Hilbert irreducibility with real approximation (Serre, ch. 3, §3.5) to the compositum with
$B$: a rational hyperplane in the open region has group $S_{D_m}$ disjoint from $B$, and exactly the two
real intersection points give real $t$-values.

**Last operation.** Normalize by $-a/b$: $G(Z)=Z^n-tZ+t$, pair data rational over $\mathbb Q(t)$ in
$A\otimes\mathbb Q(t)$. With $U=(A\otimes\mathbb Q(t))[Z]/(g)$, $u=Z\bmod g$, $\alpha_A=(\alpha,0,\dots,0)$,
$Q(Z)=G(Z)/(Z-\rho)$:
$$\alpha=\operatorname{Tr}_{U\otimes_{\mathbb Q(t)}\mathbb Q(\rho)/\mathbb Q(\rho)}
\Bigl(\alpha_A\frac{Q(u)}{G'(\rho)}\Bigr),$$
the factor after $\alpha_A$ being 1 at slot $\rho$ and 0 elsewhere; $t=\rho^n/(\rho-1)$. "The formula uses
only $\rho$ and rational coefficients."

**§3. Degree-20 auxiliary for a totally real nonic.** **Theorem.** For any totally real nonic
$K=\mathbb Q[\alpha]$ and any finite Galois $B/\mathbb Q$ there is an irreducible rational $R$ of degree 20
with exactly two real roots, splitting group $S_{20}$, splitting field disjoint from $B$, such that
**either** real root suffices to construct every conjugate of $\alpha$ with field operations, cubic
equations, and one cubic Bézier crossed with a cubic graph per root. [P]+[C]

Mechanism ($D_K$ criterion of the imported *RealAlgebraicsProject* notes): trace-zero $a,b,c\in K$,
$z=a+xb+yc$, $p_j=\operatorname{Tr}(z^j)$,
$$Q=6p_4-p_2^2,\qquad G=18p_5-5p_2p_3,\qquad R(x)=\operatorname{Res}_y(G,Q),$$
with normalization immaterial; a simple root of the resultant gives $y$ from the linear subresultant
$L(x)y+J(x)$ as $y=-J(x)/L(x)$; degree 20, squarefreeness and $L$ a unit mod $R$ are open. Writing the
characteristic polynomial of $z$ as $T^9+AT^7+IT^6+BT^5+JT^4+\cdots$, Newton gives
$$B-A^2/3=-Q/24,\qquad J-2AI/3=-G/90,$$
so it is $U(T)^3+V(T)$ with $U=T^3+AT/3+I/3$, $\deg V\le3$; cross $(U(T),-V(T))$ with $Y=X^3$ on a short
rational interval isolating the root; recover $T$ by a cubic and undo the generator change. Disjointness
from the normal closure of $K$ handles a $K$ with no proper subfield; otherwise require the nine $z$-values
distinct at every intersection. "A nonic with a cubic subfield is already covered by two cubics."

*Generic group.* Over $\bar F$ the parameter space is nine linear forms with row sum zero in each column;
split rational example rows
$$\begin{pmatrix}1&-4&3\\4&-3&4\\-2&0&-1\\-1&-3&0\\3&2&-4\\-4&0&1\\3&-4&-4\\2&-1&-4\\-6&13&5\end{pmatrix}.$$
Mod $59,13,139$ the factor types are $20$, $1+19$, $1+2+3+3+11$ $\Rightarrow$ transitive, doubly
transitive, transposition $\Rightarrow S_{20}$. A second split example has eight real roots, so the
discriminant changes sign on real open sets and is not a constant times a rational square function, hence
cannot become a square after closing the constants (in the rational polynomial ring, all exponents even
over $\bar F$ would force even exponents over $\mathbb Q$); the geometric group is a normal subgroup of
$S_{20}$ containing an odd permutation, so $S_{20}$. Distinctness of the $z_i$: a coincidence would be a
fixed rational linear relation on the whole transitive 20-point section, but on a line a quartic and
quintic cannot have twenty distinct common points without a common component, excluded by the finite
resultant and constant nonzero leading coefficients. For prescribed $K$ the geometric parameter space is
linearly identified with the split one; all embeddings real, so the two-real-root open set persists; apply
Hilbert with $B$ and the normal closure of $K$.

*The $q_3$ instance.*
$$T^9-4T^8-148T^7+461T^6+6268T^5-13296T^4-81715T^3+88440T^2+151202T+1 .$$
`check_auxiliary20.py` uses three integer vectors in the power basis and replaces $v$ by
$9v-\operatorname{Tr}(v)$; it computes the resultant by exact multiplication matrices, verifies the linear
subresultant, and proves the two real roots lie in $(1/2,1)$ and $(3,4)$. Factor types mod $19,7,17$: $20$,
$1+19$, $2+7+11$ $\Rightarrow S_{20}$. **Its only quadratic subfield is imaginary** (nine complex pairs)
while the target splitting field is totally real, so the intersection is trivial by the normal subgroups of
$S_{20}$ — disjointness for this specialization **independently of Hilbert irreducibility**. The degree-20
polynomial is 21 integer coefficients in `q3-auxiliary20.txt` (`--emit` regenerates). "This is an explicit
reduction of $q_3$, **not a construction of either auxiliary root**." [C]

**§4 Scope.** "The two independent-field results are sufficient conditions. For a negative answer they would
propagate any missing target to infinitely many independent missing symmetric fields. For a positive answer
one needs access to at least one of the auxiliary specializations for each target."

**§5. A proper field over which one trinomial layer gives everything.** There is a single
$F\subset\mathbb R_{\rm alg}$ with
$$F\cap\mathbb Q^{\rm tr}=\mathbb Q,\qquad
(LF)_{\le k}\cap\mathbb Q^{\rm tr}=L_{\le k}\cap\mathbb Q^{\rm tr}\ \ (k\ge2),\qquad
\mathbb R_{\rm alg}=\!\!\bigcup_{\substack{m\ge5,\ t\in F\\ \rho\in\mathbb R,\ \rho^{2m}-t\rho+t=0}}\!\!\!
\mathbb Q(\rho),$$
the same $F$ for all $k$, and the last union restrictable to the specific two auxiliary and two trinomial
roots per target. "Adding all these auxiliary roots to the solvable starting field does **nothing to the
totally real part** even after closing under real octics. But over this enlarged field every real algebraic
number can be obtained using just one additional trinomial and field arithmetic."

*Proof of triviality.* Enumerate targets each infinitely often; at each step use §1 with $B$ containing the
previous auxiliary fields and the target's normal closure; let $F$ be generated by both real roots.
Totally real part: in a finite product of symmetric groups $\sigma$ (conjugation) acts nontrivially in every
factor, and the normal subgroup it generates contains every $A_{n_j}$ (commutators with single-factor
elements give nontrivial even elements; simplicity). An element with all conjugates real is fixed by that
normal subgroup; an element of the compositum of the two-real-root fields is also fixed by
$\prod_jS_{n_j-2}$, whose projections onto the sign factors are independent surjective. Together they
generate the product, so the element is rational.

*Bounded steps.* A finite group has a **chain of bound $k$** if it has a subgroup chain to 1 with all
indices $\le k$ (no normality). This passes to subgroups, quotients, extensions, and holds for $S_k$. For
totally real $\gamma\in(LF)_{\le k}$: take the normal compositum $N$ of the finitely many $E_j$ and a finite
solvable Galois $S$ containing the used members of $L$, and a finite Galois $T\supset N$ containing the
tower (adjoin at each stage all roots of all conjugates). Then $\operatorname{Gal}(T/N)$ has a chain of bound
$k$; for the totally real normal closure $D$ of $\gamma$ and the image $J$, $D^J=D\cap N$ is solvable over
$\mathbb Q$ (project to $\prod S_{n_j}$; the kernel is solvable as a subgroup of $\operatorname{Gal}(S/
\mathbb Q)$; the normal closure of conjugation projects onto a subgroup containing every alternating factor,
so the quotient is solvable and acts on the totally real Galois field $D\cap N$). Hence $D^J\subset L$; the
chain gives a tower of degrees $\le k$ with all intermediate fields real.

*Properness.* $k=4$: bounded steps preserve solvability. $k=8$: a totally real $S_9$ root such as $q_3$
cannot lie in $L_{\le8}$ — a solvable quotient of $S_9$ has kernel containing $A_9$, which has no proper
subgroup of index $\le8$. "For the particular $F$ just built, $M=\mathbb R_{\rm alg}$ is equivalent to
$F\subset M$, and the same equivalence holds with real octics. This does not establish either containment."

### 3.6 `sparse-degrees.md` — free auxiliary degrees *and* signatures

**Sparse construction theorem.** Choose any unbounded set of integers $\mathcal N$; for each $n\in\mathcal
N$ any admissible $1\le r_n\le n$, $r_n\equiv n\pmod 2$ (even requiring the roots to lie in any preassigned
nonempty open configuration of $n$ distinct roots with that signature, stable under conjugation). Then there
are monic irreducible rational polynomials with **strictly increasing** degrees in $\mathcal N$, groups
$S_n$, those signatures, **jointly linearly disjoint** splitting fields, such that: choosing **any one real
root** of each, adjoining them to $L$, then allowing real square roots and real roots of
$$X^{2p}-uX+u \tag{3.14}$$
($p$ odd prime, $u$ previously available) gives **all real algebraic numbers**. "Only trinomials with two
distinct real roots are needed. In the cyclic-extension step $p$ is the degree of the extension. In the
final step it can be arbitrarily large." Examples: any sparse sequence of odd primes, one polynomial at
most per prime, each with a **unique** real root; avoid any prescribed finite Galois extension per degree.
"The construction is existential. The extra auxiliary roots have not been obtained by trinomials alone."

**Pre-trinomial field.** Using only odd degrees with one real root, let $A$ be generated by the chosen real
roots over $\mathbb Q$, and $U$ = real part of the maximal solvable extension of $A(i)$. Then $U$ is **pseudo
real closed**; $A$ has no irrational totally real elements and the totally real elements of $U$ are exactly
the solvable totally real numbers; and every real algebraic number is obtained by **one** real trinomial
over $U$. "In particular $U$ itself is proper… The solvable closure is relative to the auxiliary field, so
one cannot assume it is available in the original question."

**§2 Real specialization lemma.** For $X$ smooth geometrically integral quasi-projective of positive
dimension over $\mathbb Q$, $V$ a nonempty open patch of the smooth real locus, index of $X_{\mathbb Q(i)}$
equal to one: for every sufficiently large $n$ (uniform threshold) there is a degree-$n$ field $H$ with
normal closure of group $S_n$, linearly disjoint from any prescribed finite Galois field, with exactly $r$
real places, and from **each** real embedding of $H$ one gets a point of $V$ by at most one real quadratic
extension. Machinery: the **Hilbert square** $Y$ of a smooth projective compactification (locally at a
colliding pair keep the midpoint, the projective direction of the difference, and the **square** of the
scale of the difference; positive/negative values describe two real points / a conjugate pair); all pairs of
distinct nonreal conjugate points and all real double points with real direction lie in one component $M$ of
$Y(\mathbb R)$; build a rational degree-one zero-cycle on $Y$ with real support in $M$ from closed points over
$\mathbb Q(i)$ of degrees with gcd one (coincident lists $\Rightarrow$ $m$ diagonal double points; disjoint
$\Rightarrow$ $m^2$ mixed pairs, every real member being a conjugate pair); then a smooth curve $C\subset Y$
through the support with its real points on one circle meeting $W$ (construct the circle by a supported
diffeomorphism, approximate the defining functions in $C^1$ by real homogeneous sections of large even
degree divided by the matching power of $\sum X_j^2$, impose exact zeros by interpolants, handle the nonreal
support by dividing/multiplying by a sum-of-squares vanishing there, then Bertini plus independent first
derivatives at the support); then $|nD|$ contains a simple divisor with exactly $r$ real points in the arc
$I$ and $(n-r)/2$ nonreal pairs (Abel-map openness of sums of $g$ terms $[x-P]$ with $x\in I$, and of
$[z+\bar z-2P]$; two reserved submersive blocks of the abundant type; coincidences avoidable in the fiber);
very ampleness, sectional monodromy, Hilbert with real approximation, and finally a primitive element
realizing any prescribed open root configuration.

**§3 Index lowering.** Build from $X$ a variety where the lemma applies, retrieval needing only real
**cyclic** prime-degree steps: on deleting a proper closed subset the index of a smooth variety over a number
field does not change (Bertini curve through a closed point; two base-point-free complete systems of
successive multiples with rational members avoiding a finite set; subtract degrees). Compute the index over
$k=\mathbb Q(i)$; for $p^a\|$ index choose a closed point of degree $d$ with $v_p(d)=a$, $m=p^a$, a Sylow
$p$-subgroup $G\le S_m$, and
$$X'=\bigl(X^m\setminus\text{all pairwise diagonals}\bigr)/G$$
(over $\mathbb Q$, free action, smooth, geometrically integral, open real patch of real distinct entries).
The new index divides the old and is prime to $p$, via a rational zero-cycle of degree
$\binom{d}{m}m!/|G|$, prime to $p$ since the coefficient of $T^{p^a}$ in $(1+T)^d$ mod $p$ is $d/p^a\ne0$.
Iterate. A point of the quotient patch lifts to an ordered tuple over a finite real Galois extension with
group $\le G$; a subnormal series with factors of order $p$ gives the cyclic steps.

**§4 One list.** Enumerate all such varieties with a countable basis of real patches; for each index-one
request apply §2 at a larger degree, avoiding all previous splitting fields and the extra Galois field.
Then every index-one listed variety already has points in each patch over the real quadratic closure of $A$,
and every listed variety over any real algebraic overfield of $A$ closed under real cyclic prime steps.
Passage to coefficients in $B\supset A$ closed under positive square roots: descend to a number field
$b\subset B$, enlarge $b$ by a square root of an element positive at the selected real embedding and
negative at all others (so every real place extends the selected one), take Weil restriction (product of
conjugates after complexification, smooth geometrically integral; impose the patch in the selected factor).
"This last property implies pseudo real closedness since positive square roots force a unique ordering and a
smooth real point is the local condition."

**§5 Trinomials give the cyclic steps.** Over $B\supset L\cup A$ closed under positive square roots and
(3.14), use a surface over $B$ depending on a degree-$m$ étale $B$-algebra $T$ with a selected real
embedding: label $m$ unordered pairs of roots of $X^{2m}+aX+b$ by the embeddings of $T$; equivalently a monic
quadratic $g$ over $T$ with polynomial norm the trinomial (coefficients in a $B$-basis). Geometric
integrality from the first $2m-2$ elementary symmetric functions (the list has $\ge2m-1$ distinct entries by
the derivative; Vandermonde rank; projective complete-intersection connectedness plus smoothness). If $T$ is
a **real cyclic extension of $B$ of odd prime degree $p$**, Kummer gives $w^p=c\in B(i)^\times$ and
$g=X^2-w^2$ has norm $X^{2p}-c^2$ (linear coefficient zero is allowed by the surface), so the surface has a
$B(i)$-point; the patch with $ab\ne0$ and both real roots in the selected pair (e.g. $X^{2p}-X-1$) has a
$B$-point by §4; rescaling by $-a/b$ gives $X^{2p}-uX+u$, $u=a^{2p}/b^{2p-1}$, whose two real roots lie in
$B$; at either one the normalized quadratic at the selected embedding vanishes, which for a field $T$ would
force every conjugate quadratic to vanish there, contradicting separability. **Hence $B$ has no nontrivial
real cyclic extension of odd prime degree** (and no quadratic one inside the reals). Then the unrestricted
§4 assertion applies with $T=B(\alpha)\times B^{m-[B(\alpha):B]}$ for an odd prime $m\ge[B(\alpha):B]+2$,
forcing $[B(\alpha):B]=1$.

**§6 What the auxiliaries alone do.** $U$ is closed under positive square roots and real cyclic prime
extensions ($U(i)$ is the maximal solvable extension of $A(i)$ and has none nontrivially; conjugation
preserves it, so real and imaginary parts give the equality). Recovery over $U$ with $D'=T[X]/g$:
$$\alpha=\operatorname{Tr}_{D'\otimes_UU(\rho)/U(\rho)}
\Bigl(z\,\frac{(G(X)/(X-\rho))|_{X=x}}{G'(\rho)}\Bigr).$$
Properness: a finite normal compositum of the auxiliary fields has group a product of symmetric groups; the
normal subgroup generated by conjugation contains every alternating factor; a totally real element is fixed
also by the product of point stabilizers, which surjects onto all sign factors; hence rational. For
$\gamma\in U$: descend to a finite subcompositum including $i$; over the normal compositum the normal closure
of the steps is solvable; the maximal totally real Galois subextension of the base is solvable by the
commutator argument (or by projecting away the Gaussian factor); so the normal closure of any totally real
element of $U$ is solvable. "A totally real nonsolvable field therefore witnesses properness."

**§7 Remaining gap (verbatim).** "The proof permits arbitrary prescribed signatures, degrees from a sparse
list, and free choice of one real root per polynomial. It does **not** permit specifying the auxiliary
polynomial itself. Intersecting an open set of configurations near a trinomial does not put the polynomial on
the exact trinomial locus. Obtaining the required auxiliary numbers by the allowed operations alone, or
proving an obstruction that persists through unbounded towers, remains unresolved."

### 3.7 `two-squares.md` — two simultaneous squares in a prescribed nonic

Uses the offset method of the repository's Y1a, Q3, R2; $P$ = full construction field; the original MO
operations do not include the offsets of §5.

**Result.** For any totally real nonic $K$ there are a real field $B$ with $[B:\mathbb Q]\le3$ and **two
fixed nonproportional positive definite binary quadratic forms** $Q,R$ over $B$ such that
$Q(s,1)=u^2$, $R(s,1)=v^2$ has solutions in $K\otimes B$ whose nine real slopes are dense in
$\mathbb R^9$; the slopes may be required to generate the algebra over $B$ (a field in the primitive case).
"All these solutions can be generated using a single integral multiplier on one genus-one curve… The
coordinates here are elements in a presented degree-nine algebra. Their real numerical values are still to
be constructed."

**Construction.** Choose $b$ generating $K$ whose conjugate rows span dimension nine over the normal
closure (approximate a unit vector, clear denominators; transitivity gives a nonzero determinant). Take
$p>3$, outside $7,11,31$, unramified there and avoiding that determinant's norm; a small positive rational
$e$ with positive valuation at $11,31,p$; $f(t)=\prod_i(t-eb_i)$, $F=(t-1)f(t)$; the unique monic quintic
$r$ with $q=r^2-F$ of degree $\le4$. At $e=0$:
$$r_0=t^5-\tfrac12t^4-\tfrac18t^3-\tfrac1{16}t^2-\tfrac5{128}t-\tfrac7{256},\qquad
65536\,q_0=2688t^4+768t^3+324t^2+140t+49,$$
strictly positive on the real projective line, discriminant $3^57^9/2^{71}$ before scaling. For small $e$,
$E:y^2=q(t)$ is genus one with **two real components** and good reduction at the three primes; origin
$O=(1,r(1))$; $P_i=(eb_i,r(eb_i))$ conjugate, and all ten points are prescribed by $y=r(t)$.

**Independence.** No nonzero integral combination of the nine points is torsion. In a local parameter the
sum is $X+Y+O((X,Y)^2)$, so torsion in the reduction kernel has residue-characteristic power order; over an
unramified field of odd residue characteristic that kernel is torsion free (the quadratic coefficient of
$[p]$ is a multiple of $\binom p2$; with parameter valuation $m\ge1$ the linear term of $[p]$ has valuation
$m+1$). At 11 and 31 all $P_i$ reduce to $A=(0,-7)$ and $O$ to $D=(1,63)$ (ordinate $Y=256y$); the order of
$[A-D]$ is 3 at 11 and 2 at 31, verified by showing the two $2m\times2m$ Taylor matrices are singular mod
$(\ell,m)=(11,3),(31,2)$, so the divisor is $m(A-D)$. Hence $\sum_iP_i$ reduces to $0$ at 11 and to an
order-two point at 31: **not torsion**; averaging over Galois shows $\sum m_i=0$. At a prime above $p$ the
nine points reduce to the same smooth point; translating that lift to the origin, the parameter takes values
$ueb_i+O(e^2)$ with common unit $u$; a torsion relation vanishes by the unramified-kernel calculation, and
reducing $\sum_i m_i\sigma b_i=0 \bmod{\mathfrak p}$ for all group elements contradicts the unit determinant.

**One point to two forms.** The identity component of $E(\mathbb R)$ is a circle; $([2k]P_i)_i$ is dense in
the product of nine circles (Kronecker; a character killing the subgroup would give an integral relation
among doubled points); the $t$-coordinate covers the whole real projective line; all operations rational in
$K$. The projective involution $J$ interchanging the two upper and two lower roots is **unique** (put roots
at $\pm ia,\pm ib$; then $J:t\mapsto-ab/t$; uniqueness from three images; the Galois orbit of the partition
has size $\le3$), so $J$ has a matrix $M$ over a real $B$ of degree $\le3$, trace zero, determinant $d>0$.
Choosing a $B$-basis $U,V$ of the $-d$-eigenspace of binary quadratics and $W$ in the $+$ eigenspace:
$$W^2=Q(U,V),\qquad q_h=R(U,V);\qquad\text{over }\mathbb R:\quad Q=U^2+4abV^2,\quad
R=C\bigl(U^2+(a+b)^2V^2\bigr),\ C>0,$$
with $U=t^2-ab$, $V=t$, $W=t^2+ab$. Then $s=U(t,1)/V(t,1)$, $u=W(t,1)/V(t,1)$, $v=y/V(t,1)$ at the
multiples; distinct coordinates give a generator by Vandermonde; for a primitive nonic the minimal polynomial
stays irreducible over $B$ ($[KB:K]\le3$ divisible by $[B:\mathbb Q]$ when the latter is 2; a cubic
reducibility over $K$ would give a cubic subfield).

**Explicit inputs.** $q_3$ with $(p,e)=(41,1271/90909091)$; $\mathrm{PSL}_2(8)$ with
$(17,527/90909091)$; mod-$p$ irreducibility and nine Frobenius powers forming a normal basis supply the unit
determinant; positivity, smoothness, both local orders and the rank example are checked by
`check_two_squares.py` [C].

**Six forms under two open rank tests.** For $s\in K_P$ with $\rho_j^2=Q_j(s)$, $Q_j=a_jt^2+2b_jt+d_j$
positive definite, $1\le j\le6$, local branches $h_j=\pm\sqrt{Q_j}$, $D_ch=(t-c)h'-h$, the tests are:
(1) the six columns $(h_j''(s_i))_i$ with entries $(a_jd_j-b_j^2)/\rho_{ji}^3$ are independent;
(2) for some $i$ the eight columns $1$, $(D_{s_i}h_j)(s_k)$, $1/(s_k-s_i)$ on the other eight rows have
nonzero determinant. Both hold on an open set (split example $s_i=0..8$, $Q_j=t^2+j$, positive signs) [C].
**The missing parameter is an octic:** with a rational pole $z$ and $g_m=(t-z)^{-m}$, $m=1,2$, the
determinant with columns $1,D_ch_1,\dots,D_ch_6,D_cg_1,D_cg_2$ is, up to a fixed nonzero factor, a
polynomial of degree $\le8$ in $c$; multiplying row $i$ by $(s_i-z)^3$ and letting $z\to s_i$ leaves only
$2(c-s_i)$, so for rational $z$ close enough the determinant has a simple real root near $s_i$, **which lies
in $P$ by the real octic rule**. Choose $z$ also so that the six second derivatives with $g_1'',g_2''$ are
independent (quotient by the first six derivative columns; the image of $((s_i-z)^{-3})_i$ spans the
three-dimensional quotient, and it and its $z$-derivative are generically independent). With $H$ the linear
combination of the eight functions, the curve is $(x,y)=(H',tH'-H)$; the base $H=Ag_1+Bg_2$ is a cubic
Bézier in $1/(t-z)$; $B\ne0$; no partial sum has zero second derivative at a selected embedding. Sign
control: with $n=(t,-1)^T$ and $LL^T=M_j=\begin{pmatrix}a_j&-b_j\\-b_j&d_j\end{pmatrix}$, apply $L^{-1}$,
offset by the signed distance $|\lambda|$, apply $L$ — the summand is exactly $\lambda M_jn/h_j$; "only uses
positive square roots, affine maps and the offset rule". Recovery: $y-cx$ takes a $P$-value at the chosen
slot; the intersection is isolated since its derivative is $(t-c)H''$ and $s_i\ne c$; $H'(s)\notin P$ (else
differentiating the determinant in $c$ would give zero there), and a degree-three intermediate field is
excluded by real cubic closure.

**The explicit gap.** "Any six-form solution passing the two tests suffices. The determinant proof spends one
octic in the line parameter, beyond the purely linear method of Q3. Sections 1–4 supply two forms in the
actual field. **No construction of the other four at the same slope is established here.**" The earlier joint
linear argument used seven forms in degree nine: "This leaves a gap of four forms. Neither density nor
separate successes with different slopes fill it." A third fixed form raises the genus to 5, so simple
multiplication on the elliptic curve cannot supply it.

### 3.8 The coefficient-removal ladder at a glance

| note | traces | hypotheses | field | extractions | tail |
|---|---|---|---|---|---|
| `real-octics.md` **[ptr]** | 4 | $n\ge9$, $\ge1$ real root, $\ge3$ pairs | $M_8$ | $\le8$ | from $X^{n-5}$ |
| `local-traces.md` | 4 | $n\ge9$, near a *prescribed* trinomial | $M_8$, $M$ if $s\ge7$ | $\le6$ (+quartic) | $X^n+c_5X^{n-5}+\cdots$ |
| `six-traces.md` | 6 | $d\ge9$ | closed under real sextics | quintic $+\le6$ | $X^{2d}+\sum_{i\le2d-7}$ |
| `seven-traces.md` | 7 | $d\ge14$ totally real | closed under real septics | quintic $+\le6$ | $X^{2d}+\sum_{i\le2d-8}$ |
| `seven-traces.md` §7 | 7 | $d\ge17$ | closed under real sextics | as above | as above |
| `arbitrary-traces.md` | any fixed $k$ | $n\ge1+k\binom{B_*+1}{2}$ | closed under trinomials | exponents $\le k$ | $X^n+c_{k+1}X^{n-k-1}+\cdots$ |

Two recurring remarks: every entry uses only **bounded-degree** operations, so none can finish; and $k=n-2$
is always outside range — for `arbitrary-traces` it violates the dimension rule, and for the rest the number
of trace equations is fixed while the degree is not.

## 4. Obstructions, Counterexamples & Ruled-Out Routes

### 4.1 The master obstruction: no bounded-degree tower can finish

Stated four times in the session, in four different forms. The sharpest quantitative form is
`inverse-trees.md` §1: with $L$ as base, arbitrary field arithmetic, **one counted operation per real
root of any polynomial of degree $9$ through $80$**, all real root steps through degree eight free, the
explicit tower $f^{(m)}(X)=t_f$ still costs exactly $m$ sequential steps for one root and $(9^m-1)/8$ for
all roots. Hence

> even allowing all polynomials of degrees through 80 in place of the trinomials, no **uniform** number
> of steps above degree eight suffices for all elements of $M$ [P]+[C].

Two subordinate facts supply the "why":

* **Group-theoretic.** The first-contact group $H\hookrightarrow A_m$ ($A_5$ for $M$, $A_9$ for $M_8$) is
  simple; a proper subgroup of $A_9$ has index $\ge9$ (point stabilizer), and the classification in §2.1
  shows every first-drop block shape needs $q\ge m$, hence exponent $\ge2m$. So no operation of degree
  $\le m-1$ can perform the first change of group. [P]
* **Exponent-theoretic.** Under the unrestricted-exponent accounting, recovering a specified leaf set of
  the $f$ tree requires $\sum_j\max\{0,\lfloor\log_9(n_j/2)\rfloor\}\ge N$ ($N$ = distinct internal vertices
  on the paths). For one leaf $N=m$, so **all exponents through 17 plus octics miss every leaf** of that
  totally real tower, although every leaf lies in $P$. [P]+[C]

Consequences the session draws explicitly: `seven-traces.md` §7: *"the earlier bounded-degree obstruction
still prevents concluding real closedness from these steps alone"*; `arbitrary-traces.md`: *"$k=n-2$
violates the dimension rule"*; `two-squares.md`: six square forms are enough but only two exist;
`sparse-degrees.md`: the auxiliary roots themselves are not produced by trinomials. The obstruction is not
proved for arbitrary tower shapes — it is proved for (i) bounded maximum exponent with sequential
accounting, (ii) a single fixed exponent against one variable family, (iii) fixed $k$ trace systems.

### 4.2 Obstruction: no rational or elliptic moving block family

For $q\ge5$, $r\ge2$, $n\ge qr$ the *unlabelled* curve of a partition of $qr$ roots into $q$ blocks of size
$r$ has gonality at least
$$\Bigl\lceil\frac{(n-2)!}{2\,(r!)^q\,q!\,(n-qr)!}\Bigr\rceil\ \ge\ 6,$$
with exact values $630$ (quintic case, labelled degree-ten curve $C_K$) and $20\,432\,412\,000$ (nonic,
degree 18). Proof machine: pull a degree-$e$ function back to the ordered-root curve $X_n$; a symmetric
function gives $e|B|\ge n!$; a non-symmetric one is moved by some transposition, which fixes $(n-2)!$
points above the simple branch, and the diagonal of $\mathbb P^1\times\mathbb P^1$ then forces
$(n-2)!\le2e|B|$. Since a source dominating $C$ has gonality $\ge$ that of $C$, **not even a tower of
covers of the line with product of degrees $<630$ dominates the labelled degree-ten curve**. [P]

Scope: excluded are rational and elliptic **families with a moving normalized parameter**, even when the
block field varies. **Not** excluded: isolated points, higher-genus bases, target-dependent towers,
arbitrary arithmetic points. The five-transitively-conjugate-real-lines configuration survives as a
genuine descent problem and must not be dropped.

### 4.3 Obstruction: $24217\mid N(N-1)$ for maps from other ordered trinomial curves

Let $K=\mathbb Q[Y]/(Y^5-7Y^3-2Y^2+8Y-1)$, disc $=24217=61\cdot397$, group $S_5$. Let $F'$ be a
coefficient field whose **normal closure over $\mathbb Q$ misses the splitting field $E$** — this includes
$L$, and is strictly stronger than $y\notin F'$. Then any nonconstant $F'$-map $X_N\to C_K$ from another
ordered trinomial curve (or ordinary permutation quotient) requires
$$24217\mid N(N-1),$$
and the same for a map to a curve dominating $C_K$ when both maps are over $F'$. **Every $N<794$ is
excluded.** The four classes are $0$, $1$ and the mixed classes $794$, $23424$ modulo $24217$. [P]

Mechanism, in brief: over $\mathbb Q$ use $C_0=X_{10}/(S_2)^5$; for odd $p\nmid N(N-1)$, $X_N$ has good
reduction and rows of the Jacobian give a Vandermonde, so the reduction is smooth; unramified-cohomology
proper base change at $p\in\{61,397\}$ trivializes inertia on $H^1(\mathbb Q_\ell)$, and faithfulness of the
label action on $H^1(C_0)$ (else invariants on differentials give a same-genus quotient, contradicting
Riemann–Hurwitz) forces $E\subset UF'$ with $U$ unramified at $p$ — impossible, since a compositum of two
Galois fields neither containing an $S_m$-extension cannot contain one. Degree 18 works with any ramified
odd $p\nmid18\cdot17$.

**Crucial scope.** "It obstructs maps over the coefficient field, not points." And: "neither the
first-contact table nor the map obstructions establish absence of individual arithmetic points over the
permitted union of coefficient fields."

### 4.4 No fixed finite menu of sources

For any finite list of smooth projective sources over $\mathbb Q$ — high genus allowed — there is a totally
real $S_m$ target whose $C_K$ none of them dominates. Construction: an odd $p\nmid2m(2m-1)$ good for all
sources (spreading out), a monic degree-$m$ polynomial Eisenstein at $p$ with distinct real roots, and
squarefree reduction patterns $(m-1,1)$, $(2,1^{m-2})$ at two other large primes (weak approximation);
transitivity + double transitivity + a transposition give $S_m$; the splitting field ramifies at $p$; apply
the inertia argument source by source. [P] The session immediately adds the honest limitation: *"This still
allows a source chosen in response to the target's ramification."* So 4.4 rules out *uniform* families of
attacks, not the problem.

### 4.5 Traps, counterexamples and false inferences to avoid

| # | trap | exact content | source |
|---|---|---|---|
| T1 | $A_5$ has a transitively-acting dihedral subgroup of order 10 | so a degree-six fixed field is acquired **without** producing a quintic root; the naive "$A_m$ at first acquisition" inference fails when earlier group drops left a transitive subgroup | `decisive-curves.md` |
| T2 | the minimal norm does not split over one root field | at exponent $2m$ the unique irreducible polynomial is a norm of a quadratic over the root field; conjugate quadratics live over conjugate fields and coexist only over the normal closure — "usually it does **not** factor into $m$ quadratics over that one field" | `decisive-curves.md` |
| T3 | a sign-free point is useless | a real point on the curve with no real trinomial root supplies no projector; "a claim about every real or $M_*$-point, disregarding the sign, is unwarranted" | `decisive-curves.md` |
| T4 | the pair-sum resolvent alone is insufficient | five selected pairs must be *disjoint*; a five-cycle on five of the ten vertices gives five pairs covering half the vertices, so a criterion must also test the product of the reconstructed quadratic factors | `decisive-curves.md` |
| T5 | five transitively conjugate real lines | a genuine descent obstruction in the genus-5 real-points argument (four-node adjugate); not removable by a cheap perturbation | `real-points.md`, `HANDOFF.md` |
| T6 | unbounded gonality is not an obstruction | §5 of `real-points.md` exhibits unbounded-gonality examples where the real construction works — but they are **independent trinomial fibers**; the twists need coordinated choices | `real-points.md` |
| T7 | the exponent gap does not survive base change to $L$ | $v(d)=1/p$ uses a transcendental residue; over $L$ one already has $p^{1/p}$, and the nearest-exponent distinction is not re-proved. "No counterexample to real closedness follows." | `unbounded.md` |
| T8 | fixed-$k$ trace vanishing cannot separate $M$ from $L$ | a binomial recursion already gives fixed-$k$ vanishing over $L$; hence 4/6/7-trace theorems are not evidence about real closedness | `HANDOFF.md`, `arbitrary-traces.md` |
| T9 | weight $\ne$ degree | the $888\times888$ determinant has weight 1638, but its degree in the projective parameter is not known | `HANDOFF.md`, `translated-offset.md` [ptr] |
| T10 | $\ge2430$ is a generic bound | the older translated determinant has projective degree $\ge2430$ generically; the newer one is 1638 by weight — neither is a lower bound on the construction | `HANDOFF.md` |
| T11 | disjointness alone does not give a descent | independent auxiliary fields prevent direct recovery; "do not infer disjointness alone makes a descent possible" | `HANDOFF.md` |
| T12 | a real neighborhood is not a solution | "root configuration open sets alone do not imply exact trinomial specialization"; density in a patch is not membership of the central point | `sparse-degrees.md`, `local-traces.md` |
| T13 | a rational point on the B5 curve is conditional | the global point is conditional on Colliot-Thélène; only the local input (all nine partition types, $p=2,3,5,7$) is unconditional | `HANDOFF.md` |
| T14 | assuming a quintic field over $M$ would be circular | if trying to prove nonexistence, "avoid assuming the existence of a quintic field over $M$; that alone would already give a negative answer" | `real-points.md` §6 |
| T15 | the seven-trace method does not improve degree 18 | "No improvement to the degree-18 transform of the totally real nonic is claimed"; the seventh trace adds a second cubic, leaving type $(2,2,3,3)$ | `seven-traces.md` §8 |

### 4.6 Ruled-out routes, with the reason

| route | verdict | reason |
|---|---|---|
| reach a totally real quintic by bounded-degree steps from $L$ | excluded | $A_5$ simple; exponent $\ge2m=10$ needed at first drop (§2.1) |
| rational/elliptic family of block shapes as universal source | excluded | gonality $\ge6$; $630$ / $20{,}432{,}412{,}000$ (§4.2) |
| uniform finite menu of source curves | excluded for any fixed menu | inertia at a target-chosen prime (§4.4) |
| map $X_N\to C_K$ with $N<794$ | excluded | $24217\mid N(N-1)$ (§4.3) |
| fixed $k$ vanishing traces as a route to closure | excluded | $k=n-2$ violates the dimension rule; also over $L$ (§T8) |
| fixed single exponent $e<n$ against the $n=3p$ family | excluded over $\overline{\mathbb Q}(t)$ and over fixed solvable $K$ | residue inseparability / ramification (§T7) |
| unbounded gonality as a negative criterion | rejected | independent fibers work (§T6) |
| sign-blind, resolvent-only, or disjointness-only criteria | rejected | T3, T4, T11 |
| two square forms for a nonic | insufficient | six forms plus two rank tests needed; four missing (§3.7) |

---

## 5. Retractions / Corrections & Subtle Caveats

### 5.1 Corrections the session made against itself

| # | correction | detail |
|---|---|---|
| K1 | **`arbitrary-traces.md` headline weakened** | a binomial recursion already gives fixed-$k$ vanishing over $L$; the note's own abstract was therefore over-strong as evidence about $M$. "Correction added at the top of `arbitrary-traces.md`." |
| K2 | **dimension typo in `local-traces.md`** | the field-size threshold was printed wrongly (an $n-5$ in place of the correct count); corrected. The result itself (four traces at a prescribed trinomial from degree 9) survives. |
| K3 | **first group drop $\ne$ first acquisition of a root** | `decisive-curves.md` originally read as "$\operatorname{Gal}=A_m$ at the first step containing a root". Corrected: at first *acquisition* the previous $H$ need not be the original group and only has no fixed letter. The corrected theorem uses $D_0=F(y')$, $q_0=[D_0:F]$, $r_0=[T:D_0]$ and handles the intransitive case by the bounded-step observation. |
| K4 | **$A_5$ order-10 counterexample added** to that correction | see T1; without it the corrected statement would again be false. |
| K5 | **the naive "minimal norm splits" claim dropped** | replaced by the normal-closure caveat (T2). |
| K6 | **sign condition inserted** | the labelled norm criterion acquired a necessary real-root / sign-admissibility clause (T3). |
| K7 | **seven forms $\to$ six forms** | `two-squares.md` proves that six simultaneous squares plus two open rank tests suffice, by changing the line and using a real octic determinant with a forced simple root — an improvement over the seven used in Q3/R2. Still four forms short. |
| K8 | **1638 vs $\ge2430$** | the older translated-offset determinant has projective degree $\ge2430$ generically; the newer $888\times888$ determinant has weight 1638. Both statements are true; the weight is not the projective degree (T9, T10). |
| K9 | **circularity admitted in `real-points.md`** | "The real witness is constructed using the quintic itself, so it is circular as an accessibility proof." The §4 equivalence (one point on the 34 quadrics in 35 variables $\Leftrightarrow$ all five roots) is a reduction, not a construction. |
| K10 | **`HANDOFF.md` self-criticism, verbatim** | "A binomial recursion already gives fixed-$k$ vanishing over $L$… Do not pursue fixed-$k$ vanishing, split-twist density, open boxes or bounded steps on their own. Focus on the actual acquisition of a totally real quintic in $M$ or a totally real nonic in $M_8$, or a rigorous obstruction to a named mechanism for that step." |
| K11 | **the priority reversal** | "The user asked whether continuing to spend the full budget on nonics made sense, and I said no. Prioritize unrestricted trinomials." The newest layer is `sparse-degrees.md`, not the nonic machinery. |
| K12 | **"avoid further restrictions on a hypothetical negative"** | recorded as a standing instruction: necessary conditions on restricted towers are not wanted. |
| K13 | **the $f$-tree is explicitly not a counterexample** | "No lower bound here limits an arbitrary PowerPoint construction… These results do not decide whether the $f$ roots are in the unrestricted field $M$ or $M_8$." |

### 5.2 Caveats that limit what the results mean

**C1.** *Density is not the exact locus.* Every "open box" result — real patches, root configurations, real arcs, neighborhoods of a prescribed trinomial — is a statement about an open set. The specialization to an exact trinomial, or to a named point, is the missing step in `sparse-degrees.md`, `independent-auxiliaries.md`, `local-traces.md` and `real-points.md` alike.

**C2.** *Only 4, 6 or 7 coefficients are exact.* The trinomial $X^n+aX+b$ has every coefficient below degree $n-2$ equal to zero. The ladder in §3.8 removes 4 (locally), 6, or 7 of them — plus, in the degree-18 nonic transform, coefficients at degrees 17 down to 12. Degrees 11 down to 2 remain, and nothing in the session removes them.

**C3.** *Six and seven traces leave the original algebra.* `six-traces.md` **chooses** the quadratic extension; `seven-traces.md` uses real sextics ($d\ge15$) or real septics ($d\ge14$). The original $M$ admits neither. This is exactly why `local-traces.md` (four traces, inside $M$) is kept separate: "the older four-coefficient theorem acts **inside** the original algebra. These notes vary the quadratic extension."

**C4.** *No degree-18 nonic gain from the seventh trace.* "No improvement to the degree-18 transform of the totally real nonic is claimed." At fixed $A$ the system on a seven-dimensional affine space has type $(2,2,3,3)$; at $d=9$ one needs two quadrics and two cubics in $\mathbb P^7$, which the session does not do.

**C5.** *Group $\ne$ abstract automorphism group.* Over the parameter line the geometric automorphism group of the labelled curve is $N_{S_{2m}}((S_2)^m)/(S_2)^m=S_m$. "This does not determine the full abstract geometric automorphism group."

**C6.** *The normalized parameter misses the binomial fibers.* The real-root criterion $t<0$ or $t>T_n=n^n/(n-1)^{n-1}$ for $Z^n-tZ+t$ is stated away from branch values and for the normalized form; the projective binomial fibers $ab=0$ are not covered.

**C7.** *$\operatorname{Gal}(EL/L)=A_m$ is used, not derived here.* The argument ($L$ contains $\sqrt{\operatorname{disc}}$, $E\cap\mathbb Q^{\rm solv}$ is the discriminant field, $A_m$ perfect) is recorded but not independently checked; it is the load-bearing input for every "$q\ge m$" statement.

**C8.** *Named conditional inputs.* Colliot-Thélène (the global B5 point); Hilbert irreducibility with real approximation (Serre, *Topics in Galois Theory*); the Hilbert-square construction; the $S_6$ outer automorphism (descent of the real planes in `seven-traces.md` §5); Bertini/Lefschetz and inversion of adjunction for `nonic-b5.md` [ptr]. Each is a real theorem, but each is a place where an error would propagate silently.

**C9.** *$F$ is a field, not a closure operator.* The `independent-auxiliaries.md` statement is about one specific $F$ with $F\cap\mathbb Q^{\rm tr}=\mathbb Q$ and $(LF)_{\le k}\cap\mathbb Q^{\rm tr}=L_{\le k}\cap\mathbb Q^{\rm tr}$ for every $k$. It does **not** say that adjoining $F$ is transparent for all properties, and it is not the PRC field $U$ of `sparse-degrees.md` §1 (C15).

**C10.** *Checkers verify sub-parts.* `check_decisive.py` covers combinatorics and genera, not the geometric proofs; `check_seven.py` establishes real configurations by exact arithmetic and a contraction argument but "does not verify the entire geometric proof"; `check_two_squares.py` checks small order, normal-basis primes and the open rank checks; `check_offset.py`/`check_translation.py` need NumPy and, for the pole check, `python-flint`. No checker validates a proof.

**C11.** *Independent fibers are not coordinated twists.* Real points, gonality examples and real arcs all work on *separate* trinomial fibers. The twist is a coordinated choice of five (or nine) pairs at one slope; "neither density nor separate successes with different slopes fill it."

**C12.** *Pointwise is not uniform.* The degree-72 system is solved at $q=31/63$ (and at infinitely many rational inputs, for group and real count), but that does not construct an arbitrary target uniformly. `orderings.md` gives density of complete orderings for signatures $(13,3),(12,2),(11,1),(11,3)$ — density, not a section.

**C13.** *The criterion is an iff with an existential over earlier fields.* "$y\in M_*$ **iff** some earlier allowed $F\subset M_*$ with no target root has a sign-admissible point." This characterizes membership inside the tower; it is not a decision procedure, and it quantifies over all earlier $F$.

**C14.** *Disjoint splitting fields do not compose descents.* `independent-auxiliaries.md` and `sparse-degrees.md` produce linear disjointness precisely so the auxiliary does **not** contaminate the totally real part — which also means it supplies no information about it. "Do not infer disjointness alone makes a descent possible."

**C15.** *Two different properness theorems.* `sparse-degrees.md` §6: the totally real elements of $U$ are exactly the solvable totally real numbers. `independent-auxiliaries.md`: $F\cap\mathbb Q^{\rm tr}=\mathbb Q$. Different fields, different proofs (product of symmetric groups vs. a quadratic linear system), similar-looking conclusions. Do not merge them.

**C16.** *The normal-closure hypothesis is strong.* §4.3 needs the normal closure of $F'$ over $\mathbb Q$ to miss $E$. That holds for $L$, but it is strictly stronger than $y\notin F'$. Maps over a general $F'\supset\mathbb Q$ with $E\subset\overline{F'}$ are untouched.

**C17.** *Exceptional parameters are excluded everywhere.* $t\ne0,T_n$; $v\ne0$; $ab\ne0$; $u=a^{2p}/b^{2p-1}\ne0$; the $s_i$ distinct; the center $a$ orthogonal to the powers $0..6$; the six derivative columns independent. Each is an open condition with a stated witness, but the witnesses are not re-checked against every later specialization.

**C18.** *Nothing posted, no repo edits.* Stated in every note; the session is pure output. The `work/` scripts are exploratory and are not proofs.

**C19.** *The $A_9$ benchmark's independence is specific.* `9.9.11729467378561.1` (Klüners–Malle 9T33) is independent of the earlier $S_9$ examples "even with solvable and octic towers" — not independent of the toolkit, and not a new closure result.

**C20.** *Slopes are algebra elements, not numbers.* In `two-squares.md` the coefficients live in a constructed field $B$ of degree $\le3$ ("not numerical access to the unknown $s$"). The gap is not numerical: only two of the six forms exist at the *same* slope.

---

