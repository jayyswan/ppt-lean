# Globalizing the golden-ratio slice of Engine S

2027-01-02 UTC · Claude (Opus 5.5) · Front 5 · Full $P$ · [proof-review] unless marked

**Outcome.** The global step left open in [Paired Auxiliaries §6](Wall-Paired-Auxiliaries.md)
is a point, over a field in $P$, on one explicit surface $V_K$ cut out by trace
equations (Proposition 1). Every **family** of such points is of one of two kinds
(Proposition 2). In the first, all settings in the family give the same field $K$.
In the second, the family carries an $A_n$-action, so it has the huge gonality of
[Special Curves Theorem G](Wall-Special-Curves.md). Only engine-dominated curves
escape that bound. So the global step is the positive test of
[Sine Way Around §4](Wall-Sine-Way-Around.md), restricted to this slice. The slice
adds one thing the full engine lacks: no obstruction at 2 for $n=3^r$ (Codex §6).
It also loses one parameter. The wall is unchanged.

## 1. Question and relevance gate

Codex §6 builds settings $a=2\eta/11$, $b=1$, $\eta=\varphi^{1/n}$, for which
$H=C_n+aC_{n-1}+b$ passes every local test at 2, for any $K$ split at 2. What is
missing is a **global** choice of $(a,b)$ in a field $B\subset P$ with
$B(x)=BK$ for a root $x$ of $H$.

*Uniform statement.* For all $n$ and all totally real $S_n$ fields $K$: the
settings for this slice reaching $K$ form the $B$-points of a twist $V_K$ of one
fixed surface. Any curve of such settings is isotrivial, or it has geometric
monodromy containing $A_n$.
*Outcomes.* A curve of the second kind with dense $P$-points would give a
construction for $K$. If every curve were isotrivial, the slice would reduce to
sporadic points of $V_K$.

## 2. The trace form of the slice [proof-review, numerical check]

Let $C_0=2$, $C_1=X$, $C_{j+1}=XC_j-C_{j-1}$.

**Proposition 1.** Let $B$ be a field of characteristic zero, $E/B$ of degree $n$,
and $x\in E$ a generator. Then the characteristic polynomial of $x$ over $B$ is
$C_n+aC_{n-1}+b$ for some $a,b\in B$ if and only if
$$
\operatorname{Tr}_{E/B}C_k(x)=(\operatorname{Tr}_{E/B}x)^k\qquad(2\le k\le n-1).
$$
Then $a=-\operatorname{Tr}x$, and $b$ is fixed by $\operatorname{Tr}C_n(x)$.

*Proof.* Lift $x_i=z_i+z_i^{-1}$. The $2n$ values $z_i^{\pm1}$ are the roots of
$z^{2n}+az^{2n-1}+bz^n+az+1$ (Audit §5.4). Their elementary symmetric functions
$e_2,\dots,e_{n-1}$ vanish and $e_1=-a$. By Newton, $p_k=(-a)^k$ for $k\le n-1$,
and $p_k=\sum_i C_k(x_i)=\operatorname{Tr}C_k(x)$. Conversely, the traces for
$k\le n-1$ fix the power sums of $x$ up to order $n-1$, and hence all but the
constant coefficient of its characteristic polynomial. They agree with those of
$C_n+aC_{n-1}$ for $a=-\operatorname{Tr}x$. $\square$

[CHECK_chebyshev_slice_traces.py](scripts/CHECK_chebyshev_slice_traces.py)
[numerical, 50 digits] confirms the identities for $(n,a,b)=(7,0.3,0.2)$ and
$(11,-0.41,1.3)$ to $10^{-48}$, and the failure at $k=n$.

So the settings reaching $K$ over $B$ are the points of
$$
V_K(B)=\{x\in K\otimes B:\ \operatorname{Tr}C_k(x)=(\operatorname{Tr}x)^k,\ 2\le k\le n-1,\ x \text{ generates}\},
$$
which means $n-2$ equations in $n$ coordinates. Over $\overline{\mathbb Q}$, $V_K$
is the surface of ordered roots of the plane family, twisted by the $S_n$-torsor
of $K$. For the crossing one also needs the designated root in $(-2,2)$, which
holds for $2|a|+|b|<2$.

## 3. Families of settings [proof-review]

**Proposition 2.** Let $D$ be a geometrically irreducible curve over a field
$B\subset P$, with settings $a,b\in B(D)$ not both constant, such that
$B(D)(x)=K\cdot B(D)$ for a root $x$ of $H$ over $B(D)$. Let $\Delta$ be the image
of $D$ in the settings plane, and $M$ the geometric monodromy group of $H$ over
$\Delta$. Then $M=1$ or $M\supseteq A_n$ ($n\ge5$).

*Proof.* The arithmetic monodromy $G_\Delta\le S_n$ of $H$ over $B(\Delta)$ has
$M$ as a normal subgroup. The roots lie in $N\cdot B(D)$, where $N$ is the normal
closure of $K$. The absolute Galois group of $B$ acts on them through $K$'s
representation, whose image contains $A_n$. This image lies in $G_\Delta$, so
$M$ is normalized by a group containing $A_n$. The only such subgroups of $S_n$
are $1$, $A_n$ and $S_n$. $\square$

$M=1$ is the **isotrivial** case: $H$ has constant splitting field along
$\Delta$, so every point of $\Delta$ gives $K$. This is a curve on $V_K$ over $B$
with constant field data (a Tschirnhaus family). If $M\supseteq A_n$, then $D$
dominates the Galois closure $\tilde\Delta$, which has a faithful $A_n$-action. So
$\operatorname{gon}(D)\ge\operatorname{gon}(\tilde\Delta)$, and Theorem G applies.
Gonality at most 10 is excluded for $n\ge8$. Engine curves are untreated there
(Special Curves §5 table), so they remain.

**What this rules out.** Curves of settings with small monodromy along which
specializations reach $K$. No solvable or degree-$\le10$ family of settings can
carry $K$ unless it is isotrivial.

**What it leaves.** (i) Isotrivial curves on $V_K$: their points over $B$
satisfy Codex's costs, with $[B:\mathbb Q]\ge n$ and at least $2n/3$ input
elements (Paired Auxiliaries §6.1). (ii) Engine curves dominating the
$A_n$-curve $\tilde\Delta$ twisted by $K$. This is exactly the positive test of
Way Around §4, and Proposition 1 gives it in trace form.

## 4. Searching for one specific root

For a specific $K$, a search over settings in a small field is excluded when
$K$ splits at 2 and $n>63$ (Paired Readouts §5; Paired Auxiliaries (A)–(C)).
For $K$ not split at 2 these bounds do not apply. Even then, rational
$(a,b)$ of bounded height give $O(H^2)$ fields, among very many fields of
comparable discriminant. So a blind search for a prescribed $K$ has negligible
expected yield, in line with [Count Before Searching](Wall-Count-Before-Searching.md).
A hit would be a rigorous construction, since Proposition 1 gives an exact test
for any proposed $x$. A miss is not evidence.

## 5. The degree-5 validation [proof-review]

This test was the "first concrete step" of Way Around §4 (commit 7685f05). The
sine thread then turned to low-genus rigidity (§5 there) and the Step 2 data, and
never returned to it. Here is the result.

**Result: the test passes, but for a trivial reason.** Fix rational $a$ with
$G_a=C_5+aC_4$ totally real on an interval $I$ of values $t$, and let $K$ be a
totally real $S_5$ quintic field. The fibre of $V_K$ over $a$ is the twist $Y_a^K$
of the Galois closure curve $Y_a$ of $G_a(X)=t$ (genus 49 when there are four
simple finite critical values, by Riemann–Hurwitz). Over $\mathbb Q(t)$ its
Galois closure has group $S_5\times S_5$ (geometric times constant), and
$Y_a^K$ is the fixed field of a twisted diagonal. After adjoining one root
$\alpha_1$ of the input, the chain
$$
S_5\times S_4\supset S_4\times S_4\supset S_4\times S_3\supset S_3\times S_3\supset\cdots\supset1
$$
has steps of index at most 5. Its top field is the full Galois closure, which
dominates $Y_a^K$. Each step
adjoins a root of $G_a-t$ or of $f$ over the previous field. For $t\in I$ all
these roots are real, so every step is a real root of degree at most 5 over a
field in $P$. Hence $Y_a^K$ has dense $P$-points, and non-isotrivial settings
curves reaching $K$ exist.

**Why this does not test the mechanism.** Every step above is a root of a
quintic, which is already in $P$. So at $n=5$ the test cannot separate engine
curves from any other curves: every twisted settings curve passes. The same
chain works for every $n\le10$ by the [Lean] decic theorem. The first
informative degree is $n=11$. There the chain needs steps of degree 11, and
finding an engine curve that supplies them is the open problem itself. So the
validation adds no evidence either way. It does confirm Proposition 2's
dichotomy in a case where the $A_n$-curves exist and have $P$-points.

## 6. Next step

*Superseded by §5 for $n=5$:*

The validation case of Way Around §4 at $n=5$ uses this slice: find an engine
curve $D$ over $\mathbb Q$ and a non-isotrivial $x\in K\otimes\mathbb Q(D)$
satisfying the three trace equations of Proposition 1, for one $S_5$ quintic.
At $n=5$, $V_K$ is a surface cut out by equations of degrees 2, 3 and 4 in five
unknowns. It resembles Bring–Jerrard, but with inhomogeneous right-hand sides.
First decide whether $V_K$ is rational or a conic bundle over $\mathbb Q$ for
$n=5$. A conic bundle would supply non-isotrivial rational curves directly and
test the chain. This is a validation (rule 2(b)), not progress on quintics,
which are already in $P$.

## 7. A checker for small settings [exact certificates]

[SEARCH_sine_slice_roots.gp](scripts/SEARCH_sine_slice_roots.gp) tries every
rational $a>0$ and $b$ of height at most a bound $h$, with $a$ and $b$ both
numerator/denominator at most $h$ (the sign $a<0$ is the same field by $x\mapsto-x$).
It keeps $H=C_n+aC_{n-1}+b$ when:

* $H$ is irreducible over $\mathbb Q$;
* its group contains $A_n$. The certificate is a prime $q$ where $H$ mod $q$ has a
  factor of prime degree $p$ with $n/2<p<n-2$ and no other factor degree divisible
  by $p$. By Dedekind this gives a $p$-cycle, which makes the group primitive. Then
  Jordan's theorem applies. $S_n$ versus $A_n$ is decided by the discriminant.
* some root lies in $(-2,2)$.

For each kept polynomial it records the roots in $(-2,2)$, $\theta=\arccos(x/2)$, and
the crossing $\cos n\theta+a\cos((n-1)\theta)+b/2=0$. Isolating the chosen root by
cropping $\theta$ reads it (Audit §5.4). With a target polynomial it tests field
isomorphism (`nfisisom`) against every kept polynomial.

**Run 2027-01-02** ($11\le n\le20$, $h=4$): 2,530 settings tried and 2,025
polynomials kept, all certified $S_n$ or $A_n$. Every crossing residual is
below $10^{-20}$. Target self-test: a shifted and reduced copy of one kept degree-11
field is found (hit at $a=1/2$, $b=0$). Every kept root is a real number of degree
$11$–$20$ with nonsolvable group, reached by one sine crossing. Different
settings can give the same field; no deduplication beyond $x\mapsto-x$.

**Scope.** This lists the roots that small settings reach. It does not reach a
field chosen in advance, except by luck, and a miss says nothing (§4).

## 8. Attacking the engine-curve case

This section is a written attempt, with its break point. Tags are per statement.

### 8.1. What an engine curve must do [proof-review]

Let $D$ be a curve over a field $B\subset P$ with dense $P$-points. An engine
curve is the typical example. A non-constant map $D\to V_K$ over $B$ is an
element $x\in K\otimes B(D)$ whose characteristic polynomial over $B(D)$ lies in
the slice. Equivalently, the crossing polynomial $H_{a,b}$, with $a,b\in B(D)$,
has over $B(D)$ an irreducible factor of the form
$$
N_{K(D)/B(D)}\bigl(y-g(\alpha)\bigr),\qquad g\in B(D)[\alpha],                          \tag{NF}
$$
a **norm-form factor from the constant field $K$**. Then specializing at any
$P$-point $d$ of $D$ gives settings in $P$ and $\alpha=R_d(x_d)$. This is just
the definition unwound, and it works the same for the full Engine S.

### 8.2. Depth one is excluded in large degree [proof-review, from Codex]

If $D$ has gonality $e$, [Sine twist gonality](ledger/CLAIMS/sine-twist-gonality.md)
gives either constant ratios or $p\le224672\,e$ for the final crossing. A
constant-ratio family is a single point of $V_K$ up to scaling, which puts us
back at the sporadic case. The crossing reaches degree $n\le2p$. So
over a rational base ($e=1$), or any base of bounded gonality, (NF) is impossible
once $n>449344$. A construction for all degrees therefore needs towers of
crossings whose gonality grows at least linearly in $n$. The first informative
case is two crossings.

### 8.3. The symmetry attempt and where it breaks

*Idea.* Proposition 2 says the curve must carry the target's full symmetry. So
build $D$ with that symmetry from the start. Let the first crossing be
$G(X)=t$ with $G=C_n+a_0C_{n-1}$ and $t$ moving in an interval where all $n$
roots are real. All $n$ roots are crossings of the **same** two sine graphs
(crop elsewhere), so the ordered tuple $(x_1,\dots,x_n)$ is constructible for
every constructible $t$. So the Galois closure curve $Y$ of $G(X)=t$ has dense
$P$-points [proof-review]. It has an $S_n$-action by relabeling. It is an engine
curve with exactly the symmetry Proposition 2 asks for.

*What is then needed.* The twist: a point of $Y^K$, not $Y$. Over $B(Y)$ the
element $\Theta=\sum_i x_i\alpha_i$ generates $N(Y)$, so it would give $\alpha$.
But $\Theta$ is a root of the twisted resolvent, of degree $n!$ with all
coefficients present. A final sine crossing has five terms. So the second step
must produce a five-term polynomial over $B(Y)$ with a norm-form factor (NF),
where $g$ may now involve the functions $x_i$.

**Break point (NF$_2$).** Is there a five-term polynomial over $B(Y)$, of any
frequencies, with a factor $N_{K(Y)/B(Y)}(y-g)$ for some non-constant
$g\in K(Y)$? An affirmative answer for one target at degree 11 would be the
first prescribed-field construction beyond the decic theorem. The depth-one
bound of §8.2 does not apply. $Y$ has gonality at least $1+\sqrt{1+n!/168}$ by
Theorem G, far above $n/449344$. Codex's coefficient-span bound (Paired
Auxiliaries (C)) does not apply either. Writing $g=\sum_k c_k\alpha^k$ with
$c_k\in B(Y)$ gives a span of dimension $D=n$, and then
$n\le96\,n\,2^{n-1}$ is vacuous. So neither obstruction reaches (NF$_2$).

### 8.4. Data: low-degree rational curves on the degree-5 slice surface [exact]

This tests the heuristic of Way Around §4 ("rational curves on the settings
variety are isotrivial or degenerate") in a case its proof (Theorem C, which
needs $p>28084$) does not cover. It uses the geometric surface
$Y_5=\{(x_1,\dots,x_5):\operatorname{Tr}C_k(x)=(\operatorname{Tr}x)^k,\ k=2,3,4\}$,
which contains every twist $V_K$ over $\overline{\mathbb Q}$.

* **Lines.** [CHECK_slice_lines_n5.sing](scripts/CHECK_slice_lines_n5.sing). After
  relabeling, rescaling and shifting the parameter, a line is
  $x_1=s$, $x_i=u_i+sv_i$. The Gröbner basis of the 12 coefficient equations is
  $\{1\}$. **$Y_5$ contains no lines**, so no $V_K$ does.
* **Polynomial conics.** [CHECK_slice_conics_n5.sing](scripts/CHECK_slice_conics_n5.sing):
  did not finish in about 20 minutes over $\mathbb Q$ or modulo 32003. Open.

An earlier run of the line test dropped the $k=4$ equations through a
loop-index bug and reported a one-dimensional family. Checking a numerical
solution exposed the bug. The corrected run above is the valid one.
