# Rational Kernels, continued: partner curves at a second slope

2027-01-01 UTC · Claude (Opus 5.5) · Front 4 · Full $P$ · development of
[Rational Kernels](Wall-Rational-Kernels.md) §3, following the
[review](Wall-Rational-Kernels-Review.md) (at the user's direction: build on it)

**Summary.** We turn the two-slope crossing into an explicit algebraic
problem and find where its difficulty sits.

1. **Partner Lemma** (§2) [proof-review]. Let a partner $W$ have settings in $P$
   and cross $Z$ at the target point. Then its slope $s_*$ and its radicals
   $\gamma_j=\sqrt{s_*^2+\beta_j}$ all lie in the crossing field
   $L_*=P(t_*,\rho_1,\dots,\rho_n)$. Conversely, such data make the
   crossing conditions **linear** in the partner's weights. Every sibling
   condition becomes a polynomial equation over $P$ in coordinates with
   respect to the input algebra $A=P[X]/F$. **No root enters.**
2. **Room for every $n$** (§3). Symmetric partners with $m$ terms leave
   $2m+n-n2^{n-1}$ free parameters. Adding one partner term adds one
   linear unknown. This is the "one fraction at a time" structure the
   note asked for, and it lives on the partner's side.
3. **Where the difficulty sits** (§4) [proof-review, uses Lean octics]. For a crossing
   that acquires a missing root, $s_*^2$ has at least nine conjugates over $P$.
   Each partner shift $\beta_j$ is then a $P$-point on one curve
   $C_{s_*}$ of genus at least 769, whose branch values are the
   conjugates of $-s_*^2$. [Reciprocal Sections Thm 3](Wall-Reciprocal-Sections.md)
   gives dense $P$-points only when the branch forms are individually
   defined over $P$. **The sharpest open step** is $P$-points on such
   conjugate-branched square curves, for one well-chosen element
   $s\in L_*$.

The mechanism stays alive, and the wall does not move.

## 0. Mechanism, test, scope

Mechanism: crossing $Z(t)=\sum_ih_iV_{b_i}(t)$ with
$W(s)=p+A\sum_jk_jV_{\beta_j}(s)$, settings in $P$, at the point
$p_*=Z(t_*)$, $t_*^2=X_*$ a root of $F$ (notation of the note and the
review). Uniform statement: *for every $F$ there are $s\in L_*$ and
$\ge m(n)$ shifts in $P$ with $s^2+\beta_j\in L_*^2$.* By §2 this gives
the root. Falsifiable tests used here. (i) Can the sibling conditions be
written without the root? Yes, §2. (ii) Does the partner's slope have to
be "hard"? Yes, §4, via the octic theorem. (iii) For $n=2$, can the
fibre of partner settings be recognised numerically? This test was
inconclusive, see §5.

## 1. Symmetric partners and the Klein reduction [proof-review]

Take $p=0$ and $A=\operatorname{diag}(a,e)$. Both $Z$ and $W$ are then
invariant as algebraic curves under $x\mapsto-x$ and $y\mapsto-y$. On the
parameter curves these reflections are $\tau:(t,\rho)\mapsto(-t,\rho)$
and $\sigma:\rho\mapsto-\rho$ (all $\rho_i$ at once), and likewise on $W$.
For a polynomial $G$ even in both variables,
$$
G(Z(t))=\sum_{S\subseteq[n],\ |S|\ \rm even}A_S(X)\,\rho_S,
\qquad X=t^2,\ \rho_S=\prod_{i\in S}\rho_i ,               \tag{1}
$$
because $x^{2a}y^{2b}=X^a(\cdot)^{2a}(\cdot)^{2b}$ and
$\rho_i^2=1/(X+b_i)$. Under the square-class independence (H) of the
review, $W$ passes through the orbit iff
$F\mid\operatorname{num}A_S$ for all $2^{n-1}$ even $S$. That is
$n2^{n-1}$ conditions, **all on remainders modulo $F$**, so they are
computable from the coefficients. For $n=2$ this is $F\mid A_\emptyset$
and $F\mid A_{12}$: four conditions, matching the rank-8 system of the
review, §3.2.

## 2. Partner Lemma [proof-review]

**Lemma 1.** Let $K\subseteq P$ contain all settings of $Z$ and $W$.
Suppose $p_*=Z(t_*)=W(s_*)$, where $p_*$ is a smooth point of both
plane curves at which their birational inverses are regular. (The
inverse recovers the slope and all radicals from the point,
[Double Offsets §1](Wall-Double-Offsets.md). This excludes finitely
many points.) Then
$$
K(p_*)=L_*:=K(t_*,\rho_1(t_*),\dots,\rho_n(t_*))\ni s_*,\ \gamma_j,
\qquad \gamma_j^2=s_*^2+\beta_j .                              \tag{2}
$$
Conversely, fix $s\in L_*$, $\beta_j\in K$ and $\gamma_j\in L_*$ with
(2) and the right real signs. Then $W(s)=p_*$ reads
$$
a\,s\sum_jk_j\gamma_j^{-1}=x_*,\qquad
-e\sum_jk_j\beta_j\gamma_j^{-1}=y_*,                           \tag{3}
$$
which is a **$K$-linear** system in $(ak_j)$ and $(ek_j)$ inside the
$K$-vector space $L_*$.

*Proof.* The slope of $W$ at a smooth point is a rational function of
the point over $K$ (implicit differentiation). It gives $s_*$. The
radicals are rational functions on $W$ by Double Offsets §1. The same
holds for $Z$, which gives the equality of fields. The converse is
substitution. $\square$

**Reduced coordinates.** Generically $\tau,\sigma\in\operatorname{Gal}(L_*/K)$.
They act on the crossing as the two reflections, so
$\tau s_*=-s_*$, $\sigma s_*=s_*$, $\tau\gamma_j=\gamma_j$ and
$\sigma\gamma_j=-\gamma_j$. For $n=2$, $\omega=\rho_1\rho_2$ and
$P_j,Q_j,A_j,B_j\in A=K[X]/F$, this means
$$
s=t(P+Q\omega),\qquad \gamma_j=A_j\rho_1+B_j\rho_2 ,
$$
and (2) becomes the pair of identities in $A$
$$
A_jB_j=XPQ,\qquad
\frac{A_j^2}{X+b_1}+\frac{B_j^2}{X+b_2}
 =XP^2+\frac{XQ^2}{(X+b_1)(X+b_2)}+\beta_j .                  \tag{4}
$$
Counting over $K$: 18 unknowns ($P,Q,A_j,B_j$ in $A$, plus
$a,e,k,h_2,\beta_1,\beta_2$) and 16 equations. This gives a surface,
as found numerically in the review. **Nothing in (4) uses the root.** A
$K$-point of (4) is a partner over $K$.

*Only trivial solutions with $Q=0$* [proof-review]. If $Q=0$, then $AB=0$ forces each $\gamma_j$
into a single class $\rho_i$. Matching components in (3) forces $P$
constant, $a^2=1$ and $\beta_j=P^2b_i$, so $W$ is $Z$ reparametrised by
$s=Pt$. The crossing is then not isolated. A useful partner therefore
needs $Q\ne0$, so that its slope involves $t\rho_1\rho_2$.

## 3. Counting and the incremental structure

With $k_1=h_1=1$ and the common homothety removed, a symmetric partner
with $m$ terms has $2m+n$ parameters against $n2^{n-1}$ conditions
from (1). The expected dimension of the partner variety $\mathcal V_f$ is
$$
\dim\mathcal V_f=2m+n-n2^{n-1},                                \tag{5}
$$
so there is **room for every $n$** once $m\ge n2^{n-2}$. The conics
($m=1$, $n=2$) show that the count is not sufficient by itself. There
(5) predicts dimension 0, but the review's Consequence 2 excludes them,
because $A_{12}$ has degree 2 in $t$. For $m=2$, $n=2$, (5) predicts 2,
and the review's Jacobian found 2.

In the field form, fix $s$ and its square identities. Then (3) is
linear, and **each additional partner term is one additional
identity $s^2+\beta\in L_*^2$ and one additional column.** This is the
incremental structure the note sought in §3. The additivity is
carried by the partner's shifts, not by the fractions of $T$ (whose
zero set is not additive, review §3.1).

## 4. How hard the partner slope must be [proof-review]

**Proposition 2.** In Lemma 1 take $K=P$ with $\beta_j>0$. If $s_*^2$
has degree at most $8$ over $P$, then $p_*\in P^2$, and the crossing
acquires nothing new.

*Proof.* $s_*^2$ is a real root of a polynomial of degree $\le8$ over
$P$, so $s_*^2\in P$ by `root_Pconstructible_deg8_coeffs` [Lean],
[Pptc/Algebraic/AllOctics.lean](../../Pptc/Algebraic/AllOctics.lean).
Then $s_*$ and $\gamma_j=\sqrt{s_*^2+\beta_j}$ are in $P$, and so is
$p_*=W(s_*)$. $\square$

So a crossing that gives a missing root needs $d:=\deg_P s_*^2\ge9$.
For fixed $s\in L_*$, the admissible shifts are
$$
\beta\in P\ \text{ with }\ s^2+\beta\in L_*^2
\iff \beta\ \text{is a $P$-point of}\ 
C_s=\operatorname{R}_{L_*/P}\{u^2=s^2+\beta\}.
$$
Over $\overline P$ each component of $C_s$ is the rank-$d$
multiquadratic cover $u_i^2=c_i+\beta$ of the $\beta$-line, where $c_i$
runs over the distinct conjugates of $s^2$. It is branched at the
$d$ points $-c_i$ and at $\infty$, all with index 2. Riemann–Hurwitz
gives
$$
g(C_s)=1+(d-3)2^{d-2}\ \ge\ 769\qquad(d\ge9).                  \tag{6}
$$
(For $d=3$ this is an elliptic curve, for $d\le2$ a rational curve.
Those cases are excluded by Proposition 2.) For $s=t_*$ the curve
$C_{t_*}$ has the known points $\beta\in\{0,b_1,\dots,b_n\}$, which are
$Z$'s own shifts. With only these, (3) forces $W=Z$, as in §2.

**The break point, precisely.** One needs a single $s\in L_*$,
$s\ne\pm t_*$, with at least about $n2^{n-2}$ points of $C_s(P)$. The
$K$-linear solution of (3) then gives the weights and the crossing
gives $t_*$. Compare the known density theorem
([Reciprocal Sections Thm 3](Wall-Reciprocal-Sections.md)).
There the square curves $w_i^2=L_i$ have $P$-points densely *when each
$L_i$ is defined over $P$*. In $C_s$ the forms $c_i+\beta$ are
conjugate over $P$ and not individually defined over $P$. This is the
same boundary as "individually defined over $K_0$" in
[Double Offsets Thm 7](Wall-Double-Offsets.md). Here it is reached
for a curve rather than for a whole function field. The step is not
an equivalent restatement of the wall. It asks for points on one
explicit curve per input, and the field $L_*$ already contains the
$n+1$ free identities of $t_*$. It is also not known to be easier.

**Directions to push (not yet tried).**
* *Choose $s$ with few conjugates of $s^2$ but still $\ge9$.* This
  minimises the genus (6). The smallest possible value is $\deg_PX_*$ itself,
  for instance $s=t_*\cdot u(X_*)$ with $u\in A$. Then $C_s$ is a twist of
  $C_{t_*}$, and it has points iff $X_*u^2+\beta\in L_*^2$. These are square
  identities in the input algebra with the $2^{n+1}$ free classes
  $\langle X,X+b_i\rangle$. The shifts $b_i$ can be chosen after
  $F$. This lands on the square-identity problem of the
  [current assignment](ledger/INDEX/10-assignment.md)
  ([Local Sections §10](Wall-Local-Sections.md)), with more classes allowed.
* *Use several partners in sequence.* Crossing $W_1$ with $W_2$ at a third
  slope replaces $L_*$ by the field of the first partner. This is
  triangular and gives new numbers, but by Lemma 1 the fields only grow.
* *Arc length.* On a diagonal partner ($a=e$) arc length is additive,
  $\ell_W=\sum_jk_j\ell_{\beta_j}(s)$ (review, Part A), but the
  values $\ell_{\beta}$ are elliptic integrals. An arc-of-length
  endpoint gives a new *transcendental* constraint and no new
  algebraic shift. I see no algebraic use for it.

## 5. The $n=2$ fibre [numerical, inconclusive]

[WALL_rational_kernels_partners.py](scripts/WALL_rational_kernels_partners.py)
freezes $\beta=(5,7)$ and solves the 16×16 polynomial form of the
sibling system with complex Newton from 6000 starts
([output](scripts/WALL_rational_kernels_partners.out)). It finds 21
nondegenerate solutions, one of them real. The product
$\prod(x-h_2)$ has imaginary parts up to 22. The set of solutions found is
therefore **not closed under conjugation**, so the enumeration is
incomplete, and the recognition step (rational or $\mathbb Q(\sqrt2)$
coefficients) could not be carried out. The fibre degree and its field are still open.
The exact route is Gröbner elimination of (4) over $\mathbb Q(\sqrt2)$
(Singular/msolve, [PLAYBOOK](ledger/PLAYBOOK.md)). These tools were not
available in this container.

## 6. Exact computations for $n=2$ (Singular/msolve)

Setting: $F=X^2-6X+7$, $b=(2,3)$, $h_1=k_1=1$, and the symmetric
two-term partner with the ansatz (4). The system has 16 coefficient
equations in 18 unknowns
([generator](scripts/WALL_rk_partner_system.py), output
[WALL_rk_partner_system.sing](scripts/WALL_rk_partner_system.sing)).
All sign and $\gamma_j\ne0$ conditions below are imposed through
norms from $A=\mathbb Q(\sqrt2)$. That is valid for $K$-points, where $A$
is a field.

**6.1 The stratum $Q=0$ is exactly the trivial component** [exact].
[WALL_rk_partner_Q0.sing](scripts/WALL_rk_partner_Q0.sing)
([output](scripts/WALL_rk_partner_Q0.out)) splits into the four cases
$A_j=0$ or $B_j=0$. Two cases give the unit ideal. The other two force
$P_1=0$ (so $P\in\mathbb Q$), $\{\beta_1,\beta_2\}\propto\{3,2\}$ or
$\{2,3\}$, and $a^2=h^2$, $e P_0=a$. This is the curve of
reparametrisations $W(s)=Z(s/P_0)$ up to scaling, and there the crossing is
not isolated. This confirms §2 exactly.

**6.2 The stratum $P=0$ has no $K$-points** [exact].
[WALL_rk_partner_P0.sing](scripts/WALL_rk_partner_P0.sing)
([output](scripts/WALL_rk_partner_P0.out)): with $a e k h\ne0$,
$N(Q)\ne0$ and $\gamma_j\ne0$, all four cases give the unit ideal over
$\mathbb Q$. Without the norm condition on $\gamma_j$, spurious
geometric solutions with $\gamma_j=0$ and $\beta_1=\beta_2$ appear. They
are not partners.

**6.3 The genus of every nontrivial partner's shift curve** [proof-review], [exact] arithmetic.
We have $s^2=X(P+Q\omega)^2$, which lies in the quartic field
$\mathbb Q(X_*,\omega)$, $\omega^2=1/((X_*+2)(X_*+3))$. The norm of
$(X+2)(X+3)$ from $A$ is $F(-2)F(-3)=782=2\cdot17\cdot23$. This is neither
a square nor twice a square, so the quartic field has Galois closure
$D_4$ and the single quadratic subfield $A$. Hence $s^2$ has $d=4$
conjugates unless $s^2\in A$, that is unless $PQ=0$. Those are the two
strata above. So **every nontrivial $K$-partner has $d=4$**. The relevant twist
$C_s^{(X+2)}=\{\beta:(X+2)(s^2+\beta)\in\mathbb Q(X,\omega)^2\}$
(the ansatz puts $\gamma_j$ in the class of $\rho_1$) has components of
genus $1+(4-3)2^{2}=5$ by (6).

**Consequence (the hoped-for degeneration is impossible for $n=2$).**
The genus (6) depends only on $d$, and the branch values are the $d$
distinct conjugates of $-s^2$. Using the two spare parameters cannot
make $C_s$ reducible or of lower genus. The only lower-$d$ loci are
$P=0$ (no $K$-points) and $Q=0$ (trivial). Each partner term of a
nontrivial $n=2$ partner over $K$ is therefore a $K$-point of a genus-5 curve.
For fixed $s$ there are finitely many over a number field (Faltings). A
$K$-partner needs an $s$ whose genus-5 curve has two such points *and*
satisfies the four linear-compatibility conditions of §2. Whether
$\mathcal V_f(\mathbb Q)\ne\emptyset$ is open.

**6.4 Dimension and degree of the main component: not finished.** The
dimension 2 rests on the rank-8 Jacobian of the review [numerical]. An exact
0-dimensional slice ($P_0,P_1$ fixed mod $65521$ or $32003$,
Rabinowitsch variable for $aekhQ_0\ne0$) did not finish:
msolve ([export](scripts/WALL_rk_partner_tomsolve.sing)) ran out of
memory at Gröbner degree 9, and Singular `std`
([script](scripts/WALL_rk_partner_slicestd.sing)) was still running after
about 20 minutes with more than 31,000 pairs. Both were stopped inside the time box.
Eliminating the weights by hand
([WALL_rk_partner_reduced.sing](scripts/WALL_rk_partner_reduced.sing),
a Singular library that the caller loads into its own ring) gives one equation
of degree 19 with about $4\cdot10^5$ terms, which is worse. The
degree of $\mathcal V_f$, its components beyond the two strata, and
its field of definition are open. The next attempt should parametrise
the genus-5 curve $C_s$ for fixed $s$ and eliminate over it, rather than solve
in all 18 coordinates.

**6.5 What this means for general $n$.** The same mechanism sets
$d\ge\deg_P X_*$ for any nontrivial partner crossing that acquires a
root (Proposition 2 and the $S_n$-part of $\operatorname{Gal}(L_*/P)$).
So the genus of $C_s$ is at least $1+(n-3)2^{n-2}$ and cannot be lowered
by choice of settings. The constructive step left is therefore
arithmetic, not geometric. One needs points on these fixed-genus square curves.
Under Proposition 2 and the $S_n$ structure, the minimal-$d$ choice
$s^2\in A$ is the analogue of the two strata. For $n=2$ it is empty or
trivial. Whether it is empty for larger $n$ is the cheapest next test.
It is the "square identities in the input algebra" form of §4.
