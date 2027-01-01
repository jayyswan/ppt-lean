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

## 7. The cheapest partner family, for every $n$

**7.1 Which family is cheapest** [proof-review]. By (6) the genus of the
shift curve depends only on $d=\deg s_*^2$. The smallest value allowed for a
crossing that carries the root is $d=n$, reached when $s^2\in A$. For a
Klein-symmetric partner, $s\in t\cdot A\langle\rho_S:|S|\text{ even}\rangle$.
The condition $s^2\in A$ makes every mixed class of $s^2$ vanish. For
independent square classes this forces a single monomial
$s=t\,c\,\rho_S$ (for $n=3$: two monomials would need $r_2r_3\in A^2$).
The monomial $S=\emptyset$, $s=ct$, is the analogue of the stratum
$Q=0$. The terms of $W$ then lie in single classes,
$\gamma_j=g_j\rho_i$, and
$$
g_j^2=(X+b_i)(c^2X+\beta_j)\ \text{ in }A,\qquad
\sum_{j\in J_i}K_j\frac{c(X+b_i)}{g_j}=h_i,\qquad
\lambda\sum_{j\in J_i}K_j\frac{\beta_j(X+b_i)}{g_j}=h_ib_i ,       \tag{7}
$$
with $W=\operatorname{diag}(1,\lambda)\sum_jK_jV_{\beta_j}(s)$. Every shift
is a point of
$$
C_i=\{\beta\in K:(X+b_i)(X+\beta/c^2)\in A^2\},\qquad
g(C_i)=1+(n-3)2^{n-2}:\ \ 0,\ 1,\ 5,\ 17,\ 49,\dots\ (n=2,3,4,5,6),
$$
which always has the point $\beta=c^2b_i$. A point $\beta$ gives a
point $(\beta,y)$ on the hyperelliptic curve
$-F(-b_i)\,y^2=-F(-x)$ of genus $\lfloor(n-1)/2\rfloor$. For $n=3$, $C_i$ is a 2-covering of this quadratic twist of $y^2=-F(-x)$
that contains $(b_i,1)$. Its shifts are the $x$-coordinates of the coset $(b_i,1)+2E(K)$.

**7.2 Why $n=2$ looked empty, and the fix** [exact + numerical check].
The emptiness in §6 came from the **number of terms** ($m=2$), not
from the rational field. With $m$ free, (7) is linear. For
$F=X^2-6X+7$, $c=1$ and $\lambda=2$, the conics $C_1,C_2$ are
parametrised through $\beta=b_i$. Five shifts per class
($2,\ 466/49,\ 2410/1849,\ 232,\ 1024/121$ and
$3,\ 923/81,\ 139/1089,\ 6627/3025,\ 411$) and the rational solution of
(7) give a **10-term partner with rational settings**. It meets $Z$ at the
root's point: $|W(s_*)-Z(t_*)|<10^{-39}$ at $X_*=3+\sqrt2$. The
slopes there are $2.10$ and $4.20$, and the crossing Jacobian is $-1.08$, so the crossing is
transversal and isolated
([script](scripts/WALL_rk_cheapest_family.py),
[output](scripts/WALL_rk_cheapest_family.out)). On the other fields: the
emptiness of the $P=0$ stratum in §6.2 holds over **every** field $K'$
with $\sqrt2\notin K'$. There $A\otimes K'$ is a field, the case split is
valid, and the ideal is the unit ideal over $\mathbb Q$. A field that
contains $\sqrt2$ already contains the root, so it is not a test. This
covers all quadratic fields $\mathbb Q(\sqrt c)$ with $c\notin2\mathbb Q^{\times2}$,
and all real radical fields without $\sqrt2$.

**7.3 $n=3$: positive-rank elliptic curves give infinitely many shifts** [exact, PARI].
Take $F=X^3-6X^2+9X-1$ (three positive roots) and $b=2,3,5$. The curves
$C_i$ are the twists $m_iy^2=x^3+6x^2+9x+1$ with $m_i=51,109,321$. PARI
`ellrank` gives ranks $2,2,1$, and $(b_i,1)$ has infinite order in each.
The odd multiples give new shifts, for instance $\beta=40046/6627$
and $4195283200010/7596985725169$ for $b=2$. Each is checked exactly:
$(X+b)(X+\beta)\in A^2$
([script](scripts/WALL_rk_n3_elliptic.py),
[output](scripts/WALL_rk_n3_elliptic.out)).

**7.4 The cheapest family is the Reciprocal Sections route** [proof-review].
Take $c=1$ and write $\sqrt{X+\beta_j}=u_j\sqrt{X+b}$ with $u_j\in A$. The first
equation of (7) is the statement that the signed reciprocal sum
$\sum_jK_j/\sqrt{X+\beta_j}-1/\sqrt{X+b}$ vanishes at $X_*$. That is a
[Reciprocal Sections Thm 1](Wall-Reciprocal-Sections.md) readout on
its own, a single curve crossed with a line. It needs only $n+1$
shifts with $\sum_jw_ju_j^{-1}=0$ in $A$. End-to-end check for $n=3$
with the shifts $2,x(3P),x(5P),x(7P)$: the signed sum vanishes to
$10^{-61}$ at **all three** real roots, with the same rational weights and signs
decided at each root (same script) [exact weights, numerical check].
So the two-slope mechanism's **cheapest family** (not the mechanism as a
whole, see §8) coincides with the known "simultaneous squares" route (Reciprocal Sections §2, Double
Offsets §5, and the square identities of the
[current assignment](ledger/INDEX/10-assignment.md)). For non-constant
$c\in A$ the same holds with the generator $\theta=Xc^2$ in place of
$X$. That freedom is the "move the generator" freedom of Local Sections §9.
*Novelty is limited* (added after the user's review). Varying the generator
is studied in [Elliptic Shifts](Wall-Elliptic-Shifts.md) and
[Elliptic Multiples](Wall-Elliptic-Multiples.md). Shifts chosen after the
field are studied in [Helper After Field](Wall-Helper-After-Field.md).
Both freedoms enter the heuristic of
[Count Before Searching](Wall-Count-Before-Searching.md).

**7.5 What this gives, and where it stops.**
* For $n\le3$ the mechanism works with rational settings. For $n=2$ the
  shift curves have genus 0. For $n=3$ they are elliptic curves, and
  positive rank gives infinitely many shifts. The roots are solvable, so this
  validates the mechanism and adds no new numbers.
* For $n\ge4$ the shift curves have genus $\ge5$. Over a number field $K$
  they have finitely many points (Faltings), and $n+1$ shifts on one curve
  are not expected. For the wall ($n\ge9$, $d\ge9$) the genus is at least
  769, and the needed points are $P$-points. This is the same open step as
  before, now identified with the known simultaneous-squares problem. The
  choice of generator $\theta=Xc^2$, $c\in A$, and the twists $X+b_i$ with
  $b_i$ chosen after $F$ are freedoms that earlier notes already studied (see above).
  A failed search or a negative expected count for them would deprioritise
  this family. It would not show that the freedoms can never help.
* **The wall does not move.** The sharpest open step is $n+1$ $P$-points on
  $\{\beta:(\theta+b)(\theta+\beta)\in A^2\}$ for *some* generator
  $\theta$ of the form $Xc^2$ and some shift $b$. Equivalently: a
  generator of the input algebra with $n+1$ simultaneous square
  identities at shifts in $P$.
* Not done: the Jacobian splitting of the $n=2$, $m=2$ genus-5 curve
  (its rank-4 multiquadratic structure predicts hyperelliptic
  quotients $y^2=\prod_{i\in S}(x+c_i)$). It no longer matters for $n=2$,
  since §7.2 avoids it.

## 8. Where the individual square witnesses come from (after the user's review)

The user raised three points: degree 4 is too easy once a scalar multiplier is
allowed; the generator and shift freedoms were studied before; and the real
question for this front is whether two independently parametrised
offset curves can accumulate a contribution **without** individual
square witnesses. This section answers each in turn. Rational Kernels stays a
separate direction.

### 8.1 Arya's degree-4 construction — checked [exact]

*Construction (due to Arya, 2027-01-01).* For a primitive element $a$ of a quartic
algebra $A=\mathbb Q[a]/f$, seek $v^2=\lambda(1+ua)$ with
$v=A+Ba+a^2+ra^3$.

*Check* ([script](scripts/WALL_rk_arya_quartic.py),
[output](scripts/WALL_rk_arya_quartic.out)), for a general monic quartic
$f=a^4+p_3a^3+p_2a^2+p_1a+p_0$:
* The coefficients of $a^2$ and $a^3$ in $v^2$ are linear in $A$. Only the
  $a^2$-coefficient is quadratic in $B$. The $a^3$-coefficient has $A$-coefficient
  $2r$, so $A$ is eliminated for $r\ne0$, and a quadratic in $B$ remains. All as
  Arya stated.
* **Refinement:** the discriminant of that quadratic is
  $4r^4f(1/r-p_3)$. So $B,A,\lambda,u$ lie in
  $\mathbb Q\bigl(\sqrt{f(q)}\bigr)$ with $q=1/r-p_3\in\mathbb Q$. This is a
  real quadratic field whenever $f(q)>0$. It lies in $P$ and is computed from the
  coefficients alone, without the root.
* Instance $f=a^4-4a^2+a+1$ (irreducible, four real roots). At
  $r=-1/10,-1/50,-1/200$ one branch has $u=0.1958,\ 0.03997,\ 0.0099995$,
  which is close to $-2r$ as Arya's expansion predicts, with $\lambda>0$. The identity
  $v^2=\lambda(1+ua)$ is verified exactly. At $r=1/10$ both branches have $u<0$.

*Meaning.* At $n=4$ projective witnesses are cheap: arbitrarily many
positive settings $u$, each in its own real quadratic field
$\mathbb Q(\sqrt{f(q)})$. With $X+\beta\propto1+uX$ ($u=1/\beta$) this
feeds the Reciprocal Sections readout with weights in those fields. **A
degree-4 test of the generator freedom is therefore uninformative**, as Arya said.

### 8.2 The forcing statement [proof-review]

**Proposition 3 (witnesses are forced by the offset class).** Let $Z$ and $W$ be
drawn over $K\subseteq P$ by chains of the class of
[Double Offsets Thms 5 and 7](Wall-Double-Offsets.md). That class covers
rationally parametrised bases, invertible affine maps, whole-arc offsets,
**offsets of offsets**, any number of terms and any placement. Let $p_*\in Z\cap W$,
and let $\tilde p_Z,\tilde p_W$ be the branch points on the normalisations
through which the crossing is taken. Then:
1. Every radical $\sqrt{q_j}$ that survives in the chain of $W$ takes at
   $\tilde p_W$ a value in $K(\tilde p_W)$, and likewise for $Z$. Hence
   $$K(\tilde p_W)=K(s_*)\bigl(\sqrt{q_j(s_*)}:j\bigr),\qquad
   K(\tilde p_Z)=K(t_*)\bigl(\sqrt{q_i^Z(t_*)}:i\bigr).$$
2. $K(p_*)\subseteq K(\tilde p_Z)\cap K(\tilde p_W)$, with equality at
   points that are smooth on both curves.

*Proof.* The proof of Theorem 7 shows that **each** surviving radical lies in
the image field $K(W)$ (averaging over the subgroup fixing the
multiquadratic field isolates each singleton). A rational function on
the curve that is regular at a branch point takes a value in that point's
residue field. The radicals are integral over $K(s)$, so they are regular
wherever $s$ is finite. $\square$

**What is forced and what is not.** If the crossing is to carry the root,
then $K(\tilde p_W)\supseteq K(X_*)$, and each partner radicand
$q_j(s_*)$ must be a square in the crossing field. This is forced
**term by term by the geometry of the offset class**. It is not an artefact of
asking the identity to hold on the whole Galois orbit, or as functions. Those
demands only make the settings $K$-rational. There is no "only the sum lies
in the field" partner inside this class, because Theorem 7 puts every
summand's radical into the function field separately. What the crossing does
buy is that the witnesses are needed in the **crossing field**
$K(\tilde p_Z)$, not in $A$. $Z$'s own radicals enter that field for free,
so a partner radicand only has to lie in the square classes that $Z$
generates (§7: twists by $\prod_{i\in S}(X+b_i)$ for any subset $S$).

**Scope, and what is not covered.**
* *Scalar multipliers transfer.* If the terms of $W$ may have settings in
  $K(\sqrt{\lambda_j})$ with $\lambda_j\in K_{>0}$, which is legitimate in $P$, the
  witness condition becomes $q_j(s_*)\in\lambda\,L_*^2$. The genus drops to
  the projective value $1+(n-4)2^{n-3}$ of
  [Local Sections §10](Wall-Local-Sections.md#L809).
* *Singular crossings* (nodes, cusps) only replace $K(p_*)$ by the branch
  field, which is at most a small extension. Cusp readouts such as
  $\sum_jK_j\beta_j\gamma_j^{-3}=0$ still have individual radicals.
* *Towers.* Settings taken from earlier crossings enlarge $K$, and the statement
  applies with the enlarged $K$. This is the only way the class changes its
  witness field.
* *Outside the class:* arc-length primitives and transcendental bases. Arc
  length of a guarded chain is additive, $\sum_jk_j\ell_{\beta_j}(s)$, so only the
  sum enters an `arc_of_length` endpoint, which is exactly the
  accumulation the user asked about. But the summands are elliptic integrals
  of the second kind on different curves, and
  [Toolkit Escape Thm A](Wall-Toolkit-Escape.md) `[conditional: Huber–Wüstholz]`
  says one arc-length step transfers torsion and does not create it
  (algebraic endpoints lie on level sets of exact arc-length functions or in
  fibres over generalised Jacobians). So this route is governed by an existing
  conditional no-go. Its break point, drawable curves with
  $\ell$-descent arc-length differentials, is open there.

**Answer to the user's question.** Within every algebraic drawing class known
here, two independently parametrised offset curves **do not** escape
individual square witnesses. They move them from the input field to the
crossing field, where $Z$ supplies free classes. An escape would need a
primitive outside the Theorem 7 class, and arc length is the only candidate;
it is covered conditionally by Toolkit Escape. This is a scoped obstruction.
It does not show that the freedoms can never help.

### 8.3 The degree-5 analogue of §8.1 [exact]

Permitted auxiliary fields: $\mathbb Q$, and real fields of the form
$\mathbb Q(\sqrt{f(q)})$ or real radical fields not containing a root of $f$.
For $f=a^5-a-1$ ($S_5$) and $v=A+Ba+Ca^2+a^3+ra^4$, the three conditions
on the $a^2,a^3,a^4$ coefficients have, at $r=-1/10$ and $r=-1/7$, a
0-dimensional fibre. Its eliminant in $B$ is an **irreducible quintic with group
$S_5$** and one real root, and PARI `nfisisom` says it is not isomorphic to
$\mathbb Q[a]/f$ ([Singular](scripts/WALL_rk_quintic_fibre.sing), PARI check in the
LOG entry). So the coordinate slice that gives quadratic settings at $n=4$
gives, at $n=5$, settings in a *new* $S_5$ quintic field, which is as hard as the input
degree. That number is in $P$ anyway by the octic theorem, so this is evidence about
the slice, not a no-go. The projective witness curve at $n=5$ has genus 5. Other
slices and other auxiliary fields were not searched.

### 8.4 Status

Rational Kernels stays **separate and active**. What this section established:
(i) Arya's $n=4$ construction is correct, with settings in
$\mathbb Q(\sqrt{f(q)})$; (ii) within the offset class, witnesses are forced
term by term, but in the crossing field; (iii) the remaining geometric escape
is arc length, which is governed by Toolkit Escape. Sharpest open step for this
front: a partner whose contribution enters through a primitive outside the
Theorem 7 class (an arc-length differential of $\ell$-descent type on a
drawable curve), or a way to use the free $Z$-classes in the crossing field
that the input-field formulation cannot see.
