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
$c\in A$ the generator becomes $\theta=Xc^2$, but the twist stays $X+b$, so this is
*not* a Reciprocal Sections readout with weights in $K$ (corrected in §9.4: it is an
ellipse crossing of Square Sections §2 type). That freedom is the "move the generator" freedom of Local Sections §9.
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

### 8.2 The forcing statement [proof-review, narrowed 2027-01-01]

*Correction (after Arya's review of this section).* The first version of this
subsection stated Proposition 3 for the whole class of
[Double Offsets Thms 5 and 7](Wall-Double-Offsets.md) (any rational base, affine
maps, offsets of offsets, any crossing). It claimed
$K(\tilde p_W)=K(s_*)\bigl(\sqrt{q_j(s_*)}\bigr)$ with $s$ the tangent slope. That
equality is **withdrawn in that generality**
([retraction](ledger/CLAIMS/retractions/2027-01-01-rational-kernels-witness-forcing-scope.md)).
Theorem 7 is a statement about function fields. Its proof keeps a rational base
field, and that field need not be the field generated by the tangent slope.

*Counterexample (due to Arya, 2027-01-01)* [exact, [script](scripts/WALL_rk_decomposition.py)].
Offset the graph $y=x^4$ by distance 1 and take $x=\sqrt[3]2$. The tangent slope is
$4x^3=8$, the normalising radical is $\sqrt{65}$, and the offset point is
$$
\Bigl(\sqrt[3]2-\tfrac{8}{\sqrt{65}},\ 2\sqrt[3]2+\tfrac1{\sqrt{65}}\Bigr).
$$
Its abscissa has degree 6 over $\mathbb Q$. So over the ruler-and-compass field the
slope and the radical are available and the point is not. The point lies on the
available line $y-2x=17/\sqrt{65}$. The field of the point is generated by the base
parameter $x_*$ and the radical, not by the slope and the radical.

**Proposition 3′ (what survives).** Let
$Z(t)=\sum_ih_iV_{b_i}(t)$ and $W(s)=\operatorname{diag}(a,e)\sum_jk_jV_{\beta_j}(s)$,
with settings $a,e,h_i,k_j,b_i,\beta_j\in K\subseteq P$, $ae\ne0$, the $b_i$
distinct and the $\beta_j$ distinct and positive. These are the symmetric
offset sums of this note. Each is drawn from a circle (or ellipse) whose rational
parameter **is** the slope parameter ($s$, resp. $t$). So the base field of
Theorem 7 is $K(s)$, resp. $K(t)$. Let $p_*=W(s_*)$ with $s_*$ finite be a
**smooth point** of the image curve of $W$. Then
$$
K(p_*)=K\bigl(s_*,\ \gamma_1(s_*),\dots,\gamma_m(s_*)\bigr),\qquad \gamma_j=\sqrt{s^2+\beta_j},
$$
and likewise for $Z$. At a crossing that is smooth on both curves, both descriptions hold for the same field $K(p_*)$.

*Proof.* The function field of the curve is $K(s,\gamma_1,\dots,\gamma_m)$. The proof
of Theorem 7 puts each $\gamma_j$ in the image field $K(W)$ (averaging over the
subgroup that fixes the multiquadratic field isolates each singleton). Also $s\in K(W)$:
$s=-(e/a)(x/y)\bigl(\sum_jk_j\beta_j/\gamma_j\bigr)/\bigl(\sum_jk_j/\gamma_j\bigr)$.
So the normalisation maps birationally onto the image curve. At a smooth point the local
ring of the image curve is the valuation ring of the unique branch $\tilde p_*$, so
$K(\tilde p_*)=K(p_*)$. Finally $s$ and the $\gamma_j$ are integral over $K[s]$, so they are regular at
$\tilde p_*$, and their values generate $K(\tilde p_*)$, which is $K(p_*)$. $\square$

**Not covered.**
* *Other bases.* For a general rational base the statement holds with the base
  parameter in place of the slope (the same proof), provided the image map is birational. Arya's example shows that
  the slope alone does not suffice. No claim is made here for offsets of offsets.
* *Singular crossings* (nodes, cusps, tacnodes of either curve). At a node the two
  normalisation branches need not have the same residue field, and $K(p_*)$ can be
  strictly smaller than either branch field. The earlier sentence "singular crossings only replace
  $K(p_*)$ by the branch field, which is at most a small extension" is withdrawn.

**What is forced, in this scope.** If a smooth crossing of two symmetric
offset sums carries the root, then each partner radical $\gamma_j(s_*)$ lies in
$K(p_*)=K(t_*)(\rho_i(t_*))$. So each partner radicand must be a square in the crossing field,
**term by term**. It is not enough for the sum alone to lie in the field. The witnesses are needed in the crossing field
$K(p_*)$, not in $A$. $Z$'s own radicals enter that field for free,
so a partner radicand only has to lie in the square classes that $Z$
generates (§7: twists by $\prod_{i\in S}(X+b_i)$ for any subset $S$).
§9 shows that for $s_*^2\in K(X_*)$ even this freedom collapses to one class at a time.

**Scope notes.**
* *Scalar multipliers transfer.* If the terms of $W$ may have settings in
  $K(\sqrt{\lambda_j})$ with $\lambda_j\in K_{>0}$, which is legitimate in $P$, the
  witness condition becomes $q_j(s_*)\in\lambda\,L_*^2$. The genus drops to
  the projective value $1+(n-4)2^{n-3}$ of
  [Local Sections §10](Wall-Local-Sections.md#L809).
* *Towers.* Settings taken from earlier crossings enlarge $K$, and the statement
  applies with the enlarged $K$.
* *Arc length* (corrected 2027-01-01). Arc length of a guarded chain is additive, $\sum_jk_j\ell_{\beta_j}(s)$, so only the
  sum enters an `arc_of_length` endpoint. That is exactly the
  accumulation the user asked about. The summands are elliptic integrals
  of the second kind on different curves. [Toolkit Escape](Wall-Toolkit-Escape.md)
  Thm A, for **one** arc-length step on a drawable algebraic curve with algebraic data and algebraic output, rests on
  published theorems: Huber–Wüstholz, *Transcendence and Linear Relations of 1-Periods*
  (Cambridge, 2022), Thms 1.1 and 1.6. The registry tags it [proof-review] modulo that citation
  ([claim](ledger/CLAIMS/wall-toolkit-escape.md)). The obstruction for **chains**,
  Toolkit Escape (C), is `[conditional: André's generalised period conjecture for 1-motives; Schanuel]`.
  So arc-length accumulation over a chain is **open** beyond the established one-step scope.
  It is not governed by a no-go.

**Answer to the user's question, in this scope.** Two smooth-crossing symmetric
offset sums do not escape individual square witnesses. They move them from the input field to the
crossing field, where $Z$ supplies free classes. Nothing is claimed for other bases, singular crossings or
arc length. The last is the one geometric escape that is open, not excluded.

### 8.3 The degree-5 analogue of §8.1 [exact]

Permitted auxiliary fields: $\mathbb Q$, and real fields of the form
$\mathbb Q(\sqrt{f(q)})$ or real radical fields not containing a root of $f$.
For $f=a^5-a-1$ ($S_5$) and $v=A+Ba+Ca^2+a^3+ra^4$, the three conditions
on the $a^2,a^3,a^4$ coefficients have, at $r=-1/10$ and $r=-1/7$, a
0-dimensional fibre. Its eliminant in $B$ is an **irreducible quintic with group
$S_5$** and one real root, and PARI `nfisisom` says it is not isomorphic to
$\mathbb Q[a]/f$ ([Singular](scripts/WALL_rk_quintic_fibre.sing), PARI check in the
LOG entry). So the coordinate slice that gives quadratic settings at $n=4$
gives, at $n=5$, settings in a *new* $S_5$ quintic field in these two instances.
*Why a quintic (after Arya's point 4).* The projective witness curve at $n=5$ is a
degree-8 complete intersection of three quadrics in $\mathbb P^4$ (the five coordinates
of $v$; the quadrics are the $a^2,a^3,a^4$ coefficients of $v^2$), of genus 5. The slice
$[v]_{a^4}=r[v]_{a^3}$ is a hyperplane through the known point $v=1$ ($u=0$). By Arya's
count it has contact order 3 there [proof-review], which leaves $8-3=5$ residual points.
So a quintic is what this pencil should give. The two $S_5$ examples are evidence about
**this pencil only**. They do not show that every useful slice or pencil has the difficulty.
The quintic number is in $P$ anyway by the octic theorem. Other
slices and other auxiliary fields were not searched.

### 8.4 Status

Rational Kernels stays **separate and active**. What this section established:
(i) Arya's $n=4$ construction is correct, with settings in
$\mathbb Q(\sqrt{f(q)})$. (ii) For symmetric offset sums at smooth crossings,
witnesses are forced term by term, but in the crossing field (Proposition 3′; the wider
statement was withdrawn). (iii) Arc length over chains is open beyond the
one-step Huber–Wüstholz scope. The chain obstruction is conditional.
§9 decides the next question, whether the crossing itself is irreducibly two-slope.

## 9. Arya's ellipse decomposition

*Observation (due to Arya, 2027-01-01).* In the family $s=ct$, the two equations of (7)
for class $i$ say that the sub-chain
$$
W_i(s)=\operatorname{diag}(1,\lambda)\sum_{j\in J_i}K_jV_{\beta_j}(s)
$$
alone satisfies $W_i(s_*)=h_iV_{b_i}(t_*)$. The right side runs over one ellipse.
So every other group can be discarded, and one chain crossed with one ellipse
recovers the target, even for non-constant $c$.

**Relevance gate.** Uniform statement: *every* crossing of two symmetric offset sums
with $s_*^2\in K(X_*)$ (all $n$, all settings) reduces to a one-chain, one-fixed-curve
crossing. If true, the multi-term two-slope crossing adds no power in that range,
and any new power must come from $s_*^2\notin K(X_*)$. If false, a genuinely two-slope
crossing exists already in the cheapest range. Outcome is written first; numerics
(AGENTS §5.2(b), one hour) only check the written proof on the §7 examples.

### 9.1 The decomposition [proof-review]

Notation as in §2: $K_0=K(X_*)$, $t_*=\sqrt{X_*}$, $\rho_i=(X_*+b_i)^{-1/2}$,
$L_*=K_0(t_*,\rho_1,\dots,\rho_n)$, a multiquadratic extension of $K_0$ with group $G$.
Call the classes **independent** if $X,X+b_1,\dots,X+b_n$ are independent in
$K_0^\times/K_0^{\times2}$, so $[L_*:K_0]=2^{n+1}$ and the monomials
$t^\varepsilon\rho_S$ form a $K_0$-basis of $L_*$.

**Theorem 9.1.** Let $W(s_*)=Z(t_*)$ be a crossing of $Z=\sum_ih_iV_{b_i}$ and
$W=\operatorname{diag}(1,\lambda)\sum_jK_jV_{\beta_j}$ with all settings in $K$, all
$\gamma_j(s_*)\in L_*$ (Partner Lemma), $s_*=c\,t_*$ with $c\in K_0^\times$ (constant or not),
and independent classes. Group the terms by the class of $\gamma_j(s_*)$:
$J_m=\{j:\gamma_j(s_*)\in K_0\,m\}$ for monomials $m$. Then, as real numbers,
$$
W_{J_{\rho_i}}(s_*)=h_i\,V_{b_i}(t_*)\quad(i=1,\dots,n),\qquad
W_{J_m}(s_*)=0\quad(m\notin\{\rho_1,\dots,\rho_n\}). \tag{9}
$$
For $J_{\rho_i}$ and $c\in K$ (9) is exactly the pair of equations (7).

*Proof.* Since $\gamma_j^2=c^2X_*+\beta_j\in K_0$, Kummer theory puts $\gamma_j$ in
$K_0^\times m_j$ for one monomial $m_j$, so the $J_m$ partition the terms. A term with
$\gamma_j\in K_0m$ contributes $s_*/\gamma_j\in K_0\,t\,m$ to the first coordinate and
$\beta_j/\gamma_j\in K_0\,m$ to the second (note $m^{-1}\in K_0m$). The term $h_iV_{b_i}(t_*)$ of $Z$ contributes to the
classes $t\rho_i$ and $\rho_i$ only. The real numbers $W_x(s_*)$, $Z_x(t_*)$ are
elements of the subfield $L_*\subset\mathbb R$, so the crossing is an identity in $L_*$.
Taking the coefficient of each basis monomial gives, for each $m$, the first
coordinate in class $tm$ and the second in class $m$, both coming from $J_m$ alone. $\square$

So, for every $i$ with $h_i\ne0$, the group $J_{\rho_i}$ is non-empty, and its
sub-chain meets the ellipse
$$
E_i:\ x^2+y^2/b_i=h_i^2
$$
at $p_i=h_iV_{b_i}(t_*)$, and $t_*=-b_i\,x(p_i)/y(p_i)$. Each $W_{J_m}$ with $m$ not a
singleton passes through the origin at $s_*$ and carries no readout (its point is $0$).

**Isolation and the coincident-arc case** [proof-review]. The closures of $W_i$ and $E_i$ are
irreducible, so $W_i\cap E_i$ is finite unless $W_i\subseteq E_i$. Write
$N(s)=x(s)^2+y(s)^2/b_i$ for the sub-chain. If $J_i$ has two terms with distinct
$\beta$ and non-zero weights, the coefficient of $1/(\gamma_j\gamma_k)$ in $N$ is
$2K_jK_k(s^2+\lambda^2\beta_j\beta_k/b_i)\ne0$. The functions $1/(\gamma_j\gamma_k)$
lie in distinct non-trivial classes of $K(s)^\times/K(s)^{\times2}$, because the $s^2+\beta$
are pairwise coprime and squarefree. So $N$ is not constant and the crossing is
isolated. The coincident case is a **single term** (after merging equal shifts).
A single term solves (7) only if $g=\kappa(X+b_i)$, that is, $c^2X+\beta=\kappa'(X+b_i)$ in $A$,
and then the second equation forces $\lambda\beta=cb_i$, so $c\in K$, $\beta=c^2b_i$, $\lambda c=1$,
$K=h_i$. Then $W_i(s)=h_iV_{b_i}(s/c)$ is the ellipse itself: the **trivial
reparametrisation**. So the only coincident arc is the trivial partner. Transversality is
a further open condition, checked below.

**Dependent classes.** If the classes are dependent, the same argument works in the
quotient basis. A component then equates a sub-chain of $W$ with the sub-chain of the $Z$-terms
whose classes coincide modulo $K_0^{\times2}$. Such a component has two or more $Z$-terms only if
$(X+b_i)(X+b_k)\in K_0^{\times2}$ for some $i\ne k$, that is, if $Z$ **itself** carries a
square witness between two of its terms.

### 9.2 Numerical checks [exact settings, numerical at 40–50 digits]

[Script](scripts/WALL_rk_decomposition.py) ([output](scripts/WALL_rk_decomposition.out)),
[script](scripts/WALL_rk_ellipse_groups.py) ([output](scripts/WALL_rk_ellipse_groups.out)).
The transversality number is $\nabla E_i\cdot W_i'(s_*)$. A non-zero value means $W_i$ is not tangent to $E_i$.

| Case | Group | $\lvert W_i(s_*)-h_iV_{b_i}(t_*)\rvert$ | $\nabla E\cdot W_i'$ |
|---|---|---|---|
| $n=2$, §7.2, $c=1$ | class $b=2$, 5 terms | $3\cdot10^{-40}$ | $1.80$ |
| $n=2$, §7.2, $c=1$ | class $b=3$, 5 terms | $4\cdot10^{-40}$ | $1.24$ |
| $n=3$, $F=X^3-6X^2+9X-1$, $c=1$, $b=2$ | 6 terms, roots $0.1206,\ 2.347,\ 3.532$ | $\le8\cdot10^{-51}$ | $-0.30,\ -0.28,\ -0.20$ |
| $n=2$, $c=X-2$ (non-constant), $b=3$ | 4 terms, roots $1.586,\ 4.414$ | $\le1.2\cdot10^{-50}$ | $-2.27,\ -0.19$ |

The $n=3$ group was built from **one class only**: shifts $2,410,62/9075,40046/6627,\dots$
from the coset $(2,1)+2E(\mathbb Q)$, with (7) for $b=2$ solved over $\mathbb Q$ (nullity 1).
The same rational weights work at all three real roots, with signs decided at each root.
For the non-constant case the shifts $73/25,97/9,481/25,41$ lie on the twisted curve
$\{\beta:((X-2)^2X+\beta)(X+3)\in A^2\}$ (found by search). In every case the point read
from the ellipse, $-b\,x/y$, equals $t_*$. So one chain crossed with one ellipse recovers the
root transversally. For $c=1$ the combination that eliminates $h$,
$\sum_jK_j(cb-\lambda\beta_j)/\sqrt{s^2+\beta_j}$, vanishes at $s_*$ to working precision,
which is the Reciprocal Sections form.

### 9.3 General $s_*$: which crossings split [proof-review]

**Proposition 9.2 (split when $s_*^2\in K_0$).** Let $s_*\in L_*$ with $s_*^2\in K_0$ and
independent classes. Then $s_*\in K_0\,m_s$ for a monomial $m_s$, every $\gamma_j(s_*)$ is in a single
class, and the crossing identity splits into the group identities
$$
W_{J_m}(s_*)=\bigl(Z_x[m_sm],\ Z_y[m]\bigr),
$$
where $Z_x[\kappa]$, $Z_y[\kappa]$ are the class-$\kappa$ components of $Z(t_*)$.
*Proof.* As for Theorem 9.1; the first coordinate of a $J_m$-term now lies in class $m_sm$. $\square$

For $m_s=t$ (that is, $s=ct$) this is (9). For $m_s=t\rho_S$ with $S\ne\emptyset$ (§7.1's
other monomials, $|S|$ even for Klein symmetry), a group's right side is
$(h_kt_*\rho_k,\ -h_ib_i\rho_i)$ when $S=\{i,k\}$. That is a point of the **hybrid curve**
$t\mapsto\bigl(h_kt/\sqrt{t^2+b_k},\,-h_ib_i/\sqrt{t^2+b_i}\bigr)$, which takes its abscissa from one $Z$-term and its
ordinate from another. Otherwise the right side has at most one non-zero coordinate, so the point lies on a coordinate axis.
So **every** group meets a fixed curve built from at most two terms of $Z$. Whether hybrid curves are drawable is not examined.

**Proposition 9.3 (no split when $s_*^2\notin K_0$).** Then some $\sigma\in G$ has
$\sigma s_*\ne\pm s_*$. Applying $\sigma$ to the crossing gives
$W^{\varepsilon_\sigma}(\sigma s_*)=Z^{\varepsilon'_\sigma}(\sigma t_*)$, where $\varepsilon$ flips the signs of
weights. A class component of the identity is
$2^{-r}\sum_\sigma\chi(\sigma)\,W^{\varepsilon_\sigma}(\sigma s_*)$: a combination of points of
sign-variants of $W$ at **different** parameters. It is not a sub-chain of $W$ at one parameter.
The argument of 9.1 therefore does not apply. This does not show that a genuine crossing exists. It shows that
the decomposition gives no obstruction there. This is exactly the §6 main component
($s=t(P+Q\omega)$, $\gamma=A\rho_1+B\rho_2$), whose Gröbner basis did not finish. *(Superseded by §10: over $K_0(s_*^2)$ instead of $K_0$
the crossing does split, by Theorem 10.1.)*

### 9.4 What the single crossing is, in repo terms, and what disappeared

* **Constant $c$.** Eliminating $h_i$ from (7) gives
  $\sum_{j\in J_i}K_j(cb_i-\lambda\beta_j)/\sqrt{c^2X_*+\beta_j}=0$, a signed reciprocal sum in
  $X$ with weights in $K$. It is a [Reciprocal Sections Thm 1](Wall-Reciprocal-Sections.md) readout,
  as §7.4 said. Arya's ellipse is the geometric form of the same readout.
* **Non-constant $c$.** Then $c/\sqrt{c^2X+\beta}=\pm1/\sqrt{X+\beta/c^2}$ has a
  root-dependent shift, and the $h$-free combination has the root-dependent weight
  $c(X_*)b_i-\lambda\beta_j$. So it is **not** a Reciprocal Sections readout over $K$, and §7.4's
  sentence is corrected. The ellipse crossing still works with settings in $K$. It is a guarded chain in
  $s$, with a vertical scaling, crossed with a centred, axis-aligned ellipse. That is the drawing of
  [Square Sections Thm 2](Wall-Square-Sections.md) with $C=0$ and the ellipse supplied directly. The
  witness condition is $(\theta+\beta_j)(X+b_i)\in A^2$ with $\theta=c^2X$: simultaneous squares in the
  generator $\theta$, twisted by the class of $X+b_i$ (a non-linear element of $\mathbb Q[\theta]$). The twisted
  shift curve has the same genus as $C_i$. It need not contain the point $\beta=c^2b_i$, so it may have no $K$-points.
* **The advantage that disappeared.** For $s_*^2\in K_0$ with independent classes, the
  multi-term $Z$ and the multi-group $W$ contribute nothing. The crossing is one sub-chain against one
  term of $Z$ (an ellipse), or at most two terms (a hybrid curve). The "free $Z$-classes of the crossing
  field" (§8.2) are used **one class at a time**. A crossing never mixes them, so the
  hoped-for accumulation across independent terms of two chains does not happen in this range. Witnesses are still
  individual, in the class of one $Z$-term.
* **What survives.** (a) The twisted, moved-generator witness condition for non-constant $c$.
  That is new relative to §7.4, but still a simultaneous-squares problem. (b) Crossings with
  $s_*^2\notin K_0$ (Proposition 9.3), where no split is known. (c) Dependent $Z$-classes,
  which need witnesses on the $Z$ side. **Where new power could lie: (b)** (examined in §10: it
splits over $K_0(s_*^2)$). For the wall ($n\ge9$) this is
  $d=\deg s_*^2>n$, with shift curves of genus $\ge769$ (§4).

**The wall does not move.** Theorem 9.1 is a structural reduction of the cheapest family
(Arya's observation, now proved for $s_*^2\in K_0$ and independent classes, including
non-constant $c$). Next step for this front: decide Proposition 9.3's case. Either find a
crossing with $s_*^2\notin K_0$ whose class components cannot be realised by fixed-curve
crossings, or extend the decomposition to it, for example via the Galois orbit of $s_*$.

## 10. Crossings with $s_*^2\notin K(X_*)$ (Proposition 9.3's case)

*Asked by Arya after §9.* The question is whether a crossing whose slope square is not in $K_0=K(X_*)$ escapes
the decomposition, and if it does, what it buys.

**Relevance gate.** The uniform statement is a classification of *all* Klein-symmetric crossings
of symmetric offset sums under the Partner Lemma hypotheses, for all $n$. There are two possible outcomes.
(a) Every crossing splits into one-chain, one-fixed-curve crossings; then the two-slope mechanism gives no
multi-class power at all. (b) Some crossings do not split; then the note must say exactly which
ones, and whether they avoid per-term witnesses. The computation is AGENTS §5.2(b)/(c) and checks the written
statement on the $n=2$ main component. Time box: one hour.

**Scope of the whole section.** Klein-symmetric partners: $W=\operatorname{diag}(a,e)\sum_jk_jV_{\beta_j}$,
$Z=\sum_ih_iV_{b_i}$, settings in $K\subseteq P$. The crossing $p_*$ is smooth on both curves and the
birational inverses are regular there (Partner Lemma, §2), so $s_*,\gamma_j\in L_*$. The classes
$X,X+b_1,\dots,X+b_n$ are independent in $K_0^\times/K_0^{\times2}$. Singular crossings and
non-symmetric placements ($p\ne0$ or a non-diagonal $A$) are not covered.

### 10.1 The twisted decomposition [proof-review]

Put $K_1=K_0(s_*^2)\subseteq L_*$ and $H=\operatorname{Gal}(L_*/K_1)$. Because
$\tau s_*=-s_*$ and $\sigma s_*=s_*$ (§2), $s_*^2$ is fixed by $\tau$ and $\sigma$, so
$K_1\subseteq K_0(\rho_S:|S|\text{ even})$. Let $M_1$ be the group of classes
of $\langle X,X+b_i\rangle$ that become squares in $K_1$. It is generated by some products
$\prod_{i\in S}(X+b_i)$ with $|S|$ even. Call $i\sim k$ if $(X+b_i)(X+b_k)\in M_1$,
that is, if $\rho_i\rho_k\in K_1$.

**Theorem 10.1.** Under the scope above:
1. $s_*\in K_1^\times t$ and every $\gamma_j\in K_1^\times m_j$, with $m_j$ a monomial in $t,\rho_i$.
   So every partner term carries an **individual witness in $K_1$**:
   $(s_*^2+\beta_j)\,m_j^{-2}\in K_1^{\times2}$.
2. The crossing identity splits over $K_1$ into components indexed by the classes modulo $M_1$. The
   component of a class $[\rho_i]$ reads
   $$
   W_{J_{[i]}}(s_*)=\sum_{k\sim i}h_k\,V_{b_k}(t_*),\qquad J_{[i]}=\{j:m_j\equiv\rho_i\bmod M_1\}, \tag{10}
   $$
   and every other group satisfies $W_J(s_*)=0$. All groups are evaluated at the **same** parameter $s_*$.
3. **Dichotomy.** If $\sim$ is trivial (no $\rho_i\rho_k\in K_1$), every component is a crossing of one
   sub-chain with one ellipse $x^2+y^2/b_i=h_i^2$, exactly as in §9. This holds even though $s_*^2\notin K_0$. If
   $i\sim k$ for some $i\ne k$, the component (10) is a genuine crossing of a $W$-sub-chain with a
   multi-term $Z$-sub-chain. Over $K_1$ that sub-chain is a **single class with $K_1$-weights**:
   $Z_{[i]}(t_*)=\rho_i\bigl(t_*c,\,-c'\bigr)$ with
   $c=\sum_{k\sim i}h_k\rho_k/\rho_i$ and $c'=\sum_{k\sim i}h_kb_k\rho_k/\rho_i$, both in $K_1$.

*Proof.* (1) $s_*^2\in K_1$ and $\gamma_j^2=s_*^2+\beta_j\in K_1$. The extension $L_*/K_1$ is
multiquadratic with Kummer group generated by the classes of $t,\rho_i$. By Kummer theory an
element of $L_*$ whose square lies in $K_1$ is in $K_1^\times$ times a monomial. For $s_*$ that monomial is $t$, by the $\tau,\sigma$
parities, because $K_1$ contains no monomial involving $t$. (2) The monomials modulo $M_1$ form a $K_1$-basis of $L_*$.
A term with $\gamma_j\in K_1^\times m_j$ contributes to the first coordinate in class $tm_j$ and to the second in class $m_j$. The
$Z$-term $k$ contributes in classes $t\rho_k$ and $\rho_k$. Comparing coefficients, as in
Theorem 9.1, gives (10). (3) $\rho_k/\rho_i=(X_*+b_i)\rho_i\rho_k\in K_1$ for $k\sim i$. $\square$

So the multi-class accumulation Arya asked about **does occur**, but only in one form. The
partner slope must satisfy $\sqrt{(X_*+b_i)(X_*+b_k)}\in K_0(s_*^2)$. Then $Z$'s classes $i$ and $k$
are **one class over $K_1$**, and the crossing is the §9 picture over the larger field $K_1$
with $K_1$-valued weights on the $Z$ side. This is the "dependent $Z$-classes" case of §9.1, moved to $K_1$.
Per-term witnesses remain, now in $K_1$.

*Galois descent.* Over $K_0$ the class-$k$ parts can still be separated, but only by
averaging over $\operatorname{Gal}(K_1/K_0)$. For example,
$h_kV_{b_k}(t_*)=[K_1:K_0]^{-1}\sum_{g}\chi_k(g)\,W^{(g)}_{J_{[k]}}(gs_*)$, where $W^{(g)}$ is the sign variant with
$g\gamma_j$ in place of $\gamma_j$. This is a signed mean of points of $W$ at the **conjugate slopes**
$gs_*\ne\pm s_*$. Each $W^{(g)}(gs_*)$ is another real or complex point of the algebraic curves
$W\cap Z$. So this identity relates several crossings. It is not a single-curve readout.

### 10.2 The $n=2$ main component [proof-review + numerical]

For $n=2$, $K_1\subseteq K_0(\omega)$ with $\omega=\rho_1\rho_2$. So $s_*^2\notin K_0$ forces
$K_1=K_0(\omega)$ and $1\sim2$. **Every** Klein-symmetric $n=2$ crossing with $PQ\ne0$, which is
every nontrivial one by §6.1–6.2, is therefore a genuine two-term crossing. It has one component,
all partner terms lie in the class of $\rho_1$ over $K_1$, and the witnesses are
$(s_*^2+\beta_j)(X_*+2)\in K_1^{\times2}$. This matches the ansatz $\gamma_j=A_j\rho_1+B_j\rho_2$ of (4),
since $\gamma_j=\rho_1(A_j+B_j(X_*+2)\omega)$.

*Check* ([script](scripts/WALL_rk_main_component.py), [output](scripts/WALL_rk_main_component.out)).
The real solution of the §5 system ($\beta=(5,7)$) was refined to 2500 digits (residual $10^{-2530}$). It has
$P(X_*)=-0.5765$ and $Q(X_*)=6.632$, so $s_*^2\notin K_0$.
The witness identities $(s_*^2+\beta_j)(X_*+2)=(A_j+B_j(X_*+2)\omega)^2$ hold to $10^{-2529}$.
$|W(s_*)-Z(t_*)|<10^{-2530}$, while $|W(s_*)-h_iV_{b_i}(t_*)|=1.20$ and $1.15$. So no single $Z$-term
carries the crossing, as Theorem 10.1(3) predicts for $n=2$.
*Settings field.* PARI `algdep` finds no relation of degree $\le48$ for
$h_2,k,a^2,e^2$ at 2500 digits. So these settings have degree $>48$ over $\mathbb Q$, or a
relation of degree at most 48 with coefficients longer than about 50 digits. Whether they lie in $P$ is not decided. A
partner with settings in a known subfield of $P$ on the main component was not found. For fixed $s$ it would need
six points on one genus-5 curve $C_s^{(X+2)}$ ((3) has 8 rational equations and $m+2$
unknowns). The search was not attempted.

### 10.3 What survives, and what it buys

* **For $n\ge4$, a non-merging $K_1$ is possible**, for instance $K_1=K_0(\rho_1\rho_2\rho_3\rho_4)$. Theorem 10.1(3)
  then reduces the crossing to ellipse crossings at a slope $s_*$ with $s_*^2\notin K_0$. That is a twisted version
  of §9, and it needs witnesses in $K_1$.
* **Merging $K_1$** gives genuine multi-term crossings (the $n=2$ main component is the basic
  example). They let several $Z$-classes contribute at once, but only classes that are *already one class over
  $K_1$*. The price is a larger witness field, with $[K_1:K_0]\ge2$. For $n=2$ this raises $d=\deg_Ks_*^2$ from 2 to 4,
  and the genus of the shift curves (6) from 0 to 5 (§6.3). In general $d\le[K_1:K]$. No lower bound beyond
  Proposition 2 is claimed. Each term still needs its own witness in $K_1$.
* **No crossing in this scope avoids per-term witnesses.** The component identities (10) are
  $K_1$-linear in the weights. Each term needs $s_*^2+\beta_j\in K_1^\times m_j^2$. This is Proposition 3′ made
  explicit, with the field $K_1$ named.
* **Advantage that disappeared.** There is no crossing in which independent classes of $Z$
  (independent over $K_0(s_*^2)$) accumulate. Accumulation across classes is always single-class
  accumulation over the field generated by the partner's slope square. The two-slope mechanism's
  possible gain therefore reduces to choosing that field, so that $Z$'s twists become free witnesses over it. This does not
  lower the genus of the shift curves. For $n=2$ it raises it.
* **Not covered.** Singular crossings (branch fields), non-symmetric placements (no parity
  constraint, so $K_1$ may contain $t$-classes and the $x/y$ pairing twists), towers, and arc length
  (§8.2, open).

**The wall does not move.** The outcome is (a), modified: nothing escapes the
decomposition. The only non-ellipse crossings are single-class crossings over $K_0(s_*^2)$, and
the multi-class structure is paid for by a larger witness field. The front's sharpest open question is now
outside this scope: singular or non-symmetric crossings, or arc length.

## 11. Outside Theorem 10.1: general placements, singular crossings, partners in $P$, arc length

*Asked by Arya after §10.* This section takes three items in order. First, non-symmetric placements and singular crossings:
is a witness ever *not* needed? Second, a merging partner with settings provably in $P$. Third, a short scope note on
arc length.

**Mechanisms and tests (named first).**
- (i) *Smaller point field.* A crossing whose plane point generates a smaller field than the partner's branch, as in
  Arya's $y=x^4$ example, might avoid a witness. Test: the Kummer argument at a crossing with $Z$, for any placement.
- (ii) *Conjugate branches.* The crossing sits at a node of the partner whose two branches are conjugate over $K(p_*)$.
  Then the radicals need only lie in a quadratic extension. Test: does the crossing still split into known readouts?
- (iii) *Points over solvable fields.* Plane sections of the projective witness curve give points over quartic
  fields with group in $S_4$. Test: build an $n=2$ merging partner with them, with an exact field check and a
  60-digit crossing check; then bound the method in $d$.

### 11.1 Any placement, at a crossing that is smooth on the partner [proof-review]

**Theorem 11.1.** Let $Z=\sum_ih_iV_{b_i}$ have settings in $K\subseteq P$. Let $p_*=Z(t_*)$ be a smooth point of
$Z$'s image curve at which $Z$'s birational inverse is regular, so $K(p_*)=L_*$ (Partner Lemma; this includes
the Zariski closure, i.e. all sign branches). Let $W$ be any drawn chain over $K$ whose normalisation $C_W$ has
function field $K(u,\delta_1,\dots,\delta_r)$, with $u$ a rational base parameter and
$\delta_k^2\in K(u,\delta_1,\dots,\delta_{k-1})$. This covers affine images of any kind, translations,
offsets of offsets and mixed slope parametrisations. Suppose $C_W\to W$ is birational and $p_*=W(\tilde p)$ is a smooth point of
$W$'s image curve with $u,\delta_k$ regular at $\tilde p$. Then:
1. $u(\tilde p)$ and every $\delta_k(\tilde p)$ lie in $L_*$. So **every radicand of the chain is a square in $L_*$**.
2. (Kummer.) Put $K^{(0)}=K_0(u(\tilde p))$ and $K^{(k)}=K^{(k-1)}(\delta_k(\tilde p))$. Then
   $\delta_k(\tilde p)\in (K^{(k-1)})^\times\cdot m_k$ for a monomial $m_k$ in $t,\rho_i$.
   So each radical needs an individual witness over the field generated by the earlier data.

*Proof.* As in Proposition 3′: birationality and smoothness give $K(\tilde p)=K(p_*)$, and regular functions take
values in the residue field. So $K(u(\tilde p),\delta_k(\tilde p))=K(p_*)=L_*$, where the last equality is $Z$'s side.
Part 2 is Kummer theory for the multiquadratic extension $L_*/K^{(k-1)}$. $\square$

*How this answers (i).* Arya's $y=x^4$ phenomenon is a gap between the **slope field** and the
point field. At a crossing with $Z$ that gap plays no role, because the point field is fixed by $Z$ as $L_*$. What is forced
is the base parameter and the radicals, whatever the slope does. In this scope, the only chains with **no** witness
are chains with no radicals. Then $W$ is a $K$-rational curve through $p_*$, hence through its whole Galois orbit.
That is the original rational-kernel problem of [Wall-Rational-Kernels](Wall-Rational-Kernels.md) and its review
(conics excluded, §1's $n2^{n-1}$ remainder conditions). If $C_W\to W$ is not birational, replace $C_W$ by the
normalisation of the image, whose function field is a subfield. The theorem applies to that subfield's radicals.

**Singular crossings** [proof-review]. If $p_*$ is singular on $W$ (and smooth on $Z$), then
$L_*=K(p_*)\subseteq K(\tilde p)$ for each branch $\tilde p$ of $W$ through $p_*$. The radicals are needed only in
$K(\tilde p)$, whose degree over $L_*$ is at most the number of branches through $p_*$. A **tangency** at a point that is
smooth on both curves relaxes nothing, since only smoothness enters. `inter_x`/`inter_y` ([Defs](../../Pptc/Defs.lean))
require only that the cropped curves meet in exactly one point, so nodal and tangential crossings are legitimate readouts.

### 11.2 Nodal crossings with conjugate branches [proof-review]

Let $W$ be Klein-symmetric and let the crossing branch have $s_1\in L'=L_*(\sqrt v)\setminus L_*$, $v>0$, with
$\gamma_j(s_1)\in L'$ and $W(s_1)=p_*\in L_*^2$. Then the conjugate branch ($\sqrt v\mapsto-\sqrt v$) maps to
$\overline{p_*}=p_*$. So $p_*$ is a node of the algebraic curve, and its second branch may lie on a different sign variant
(another offset side). Per-term witnesses are then needed only in $L'$. This is mechanism (ii).

**Proposition 11.2.** Suppose $v\in K_0$ is outside the classes $\langle X,X+b_i\rangle$, so $L'/K_0$ is multiquadratic. Then
Theorem 10.1 holds in $L'$ with the monomials $\langle t,\rho_i,\sqrt v\rangle$. Because $Z$ has no $\sqrt v$-component:
- If the class of $s_1$ contains no $\sqrt v$, every group with $\sqrt v$ in its class satisfies $W_J(s_1)=0$, and
  the rest is Theorem 10.1 in $L_*$.
- If the class of $s_1$ contains $\sqrt v$ (e.g. $s_1=t\,c\sqrt v$, $c\in K_0$), each group has its abscissa in one class
  and its ordinate in another. For $m_j=\sqrt v\rho_i$: $W_J(s_1)=(h_it_*\rho_i,\,0)$. For $m_j=\rho_i$: $W_J(s_1)=(0,\,-h_ib_i\rho_i)$.
  Each group crosses a **coordinate axis** at a point that gives $X_*$. The vanishing coordinate is a signed
  reciprocal sum, $\sum_{J}k_j\beta_j/\sqrt{s^2+\beta_j}=0$ resp. $\sum_Jk_j/\sqrt{s^2+\beta_j}=0$, which is a
  [Reciprocal Sections Thm 1](Wall-Reciprocal-Sections.md) readout in $\theta=c^2vX$. The witnesses put all
  $\theta+\beta_j$ of a group in one common class $v(X+b_i)$ of $A$.

*Proof.* Theorem 10.1's proof with $L'$ in place of $L_*$. A term in class $m$ has abscissa in class $m_sm$
and ordinate in class $m$. The $Z$-components lie in classes without $\sqrt v$. $\square$

So a conjugate-branch node buys **one extra free square class $v$**, nothing more. It produces axis crossings of known
type (reciprocal sums with a common class). It does not produce a crossing without witnesses. For
$v\notin K_0\cdot\langle t,\rho_i\rangle$, $L'/K_0$ is not multiquadratic, and the argument does not apply. That case is open.

### 11.3 A merging $n=2$ partner with settings in $P$ [exact + numerical]

[Script](scripts/WALL_rk_merging_partner.py), [output](scripts/WALL_rk_merging_partner.out).
Take $F=X^2-6X+7$, $Z=V_2+h_2V_3$, and $s=t(1+\omega)$, so $K_1=K_0(\omega)$ merges both classes (§10.2). Use the
projective witness $w_j^2=e_j(s^2+\beta_j)(X+2)$ with $w_j\in K_1\otimes F_j$ and $e_j,\beta_j\in F_j$. In $w$-space
$\mathbb P^3$ this is a curve $C$ cut out by two quadrics, of genus 1 (Local Sections §10 value at $d=4$).
- A search over small $w\in K_1$ found **no** rational points on $C$ for twelve choices of $(P,Q)$ (with $w$ coefficients up to 4).
  So rational settings were not reached.
- Instead, each of seven rational planes meets $C$ in four points over a quartic field $F_j$. All seven
  quartics have Galois group $S_4$ [exact, PARI `polgalois`]. A real point with $e_j>0$ was taken on each.
  $S_4$ is solvable, so the real point lies in $L\subseteq P$. So $\beta_j,e_j,w_j\in K:=F_1\cdots F_7\subseteq L$.
- **Non-degeneracy** ($\sqrt2\notin K$, so $X_*\notin K$). Classes $2,7,17,23,14,34,46,161,782$ are not in
  the group generated by the discriminant classes of the $F_j$ [exact]. Every quadratic subfield of the compositum of the
  $S_4$ closures comes from these discriminants. The reason: a subdirect product of copies of $A_4$ has no index-2 subgroup,
  because $C_3$ acts without fixed points on the $V_4$ parts [proof-review]. So $\sqrt2\notin K$, and no quadratic subfield
  of $K$ merges the classes $X,X+2,X+3$. Independence of these classes over $K_0K$ beyond quadratic subfields was not
  proved separately. The four sibling crossings below are consistent with it.
- The weights solve the $8\times8$ system at the four sibling points (smallest singular value $0.048$). The system
  is $\operatorname{Gal}(\overline{K}/K)$-stable and its solution unique, so $\kappa_j=k_j\sqrt{e_j}$ and $h_2$ lie in $K$.
  The drawn weights $k_j$ lie in $K(\sqrt{e_j})\subseteq L$. Whether $\sqrt2\in K(\sqrt{e_1},\dots,\sqrt{e_7})$ was not checked. That affects only the
  non-degeneracy claim for the weights, not the validity of the drawing.
- Crossing at $X_*=3+\sqrt2$: $|W(s_*)-Z(t_*)|=10^{-59}$, crossing determinant $-0.136$ (transversal).
  $|W(s_*)-V_2(t_*)|=6.0$ and $|W(s_*)-h_2V_3(t_*)|=1.15$, so the crossing is genuinely two-term (merging).

So **merging partners with settings in $P$ exist** for $n=2$. This is a validation of Theorem 10.1's second case,
not a new number, because $X_*$ is solvable.

**Proposition 11.3 (the method stops far below the wall)** [proof-review]. For a merging partner with
$d=\deg_Ks_*^2$, the projective witness curve is a complete intersection of $d-2$ quadrics in $\mathbb P^{d-1}$, of degree
$2^{d-2}$. A hyperplane section has $2^{d-2}$ points. A hyperplane through known points, with contact, absorbs at most
about $d$ of them (it has $d-1$ free conditions). So the residual field has degree at least $2^{d-2}-d$, and by uniform
position it generically has the full symmetric group. That degree is $\le8$ (the octic theorem, [Lean]) only for
$d\le5$, and solvable only in special position. Proposition 2 needs $d\ge9$ for a new number. There the settings produced
this way are roots of polynomials of degree $\ge119$ with generically symmetric group, which is a harder instance of
the wall. For $n=3$, a merging $K_1=K_0(\rho_i\rho_k)$ gives $d\ge6$ in the generic case ($d=[K_1:K]=2n$, as for $n=2$),
hence degree-16 sections. No $n=3$ example was attempted for that reason.

### 11.4 Arc length: what is and is not excluded (scope note, no new result)

On a chain $W=\sum_jk_jV_{\beta_j}(s)$ all $V_{\beta_j}'(s)$ are parallel to $(1,s)$. So on an interval where
$\sum_jk_j\beta_j(s^2+\beta_j)^{-3/2}$ keeps its sign, arc length is exactly additive,
$\ell_W=\sum_jk_j\ell_{\beta_j}(s)$. Each $\ell_{\beta_j}$ is an integral on the genus-1 curve
$w_1^2=1+s^2,\ w_2^2=s^2+\beta_j$. An `arc_of_length` endpoint ([Defs](../../Pptc/Defs.lean), the constructor after
`restrict`) with $P$-valued start and length therefore imposes one relation among periods of **different** elliptic curves.
This is the accumulation without individual witnesses that Arya asked about.
- **Excluded (one step):** [Toolkit Escape](Wall-Toolkit-Escape.md) Thm A, which rests on the published
  Huber–Wüstholz theorems (2022; Thms 1.1, 1.6), [proof-review] modulo citation. One arc step on a drawable algebraic
  curve with algebraic data and an algebraic endpoint is a disguised algebraic step. This applies to $W$ as one drawable curve.
- **Not excluded:** chains in which arc-length endpoints feed later offsets or crossings. Toolkit Escape (C), which
  would exclude those, is `[conditional: André's generalised period conjecture for 1-motives; Schanuel]`. Its stated
  break point (differentials of $\ell$-descent type) is open. I did not re-derive Thm A or test (C) here.

### 11.5 Status

- Within smooth crossings (any placement, nested offsets), witnesses are forced radical by radical (Thm 11.1).
  Avoiding them entirely means a rational curve through the Galois orbit, which is the original kernel problem.
- Singular crossings relax the witness field only to the branch field. For conjugate-branch nodes with $v\in K_0$, this
  gives one extra class and yields axis (reciprocal-sum) readouts (Prop 11.2).
- Merging partners with settings in $P$ exist at $n=2$ via $S_4$ plane sections (§11.3). The method cannot reach
  $d\ge9$ (Prop 11.3).
- **The wall does not move.** Open for this front: nodes with $v\notin K_0\cdot\langle t,\rho_i\rangle$, singular points
  with three or more branches, rational kernels of high degree that are drawable, and arc-length chains (conditional only).
