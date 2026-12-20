# Can a high-degree map of square witnesses split into smaller steps?

2026-12-20 · Codex (GPT-6) · Front 4 · Full $P$ offset route · [proof-review]

**Answer for direct maps.** Suppose the degree-$D$ input still has
Galois group containing $A_D$ over the field of available constants.

* On the linear-shift curve, **every** nonbirational map to a curve
  over those constants costs at least $2^{D-3}$ in degree ($D\ge7$).
  This includes the inverse image of **every line** in the plane of
  quadratic forms, with any fixed twist of the square identity.
* On the **whole surface** of quadratic witnesses, every nonbirational
  dominant generically finite map to a surface costs at least
  $2+(D-6)\max(3,\lfloor D/4\rfloor)$ for $D\ge9$.
  In particular a map to a rational surface cannot factor entirely
  into steps of degree $<D$.

The issue is the degree of an **individual step** even if the product
is arbitrarily large. Theorems 1 and 2 also treat auxiliary parameter
spaces carrying more information than the witness. Theorem 3 applies
the curve result to an algebraic recipe on the generic unordered input.
Section 7 allows Galois steps of arbitrary degrees and gives a bound
of order $4^D/\sqrt D$ on coefficient degree for a generic shift
obtained by a tower of quadratic steps.

The claims concern dominant maps. An isolated algebraic point is outside
their scope. For a one-parameter construction on the quadratic surface,
the line result concerns a line in the **form plane**, not an arbitrary
curve on the surface. No nonmembership in $P$, $M_8$ or $M$ follows.

## 0. Construction attempted and test

[PLAN-wall §0.3](PLAN-wall.md) and [Lead O](ledger/IDEAS.md) ask for
enough squares before drawing a root. Try choosing a free parameter on
a line, or two parameters on a plane. Solve a succession of equations
of degree $<D$ in reverse order along a map from the witness variety.
An interval of successful shifts or an open set of positive forms would
supply the offsets of [Ampleness §§1–3](Wall-Offset-Ampleness.md) or
[Certificate §2](Wall-Offset-Certificate.md) over suitable available
fields. The degree hypothesis is motivated by descent. We grant even
complex steps. We do not assert a drawing rule for arbitrary degrees.

[Offset Gonality](Wall-Offset-Gonality.md) bounds the product of step
degrees. A product bound alone permits this construction. After ordering
the roots the construction really does factor into quadratic steps, by
taking square roots of ratios of evaluations. We test whether it can
factor over the original constants.

**Uniform test.** At the last step distinguish two outputs over the
same preceding data. They give a correspondence on the witness variety.
Can it change the underlying form? If yes at small degree, this leaves
a possible last step. If no, only signs can change, and the Galois
action rules out that step. The proof must control mixing between
different subsets of roots, including subsets differing in just one
letter. It must also handle fibres outside general linear position.
The [exact controls](scripts/WALL_offset_towers.py) test the subset
argument, the character labels, interpolation and the degree comparisons.
They neither assume nor test the existence of a missing root.

## 1. Statement for a tower with auxiliary data [proof-review]

Let $k\subset\mathbb C$ be a field, $D\ge7$, $f\in k[X]$ separable
of degree $D$ with group containing $A_D$, and $A=k[X]/f$. The slots
are the roots $\alpha_i$. We allow *any* fixed unit $a\in A^\times$.
Write $X_b=X_b^a$ for the variety in $\mathbb P(A)$ defined by
$$
 w^2=a Q(X)\bmod f,\qquad \deg Q\le b .
$$
Forms are homogenized to degree $b$. Over split constants, rescale
coordinates by $\sqrt{a(\alpha_i)}$ so that $w_i^2=Q(\alpha_i)$.
The map $\pi:[w]\mapsto[Q]$ is a geometric cover of $\mathbb P^b$
with group $V=\mathbb F_2^D/\langle\mathbf1\rangle$ of order $2^{D-1}$.
Indeed ratios of the evaluation linear forms have independent square
classes by valuations along their distinct hyperplanes. The quadrics
from the annihilator of the evaluation subspace give a smooth complete
intersection. At most $b$ coordinates vanish, and no relation of
support $\le b$ exists by Vandermonde. Finiteness over the form space
and the generic degree show geometric integrality. Write $C=X_1$.
By adjunction $K_{X_b}=\mathcal O(n)$ with $n=D-2b-2$.

Work with geometrically integral varieties over $k$. Consider
$$
 T=T_s\longrightarrow T_{s-1}\longrightarrow\cdots\longrightarrow
 T_0=\mathbb P^b,\qquad h:T\dashrightarrow X_b .
 \tag{1}
$$
All arrows can be dominant rational maps of finite degree. Set
$e=\deg h$ and let $d\ge2$ bound the step degrees in the chain.
The number $e$ counts the possible auxiliary records over a general
witness. It is **not** the product of the step degrees. We can replace
models by smooth projective models. All conclusions still hold with
any base $T_0$ admitting no dominant generically finite map to $X_b$.

**Theorem 1 (one parameter).** For $b=1$ define
$$
 N_w=\begin{cases}\binom Dw/2&2w=D,\\ \binom Dw&2w<D,\end{cases}
 \qquad
 W_D=\tfrac14\min_{0\le w\le D/2,\ (D-2w)^2\le D} N_w,\qquad
 L_D=\min(2^{D-4}, W_D).
$$
Then (1) requires
$$
                     e(d-1)\ \ge\ L_D.                    \tag{2}
$$
In particular $L_D$ grows on the order of $2^D/\sqrt D$. For $e=1$
the stronger result in the introduction holds. The only possible
proper positive-genus quotient over $k$ occurs in even degree and
is geometrically the double cover of the line branched at all the
slots, with map from $C$ of degree $2^{D-2}$.

**Theorem 2 (several parameters).** For $b\ge2$, $D\ge4b+1$, set
$$
 R_b=\max(3,\lfloor D/(2b)\rfloor),\quad j=D-2b-4,\quad
 M_b=1+j\min(j+1,R_b).
$$
Then (1) requires
$$
                      e(d-1)>M_b.                         \tag{3}
$$
In the direct case every nonbirational dominant generically finite
map over $k$ from $X_b$ has degree at least $2+n R_b$, regardless
of the target. This exceeds $D$ since $2+3n-D=2D-6b-4>0$.
For fixed $b$ the direct lower bound grows quadratically. A target
of positive geometric genus forces either birationality or an
intermediate double cover of the form space in even degree.

In particular the curve argument works on every $k$-line
$\langle Q_0,Q_1\rangle$ in the form plane. The values $Q_1(\alpha_i)$
are nonzero by irreducibility, and $\beta_i=Q_0(\alpha_i)/Q_1(\alpha_i)$
are all distinct. Equality on one pair would imply equality on all
pairs by 2-transitivity and thus proportionality. They have the same
permutation action. Using $\beta$ as generator identifies the inverse
image of the line with a twisted $C$ with multiplier $aQ_1$. This
includes real lines passing through the positive definite region.

### Why preserving the form suffices

Let $q:T\dashrightarrow Y$ be a step of degree $\delta<2^{D-2}$.
If $\pi h$ descends through $q$, so does $h$. In fact over
$\bar k(Y)$ the geometric Galois action on the generic sign torsor
is by translations in a subgroup $H\le V$. Normality in the arithmetic
Galois group makes $H$ stable under $A_D$ since $Y$ is geometrically
integral. A nonzero such subgroup contains every pair flip. Add a
vector with mixed entries to its translate under a 3-cycle on mixed
entries, then use transitivity on pairs. The pair flips span a subgroup
of order at least $2^{D-2}$. The orbit of $h$ has size at most
$\delta$, so $H=0$. Thus the rational map descends geometrically,
and then over $k$ by uniqueness. Equivalently, equality on the
geometric generic fibres is the separable field descent criterion.

If $h$ descends, replace $T$ by $Y$ and $e$ by $e/\delta$. The strict
smallness conditions in the proofs below persist. Iteration would
give a dominant map from $\mathbb P^b$ to $X_b$, impossible by pullback
of a nonzero holomorphic top form in characteristic zero. It suffices
to prove descent through **one** small step.

## 2. Different subsets give different simple factors [proof-review]

We need a statement for the actual slots, not just for general complex
branch points. For even $I\subseteq[D]$, $r=|I|\ge4$, put
$$
 H_I:\ y_I^2=\prod_{i\in I}(z-\alpha_i),\qquad J_I=J(H_I).
$$
Use smooth projective models. We claim that the $J_I$ are absolutely
simple with endomorphism ring $\mathbb Z$, and **no two distinct ones
are geometrically isogenous**. The overlap of the branch sets is the
issue here. A disjoint-splitting-fields theorem alone would not suffice.

**Simplicity.** For $r\ge6$ work over the fixed field of the setwise
stabilizer of $I$. Its action contains $A_r$. Apply
[Zarhin, Theorem 1.1](https://arxiv.org/pdf/1012.3731#page=1)
for the endomorphism ring and full symplectic Hodge group.

For $r=4$ the elliptic curve has no CM. Otherwise its $j$-invariant
belongs to a solvable extension of $\mathbb Q$ by the
[first main theorem of complex multiplication, Theorem 22.1](https://math.mit.edu/classes/18.783/2015/LectureNotes22.pdf#page=1)
(the class field is abelian over an imaginary quadratic field).
For a cross ratio $\lambda$ of the four slots,
$j=256(1-\lambda+\lambda^2)^3/(\lambda^2(1-\lambda)^2)$.
All conjugates over the $j$-field are among the six anharmonic
transforms, obtained by $1-\lambda$ and $1/\lambda$. Equivalently
this is the quotient by $S_3$ on the cross-ratio line. Even at a
special value the extension is solvable, since the six transforms
are already in the field and any automorphism is determined by the
image of $\lambda$ (the resulting group is a subquotient of $S_3$).
Thus $\lambda$ lies in a solvable extension of $k$. Inside the
splitting field it must be fixed by $A_D$. A 3-cycle fixing three
slots and moving the fourth changes the cross ratio, a contradiction.
This gives $\operatorname{End}J_I=\mathbb Z$ also for $r=4$.

**Separation.** Different sizes give different dimensions. Suppose
two distinct $r$-sets give isogenous Jacobians. This relation is
invariant under $A_D$. For an isogenous pair take a generator of
the infinite cyclic group $\operatorname{Hom}(J_I,J_J)$ over the
algebraic closure. Indeed composition with an inverse isogeny up to
an integer embeds this group in $\mathbb Z$. It suffices to work
over the algebraic closure of $k$, since homomorphisms of abelian
varieties do not change on extending algebraically closed fields.
The generator is well defined up to sign. On 2-torsion it gives a
**nonzero**, stabilizer-equivariant linear map. Zero would mean
factorization through $[2]$, contradicting primitivity. Galois fixing
the two sets can change the generator only by a sign.

The 2-torsion module on $I$ is
$$
 E_I=\{x\in\mathbb F_2^I:\sum x_i=0\}/\langle\mathbf1_I\rangle
$$
via even subsets of the branch points modulo complements
([Zarhin, §3](https://arxiv.org/pdf/math/9909052#page=4), moving one
branch point to infinity). It is irreducible for $A_r$, including
$r=4$, by the mixed 3-cycle argument in §1. For disjoint sets the
copy of $A_r$ on the first set alone is trivial on the second module,
so there can be no such map. This also covers complementary sets.

If $I,J$ intersect, one gets isogenous **neighbors**, sets differing
by one exchange. Indeed an element preserving $J$ can replace one
element of $I\cap J$ by an element of $J\setminus I$, preserving
the other elements of $I$ as a set. Adjust the parity by swapping
two letters in $I\setminus J$ if there are at least two. Otherwise
swap two of the $r-2\ge2$ untouched letters of $I\cap J$. Transitivity
of isogeny gives the claim. By $A_D$-symmetry all neighboring pairs
would now be isogenous.

For neighbors write $S=I\cap J$. Identify each $E$ with the even
subspace on the odd set $S$ by choosing the representative avoiding
the single unmatched letter. For $r\ge6$, $A_{r-1}$ on $S$ is
doubly transitive. For $r=4$ we have $S_3$ on $S$, using two unused
letters to adjust parity. The centralizer on the even subspace is
just the scalars. Indeed the full permutation module splits off
the constants, and its commuting matrices have constant diagonal
and constant off-diagonal. Extend any endomorphism of the even
subspace by zero on the constants. It follows that the nonzero
map above must be the identity in these identifications, precisely
the map induced by swapping the unmatched letters.

Take an $(r+1)$-set and omit in succession $i,j,l,i$ for three
distinct letters. Composing the three generator isogenies around
this triangle acts on the starting 2-torsion by the transposition
of $j,l$. This moves a pair containing $j$ but not $l$, even modulo
complements for $r=4$. But the composite must be an integer
endomorphism, and it acts invertibly modulo two. It must be the
identity there. This contradiction proves separation. $\square$

## 3. How a correspondence acts on top forms [proof-review]

Hereafter we may use complex coordinates. The geometric sign group
acts by characters $\chi_I(v)=(-1)^{\sum_{i\in I}v_i}$ for even
$I$. A **correspondence** below is a cycle in $X_b\times X_b$ of
dimension $b$ whose components dominate both factors. On top forms
it acts by pulling back from the second factor and tracing along
the first. At a general point $x$ this is a sum of pullbacks by local
inverse branches. A branch of multiplicity $l$ contributes $l$ times
its value, with the nonzero determinant of its differential. On
rational cohomology the action is a morphism of Hodge structures,
by the algebraic cycle class and push-pull. One can equally resolve
each component and use the two resulting maps of smooth varieties.

**Lemma 3.** Every complex correspondence as above acts by a scalar
on each sign character space of $H^0(X_b,K_{X_b})$. In particular
it commutes with all the sign changes. The scalar may depend on $I$.

For $b=1$, the nontrivial character spaces of $H^1(C,\mathbb Q)$
are copies of $H^1(H_I,\mathbb Q)$, by quotienting by $\ker\chi_I$.
Indeed the intermediate double cover branches just at $I$. The
trivial character and the pairs contribute zero. Thus the Jacobian
is isogenous to the product of the $J_I$, each once. Section 2 gives
the assertion.

For general $b$, use the finite surjection
$$
     \nu:C_{\rm split}^b\longrightarrow X_b,\qquad
     (v^{(1)},\ldots,v^{(b)})\longmapsto
     [\,\prod_{\ell=1}^b v_i^{(\ell)}\,]_{i=1}^D ,
$$
in rescaled coordinates. Here each copy uses the untwisted linear
evaluations. No base point is possible since $b<D$. The image covers
every form by factoring it into linear forms and choosing signs.
There are only finitely many choices above a fixed point. This extends
the product map of [Kummer §2](Wall-Offset-Kummer.md).

Conjugate the correspondence by $\nu^*$ and the left inverse
$\nu_*/\deg\nu$ on the image. This gives a rational Hodge endomorphism
of $H^b(C_{\rm split}^b)$ supported on the image. On holomorphic top
forms, pullbacks are invariant under sign changes with product one
and permutations of the factors. Thus only tensors with the same
$I$ in every position occur, and permutation of 1-forms contributes
the alternating sign. The relevant spaces are
$$
        \bigwedge^b W_I,\qquad W_I=H^{1,0}(H_I).
$$
Only $|I|\ge2b+2$ can contribute. The projections to the indicated
tensor factors and alternating powers are rational Hodge maps
(Künneth, sign projectors and permutations). The residual sign action
on one copy labels this summand by $\chi_I$.

For $b\ge2$ all contributing sets have size $\ge6$. For $I\ne J$
the Hodge group on the two factors is the product of the symplectic
groups by §2 and [Zarhin, Theorems 1.1 and 4.4](https://arxiv.org/pdf/1012.3731#page=9).
The hypotheses of 4.4 include property (D), supplied by Theorem 1.1.
Consequently a rational Hodge map between their tensor powers of
the same weight commutes with the two groups independently. On one
factor it commutes with its symplectic group. To see the needed
scalar statement directly, the complex symplectic group contains
$\mathrm{GL}(W_I)$ acting on $W_I$ and contragrediently on its
paired complementary Lagrangian $H^{0,1}$. The independent scalar
matrices rule out any cross term on holomorphic top forms. On
$\bigwedge^b W_I$ the diagonal matrices separate the wedge basis
and permutation matrices act transitively on it. Only scalars
commute with both. Restricting back to the pullback proves the lemma.
$\square$

**Coordinate rule.** Under adjunction a monomial $w^\beta$ of degree
$n=D-2b-2$ gives a top form of character
$I=[D]\setminus\{i:\beta_i\text{ odd}\}$. Indeed the projective volume
numerator in the complete-intersection residue contributes the
product of the signs, and the defining quadrics are invariant. This
also follows by differentiating in any smooth affine chart. The
total number of sign changes in the character is even. In particular,
for **every** monomial $F$ of degree $n-2$ all the $w_i^2F$ have
the same eigenvalue in Lemma 3.

## 4. The correspondence at the last step [proof-review]

For $q:T\dashrightarrow Y$ of degree $\delta$, work on a dense open
where $q$ is finite étale. Take ordered pairs of **different** points
in a fibre of $q$, apply $(h,h)$, and take the resulting effective
cycle $R$ with pushforward multiplicities and closures. Both projections
of every component are dominant and generically finite. The degree
over either factor is
$$
                         m=e(\delta-1).                    \tag{4}
$$
This includes any contribution landing on the diagonal. If every pair
$(x,y)$ here has $\pi(x)=\pi(y)$, then $\pi h$ is constant on a
general fibre of $q$. This is exactly what §1 requires.

### Curves with auxiliary data

Suppose $m<L_D$. The gonality of $C$ over the algebraic closure is
$G=2^{D-3}$ by [Offset Gonality §6.2](Wall-Offset-Gonality.md).
In particular any set of fewer than $G$ distinct points imposes
independent conditions on $H^0(C,K_C)$ by Riemann–Roch. A dependence
would give a nonconstant function with poles bounded by their sum.

For every $v\in V$, $R$ and $(v,v)R$ induce the same operator on
holomorphic differentials by Lemma 3. They are equal **as cycles**.
Indeed over a general $x$ there are at most $2m<G$ distinct second
points in their union. The evaluations are independent, and the
branch derivatives are nonzero. If branches coincide over a general
point, they are the same local graph and their derivatives are the
same. The equality of operators therefore implies equality of every
multiplicity. This step would fail for unrestricted degrees.

Retain only components with $\pi(x)\ne\pi(y)$ generically, writing
$R'$ for their sum of bidegree $(m',m')$. This cycle is symmetric,
defined over $k$, and invariant under simultaneous signs. Consider
$$
 \mu:C\times C\longrightarrow S_f,\qquad
                 (x,y)\longmapsto [xy/a]
$$
in the original algebra coordinates. In split rescaled coordinates
this is just the product. By [Kummer §2](Wall-Offset-Kummer.md)
it is finite with $\mu^*\mathcal O(1)=\mathcal O(1,1)$.
The cycle $\Gamma=\mu_*R'/|V|$ is integral in the sense of **integer
multiplicities**. Over a general point of each image component the
weighted preimages occur in free $V$-orbits, since both projections
of the source components are dominant. This also accounts for the
possibility that an individual component has a proper stabilizer.
There is no line component, since the two linear factors are distinct.
Its degree is
$$
                 \deg\Gamma=\frac{2m'\,2^{D-2}}{2^{D-1}}=m'.
$$

Recall the weight bound [Kummer §4](Wall-Offset-Kummer.md) for a
nonzero such divisor. The sign lines have nonnegative intersections
$u_w$ with it, constant on weight orbits by Galois symmetry.
The pair relation and the sum of the lines give
$$
    \sum_w N_w((D-2w)^2-D)u_w=0,\qquad
    \sum_w N_wu_w=4\deg\Gamma .
$$
These identities use only the split surface and the permutation
action on its lines. Alternatively the first follows by applying
the character projectors in $H^2$ to a line. The pair character is
absent in the invariants on $C\times C$ under simultaneous signs and
swap, since the double cover branched at two slots has genus zero.
Sum over all pairs. The second follows from the reduced preimage
of the discriminant conic. Thus $\deg\Gamma\ge W_D$ if $R'\ne0$,
contradicting $m'\le m<L_D$. Stirling's estimate on the indicated
window gives the stated growth rate.

We have proved equality of the underlying forms. As $\delta\le m+1
\le2^{D-4}$, §1 proves descent. This proves (2).

### All direct maps from the curve

Let $p:C\to B$ be a map of smooth projective curves over $k$.
If $g(B)=0$, the geometric gonality bound applies. Otherwise
$p^*p_*/\deg p$ acting on top forms is a projector with image
$p^*H^0(B,K_B)$. By Lemma 3 this is a sum of whole character
spaces. Because $p$ is defined over $k$, the characters present
come in whole $A_D$-orbits. This last statement uses the algebraic
action on differentials. The sign automorphisms are permuted by
Galois even for a twist.

If some $4\le r<D$ occurs then for every $r$-set $I$ the pullback
of $dz/y_I$ from $H_I$ occurs. For $I,J$ differing by an exchange,
ratios give $w_i/w_j$ up to constants in the split coordinates, by
cancelling the $r-1$ common square roots. More explicitly one may use
$y_I=\prod_{i\in I}w_i$ after the common normalization $w_i^2=z-\alpha_i$
on a quadratic extension. The even products, and the ratios, descend.
These ratios generate the function field over split constants, so
$p$ is birational.

The only remaining possibility is the full set when $D$ is even.
The pullback space is then precisely the top forms of the full
double cover $H_{[D]}$. It contains $dz/y$ and $z\,dz/y$, so $z$
belongs to the function field of $B$ over split constants. This
intermediate field of the $V$-cover contains the quadratic field
of the full character, because its fixing subgroup acts trivially
on the pulled-back differentials. The two curves have the same
genus $D/2-1\ge2$, so the intermediate field is just that quadratic
field by Riemann–Hurwitz. This completes Theorem 1. $\square$

## 5. The whole surface and higher-dimensional witnesses [proof-review]

**Independence on a generic fibre.** Let $E/F$ be a finite extension
of complex function fields generated by the coordinate ratios of a
point $y$ of $X_b$ with simple form. Normalize one coordinate to 1.
Suppose that for $l\ge1$ the degree-$l$ monomials in $y$ do not span
$E$ over $F$. Then
$$
                    [E:F]\ \ge\ 2+l\min(l+1,R_b).            \tag{4a}
$$

First, a linear space of dimension $<R_b$ cuts out only isolated
points in the simple-form open. For $\lfloor D/(2b)\rfloor\ge3$
this is [Offset Gonality, Lemma 4](Wall-Offset-Gonality.md).
For the other case we only need to rule out curves in a plane.
By the **unrounded** genus inequality (1) there, the normalization
of any curve through this open has
$g-1\ge (D-4b)\deg(\text{curve})/(2b)>0$. The resultant proof of
that inequality does not require its floor to be positive. A plane
contained in $X_b$ and meeting the open would give a line through the
open. Otherwise some defining quadric cuts a nonzero equation in the
plane, so each curve in the section has degree at most two. Either
case contradicts the inequality. All these arguments work over
algebraically closed extensions and after rescaling a twist.

For completeness apply the field argument of Offset Gonality §3.
Let $V_0$ be the $F$-span of the normalized coordinates, containing
1, and $H$ the stabilizer field of $V_0^l$ under multiplication.
Put $W=HV_0$, $r=\dim_H W-1$. Then $W^l=V_0^l\ne E$ and every
$W^i$, $1\le i\le l$, has stabilizer $H$ (multiply by $W^{l-i}$).
The [linear Kneser theorem, Theorem 2](https://arxiv.org/pdf/1510.01354#page=2)
over $H$ gives $[E:H]\ge1+\dim_H W^l\ge 2+lr$. The hypotheses
hold since these are finite separable extensions. After splitting
over $H$, the embeddings give distinct points spanning a projective
$r$-space. If $r<R_b$ and $r\le l$, all are isolated there.
[Offset Gonality, Lemma 3](Wall-Offset-Gonality.md) interpolates
on them in degree $r$, also in degree $l$, even with nonreduced
isolated intersections. By the split evaluation rank this would
give $W^l=E$. Hence $r\ge\min(l+1,R_b)$, proving (4a).

**Auxiliary data.** In (4) suppose $m\le M_b$. Work with a single
geometric component of the correspondence, of degree $m'\le m$
over its first factor. At the generic first point $x$ the second
point $y$ generates the whole field of the component over the first
field since it is a subvariety of the product. In particular (4a)
with $l=j=n-2$ implies independence of the evaluations of degree-$j$
forms on the $m'$ second points over a general first point. The form
is simple there by dominance of the second projection. Working
component by component is important for the field argument.

By the coordinate rule in §3 the operator of this component applied
to the canonical form represented by
$$
              (x_l^2 w_i^2-x_i^2 w_l^2) F(w)               \tag{5}
$$
vanishes at $x$, for every monomial $F$ of degree $j$ and every
$i,l$. Indeed both terms have the same eigenvalue and their
difference vanishes at $x$. The coefficients involving $x$ here
are scalars fixed **before** applying the operator. Extend by
linearity to arbitrary $F$, even though different monomials can
have different eigenvalues.

Evaluating by local branches gives
$$
    0=\sum_y c_y (x_l^2 y_i^2-x_i^2 y_l^2) F(y)
$$
with nonzero $c_y$ from local Jacobians and the chosen trivializations.
Interpolate one $y$ at a time. All minors of the squared vectors
vanish, so $\pi(x)=\pi(y)$ without assumptions on common factors.
Thus each component is a graph of a sign change, since the relative
sign is unique and locally constant on the open torsor. The sign
descent of §1 applies to the entire step since
$\delta\le M_b+1\le D^2+2<2^{D-2}$ for $D\ge9$. This proves (3).

**Direct maps.** For $p:X_b\dashrightarrow B$ dominant generically
finite of degree $\delta$, take $B$ smooth projective. Pullback and
trace on holomorphic top forms are defined by a resolution of the
graph. A birational modification of a smooth projective variety
preserves the space of top forms. On the finite étale open one
simply sums over the sheets for trace. The correspondence operator
$p^*p_*/\delta$ is the projector onto the pulled-back top forms of
$B$, so Lemma 3 applies, also directly by the full fibre product
on the étale open.

If $p_g(B)=0$, the trace annihilates all canonical forms of $X_b$.
Their evaluations on a general fibre are therefore dependent, with
all coefficients nonzero in local frames. Apply (4a) to
$\mathbb C(X_b)/\mathbb C(B)$ with $l=n$ using the degree-$n$
monomials. As $n\ge R_b$ in our range this gives $\delta\ge 2+nR_b$.
This part does not require the group assumption.

If $p_g(B)>0$, the projector image consists of whole character
spaces in whole $A_D$-orbits as in §4. Suppose a character with
$|I|=r<D$ occurs. Its complement has size $s=D-r$ with
$1\le s\le n$, $s\equiv n\bmod 2$. For any $i\ne l$, choose a
set of $s-1$ letters avoiding them. Multiply the corresponding
squarefree monomial by a fixed even power of one coordinate to
reach degree $n-1$. Multiplying in turn by $w_i$ and $w_l$ gives
two canonical forms in the selected orbit. Their ratio recovers
$w_i/w_l$ in the pulled-back field. This forces birationality.

Only the full character remains, possible for even $D$. Here
$n\ge2$ is even. The ratios of $w_i^2w_1^{n-2}$ to $w_1^n$ show that
the whole form field $\mathbb C(\mathbb P^b)$ lies in the pulled-back
field. Its fixing subgroup in $V$ is Galois-stable since both maps
are over $k$. A nontrivial subgroup of this kind contains all pair
flips and is contained in the kernel of the full character by its
action on the nonzero pulled-back forms. So it is exactly the even
signs, of order $2^{D-2}>2+nR_b$. The image is then birational over
split constants to the intermediate double cover. This completes
Theorem 2. $\square$

## 6. Varying the input instead of the cut [proof-review]

There is a consequence even when the recipe supplies **one** witness
per input and no free cut parameter. Measure the degree of a relation
in the input coefficients, allowing arbitrarily high degree in the
shift variable.

**Theorem 3.** Let $D\ge8$ and $K=k_0(c_1,\ldots,c_D)$ for independent
coefficients of a monic polynomial $f$ of degree $D$ over a countable
subfield $k_0$ of $\mathbb C$, so all function fields used as constant
fields in Theorem 1 embed in $\mathbb C$. This includes
$k_0=\overline{\mathbb Q}$.
Let $E/K$ be the top of a finite tower of steps of degree $\le d<D$,
$d\ge2$. Suppose a finite linear shift $z$ and its projective square
witness in $E[X]/f$ are defined over $E$. For any nonzero polynomial
relation
$$
        G(c_1,\ldots,c_D,z)=0,\qquad G\in k_0[c_1,\ldots,c_D,Z],
$$
write $H=\deg_c G$ for total degree in the coefficients alone and
$r=[E:K(z)]$. Then
$$
               rH(d-1)\ \ge\ 2^{D-2}L_{D-1}.                \tag{6}
$$
For **any tower of quadratic steps** one has the stronger
$$
                         H\ge 2^{D-2}L_{D-1}.              \tag{7}
$$
This is of order $4^D/\sqrt D$. Compare the lower bound $2^{D-4}$
on the extension degree in [Offset Gonality §6.2](Wall-Offset-Gonality.md).
The two bounds measure different things. In (7) there is no cap
on the number of quadratic steps or on $\deg_Z G$.

**Proof.** Let $N$ be the splitting field of the generic polynomial
and $B$ the normal closure of $E/K$. Its group has no $A_D$ section
by [Loop3, Lemma S](Wall-Loop3.md), since each step group embeds
in $S_d$. Thus $\operatorname{Gal}(NB/B)$ contains $A_D$.
The shift cannot be constant. After adjoining algebraically closed
constants, for fixed finite $z$ the ratios
$(\alpha_i-z)/(\alpha_D-z)$ are independent modulo squares over
the ordered rational function field by valuation along
$\alpha_i=z$. The corresponding field of square roots over that
field is contained in the compositum with the normal tower if
the witness exists. Here one needs more than the size of this
multiquadratic field. The subgroup acting by $A_D$ on the ordered
roots and trivially on the normal tower commutes with the kernel
over the ordered field, by restriction to the two fields. It would
therefore act trivially by conjugation on the projective translation
group $V$ of that multiquadratic extension. In fact it permutes its
signs faithfully. This contradiction also works after extending the
original constants, since the generic coefficients remain independent
and the tower degrees can only drop.

Choose one root $t$ so that $z$ is nonconstant upon varying $t$
while fixing the others. Such a root exists by the independent
derivations in [Offset Gonality §6](Wall-Offset-Gonality.md).
Write $f=(X-t)g$ and let $k$ be the field of the coefficients
of $g$ over $k_0$. Thus $K(t)=k(t)$ and $g$ is a generic polynomial
of degree $D-1$. Put $k'$ equal to the relative algebraic closure
of $k$ in $E(t)$. The crucial point is that $g$ still has group
containing $A_{D-1}$ over $k'$, **even if $d=D-1$**. Indeed
$\operatorname{Gal}(NB/B)$ contains the alternating group fixing
$t$, which fixes $E(t)$ and hence $k'$ pointwise, while inducing
all even permutations of the other roots. This avoids making a
new small-step assumption in degree $D-1$.

Extend each tower field by $k'(t)$. The resulting tower from $k'(t)$
to $E(t)$ gives geometrically integral curves since $k'$ is relatively
algebraically closed at the top, and its steps still have degrees
$\le d$. Delete slot $t$ by reducing the witness modulo $g$.
This gives a nonconstant map $h$ from the top curve to $C_g$ over
$k'$, with parameter $z$. Consequently
$$
          [E(t):k'(z)]=2^{D-2}\deg h .
$$
By Theorem 1, $(d-1)\deg h\ge L_{D-1}$. On the other hand
the coefficients of $(X-t)g$ are affine in $t$. The substituted
$G$ is nonzero in $k[t,Z]$ by independence of the original
coefficients. It remains a nonzero polynomial in the variable
representing $t$ after $Z$ is replaced by $z$ since $z$ is
transcendental over $k'$. Hence $[k'(t,z):k'(z)]\le H$, and
$[E(t):k'(t,z)]\le r$ by base change. This proves (6).

Finally, the projective witness is defined over $K(z)$ itself.
Over $B$ the algebra $B[X]/f$ is a field with no quadratic
intermediate field over $B$, by primitivity of the action. Two
projective witnesses over $B$ at the same $z$ have quotient with
square in $B$, so their quotient is in $B$. Uniqueness descends
the point to $K(z)$ by Galois invariance. In a quadratic tower the
normal closure has 2-group Galois group. A subgroup of a finite
2-group can be enlarged to the whole group in steps of index two
by the normalizer condition. Thus $K(z)$ itself admits a quadratic
tower from $K$ and we can use (6) with $r=1$, $d=2$. This proves
(7). $\square$

**Scope.** A fixed finite menu of quadratic-tower recipes obeying a
strictly smaller bound in (7) cannot cover a Zariski dense set of
totally real symmetric rational inputs. More precisely one needs
a relation of the specified coefficient degree for the output
shift on each branch. Encode the steps, relations, nonzero leading
coefficients, denominators and verification in the quotient algebra
as locally closed conditions. A dense set of successes would give
a dominant component for one of finitely many branches and hence a
generic witness, contrary to (7). The actual input class is dense
by the CRT and real approximation argument of Offset Gonality §6.
This does not control a different recipe at each specialization.
There is no bound here on heights of rational constants, and high
coefficient degree is quite possible using only field operations.

## 7. Galois steps and radicals of arbitrary orders [proof-review]

A Galois step needs **no degree bound at all**. In (1), allow each
step to be either of degree $\le d$ as before, or Galois as an
extension of function fields over $k$, of any degree. Both (2)
and (3) still hold, with $d=2$ if all steps are Galois. Thus a
direct tower cannot end with any nontrivial Galois step under the
hypotheses of Theorems 1 or 2. This includes radical adjunctions
of arbitrary orders after adding the needed roots of unity. These
constant extensions are abelian and preserve the alternating group.

Indeed for **one** deck transformation $\sigma$ defined over $k$
push forward $T$ by $(h,h\circ\sigma)$ to obtain a correspondence
of degree $e$ over each factor. The proofs of §§4–5 apply with
$m=e$. In §4 the image is irreducible, so the part with distinct
forms is either empty or the whole cycle and has equal degrees
over both factors. Symmetry under swap is unnecessary. If $e<L_D$
on the curve, or $e\le M_b$ in higher dimension, we conclude
$\pi h=\pi h\sigma$. On the open sign torsor the two outputs differ
by a single $v\in V$, constant by geometric integrality. Both maps
are defined over $k$, so $v$ is fixed by $A_D$. No nonzero sign is
fixed, by the mixed 3-cycle argument. Thus $h=h\sigma$. Repeat for
all deck transformations and descend through the Galois step.
Geometric Galoisness *alone* does not suffice. In particular the
sign cover itself has its deck transformations permuted by Galois.

**Generic consequence.** In Theorem 3 allow steps of degree $\le d<D$
interleaved with Galois steps of any degree whose groups have no
$A_D$ section. Formula (6) holds unchanged. Indeed the normal closure
still has no $A_D$ section by Loop3, and a Galois step stays Galois on
base change. In particular a tower adjoining radicals of arbitrary
orders over $\overline{\mathbb Q}(c_1,\ldots,c_D)$ satisfies
$rH\ge 2^{D-2}L_{D-1}$.

Formula (7) itself holds whenever the shift has **nilpotent normal
closure** over $K$ and the witness is available in a tower as in
the preceding paragraph. In fact it descends to $K(z)$ as in §6,
and every subgroup of a finite nilpotent group is subnormal.
For completeness, each proper subgroup is properly contained in
its normalizer. Use the first term of the upper central series
not contained in the subgroup. Its commutators with the subgroup
lie in the preceding term. Iterating the normalizer produces a chain
of normal inclusions, hence a tower of Galois steps for $K(z)$.
Their groups are nilpotent as well. Apply (6) with $r=1$ and $d=2$.
This covers any single prime $p$ in place of 2 for towers of
$p$-th radicals with roots of unity. General solvable groups need
not have the subgroup property used here.

## 8. A test for nonlinear curves in the form surface [proof-review]

Let $\Gamma\subset S_f$ be a geometrically integral curve over $k$
meeting the simple-form open, of hyperplane degree $a_\Gamma$. Let
$T$ in (1) now be a curve mapping to $\Gamma$ with degree $e_0$,
with a tower down to the line of the kind allowed in §7. Use an
ordered pair of roots $z,z'$ of the form at the generic point of
$T$. Assume both are nonconstant. A constant one would put the
forms on a line after at most a quadratic constant extension.

Normalize the ordered cover, taking a geometric component $U$.
It is defined over an extension of constants of degree at most two,
which preserves the alternating group. Base change the tower to
those constants. The map $U\to T$ has degree $s\le2$. On $U$ consider
the sign torsor of lifts of $z$ to $C$, after algebraically closing
**only the constants**. Its geometric Galois image in $V$ is either
zero or of order at least $2^{D-2}$ by the argument in §1. These
alternatives are the same for $z'$ since the product already has
a square witness.

**Corollary 4.** In the zero-image case one necessarily has
$$
             e_0 a_\Gamma(d-1)\ \ge\ 2^{D-2} L_D .           \tag{8}
$$
In particular for a direct tower of radical steps on $\Gamma$,
this is a lower bound of order $4^D/\sqrt D$ on its degree.
It is enough to test whether the ratios
$(z-\alpha_i)/(z-\alpha_D)$ are squares in $\bar k(U)$.
Even divisors alone need not give squares.

**Proof.** Each root then lifts over split constants. The lift need
not be rational over the field of definition of $U$. For a chosen
lift, Galois conjugation changes the map by a constant sign in $V$,
uniquely since $z$ varies. These signs satisfy the cocycle identity
by composition. Twisting the descent action on $C$ by their inverses
makes the map descend. This is ordinary finite Galois descent of a
projective curve with a map, since the signs and lifts use only a
finite extension of constants.

For clarity, (2) and its §7 extension hold for this sign twist even
if we do not choose an algebra representative $a$. The geometric
curve and character spaces are unchanged. The conjugation action on
$V$ is unchanged since $V$ is abelian. The product map from two
copies of the twisted curve still lands in the original $S_f$ over
the base, because the two twisting signs cancel. These are all the
descent properties used in the proof. Apply the argument separately
to either root.

The map $(z,z')$ followed by multiplication of the linear factors
pulls back $\mathcal O_{\mathbb P^2}(1)$ from the form plane via
$\mathcal O(1,1)$. On $S_f$ the same bundle pulls back to
$\mathcal O(2)$. Hence
$$
                 \deg z+\deg z'=2s e_0 a_\Gamma .
$$
For the smaller degree root, the lift $h:U\to C^{\rm twist}$ has
degree at most $s e_0 a_\Gamma/2^{D-1}$. Prepend $U\to T$ to the
tower and apply (2) with §7. Since $s\le2$ this proves (8). $\square$

Thus below (8) a tower on a nonlinear form curve would require
**large geometric monodromy** for the individual lift. This is a
different issue from the size of its field of constants. A cover
that orders the two roots does not by itself remove this monodromy.

**Why the other case matters.** For a general hyperplane section
$\Gamma$ of $S_f$, take $T$ to be its normalization. The inverse
image in $C\times C$ is a smooth connected curve. Indeed the pulled
back hyperplane system is base point free, hence a general member is
smooth by Bertini in characteristic zero. It is connected since it
is ample, or directly since $H^1(\mathcal O(-1,-1))=0$ by Künneth.
Over a general point of $\Gamma$ this cover has $2|V|$ sheets, two
orders and then all simultaneous signs. The ordered curve is the
quotient by the diagonal $V$, and the lift of the first root has
the full geometric group $V$. Thus the lift condition genuinely
fails on a natural family over the original field. This example
makes no assertion of a small-step tower on that family.

## 9. Verification and remaining construction

[WALL_offset_towers.py](scripts/WALL_offset_towers.py) [exact] uses
only the Python standard library. With assertions enabled it checks

* the mod-two centralizer equations and triangle on all pair classes
  for even $4\le r\le22$, and the parity correction for every possible
  nonempty proper overlap at those sizes. Using only $A_3$ gives
  centralizer dimension **two**, explaining why §2 uses two spare
  letters in the elliptic case.
* the canonical Hilbert function from the quadrics against both the
  character count by exponent parity and the exterior-power count,
  for $7\le D\le48$ and every $b\ge1$ with $n\ge0$.
* interpolation at the threshold $M_2=19$ for $D=14$ with two simple
  forms **sharing a root**. Eight points lie in a projective 3-space.
  Degree-six evaluation has rank 19. A single minor from (5) gives
  rank eleven, leaving exactly the eight points over the same form
  undetected, as it should.
* the integer windows through $D=160$, the initial direct bounds
  $11,14,17,20$ for $D=9,10,11,12$ at $b=2$, the complementary
  characters in the ratio test, coefficient substitution in (6) by finite
  differences, and the two parity ranks of the sign subgroup.

[Offset Gonality](scripts/WALL_offset_gonality.py) and
[Moving Line](scripts/WALL_moving_line.py) [exact] also passed on
rerun. These tests check proof steps. They do not certify the
Hodge-theoretic argument or the theorems, which await independent
review.

**What is left.** The linear-shift construction would need a genuine
auxiliary cover if it used the small steps of (1). For example, in
an all-radical construction with a varying shift over solvable
constants, the map to the witness curve must have degree at least
$L_D$. A proposed construction can be rejected by checking the
degree **over the witness**, even when its degree over the free
parameter is enormous. An unbounded auxiliary cover, a nonlinear
curve of quadratic forms with a tower on it, or an isolated arithmetic
choice can escape these arguments. In particular they do not give
a bound on the number of solvable points of an individual $C_f$.

One concrete remaining test is a nonlinear curve on $S_f$ for which
the two roots of its generic form vary together. Passing to their
ordered pair gives a cover of degree at most two. To inherit the
curve obstruction one would still need to lift one of the roots
to a fixed twist of $C_f$ over that cover. The product being a square
does not give this lift. This is the precise missing step in extending
the line argument to such curves. No polynomial endpoint or new
drawing primitive is claimed.
