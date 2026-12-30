# Only finitely many elliptic multiples give a further small shift

2026-12-27 UTC · Codex · full $P$ route · [proof-review]

**Result.** Fix the field and the two shifts from
[Elliptic Shifts §§1–2](Wall-Elliptic-Shifts.md). Among the
dense sequence obtained there by doubling multiples of the
rank-gain point, **only finitely many** indices admit even one
further projective shift of joint degree $<2^{n-6}$. The shift,
its field, and the square witness may all vary with the index.
In particular this applies to the proposed degree $n-5$ at
every $n\ge9$. At the two Legendre inputs of degree eleven
it excludes infinite success even for degree **31**.

More generally the successful elliptic points over the input
field occupy only finitely many classes modulo rational elliptic
translations. This includes unbounded searches over the whole
Mordell–Weil group. It does not bound the number of successes
within a single class. The arithmetic conclusion uses an external
result specified in §4. The geometric theorems in §§1–3 are
independent of it and of BSD.

**Further result (§6).** For $8k\le n$ even the diagonal
exception disappears. In particular at **every** $n\ge9$
only finitely many $U$ admit a third rational shift, allowing
that shift and the projective factor to vary.

## 0. Mechanism and relevance test

The question is whether more Mordell–Weil points, for example
from the new rank theorems for Artin twists, can supply the
remaining shifts in the [offset induction](Wall-Ampleness-Ladder.md)
with fixed initial data. A positive outcome would identify
a family escaping the fixed-helper exclusions of
[Joint Variety](Wall-Joint-Variety.md). The negative test is
uniform in the field, degree, rank and helper fields. Freeze all
but one independent elliptic coordinate. A moving next shift
would then give a small divisor on a **fixed** high-gonality
curve. Check whether this rules out even exceptional abelian
families moving in the nonconstant part of the permutation
representation. The arithmetic test is whether an infinite
sequence of isolated successes can avoid this obstruction by
moving only along the diagonal in the fibres of an Iitaka map.
If diagonal motion survives, mere non-density in the incidence
space would not decide the proposed search. No numerical heuristic
or specialization census enters the proof.

### Precise formulation

Let $K/F$ be an extension of number fields of degree $n\ge9$
whose normal closure acts on the embeddings by a group
containing $A_n$. Fix $a,b\in F^\times$, $a\ne b$, and the curve
\[
                 E:\quad Z^2=Y(Y+a)(Y+b).
\]
For $U=(Y,Z)\in E(K)$ require $F[Y]=K$. Say that $U$ succeeds
if for some extension $J/F$ of degree $1\le k<2^{n-6}$ we have
\[
   t\in J\setminus\{0,a,b\},\quad c\in J^\times,\qquad
   W\in (K\otimes_F J)^\times,\qquad W^2=c(Y+t).              \tag{1}
\]
Here $Y$ and $t$ are included through their respective factors.
If $K,J$ are linearly disjoint this is the usual test in $KJ$.
There is no sign condition.

**Theorem A [proof-review, external input in §4].**
The images of all successful $U$ in $E(K)/E(F)$ form a finite set.
In particular on $U_0+[j]V$ with $V$ of infinite order modulo
$E(F)$ only finitely many integers $j$ succeed. This applies
also to the stronger requirement of having all three initial
squares $Y,Y+a,Y+b$ in $K$. Their square roots give $Z$.

**Theorem B [proof-review].** Over algebraically closed constants
of characteristic zero, fix $a,b$ as above. On the open part of
$E^n$ where the $Y_i$ are finite and distinct, form the family
of projective witness curves of §1. Its relative $k$th symmetric
power is of general type for $1\le k<2^{n-5}$. The assertion
concerns a smooth projective model. In particular this covers
$k=n-5$ with **fixed** first shifts and moving, unordered
helpers. No deduction about general type for the total space
with varying cross-ratio is needed.

## 1. A fixed curve and its small symmetric powers [proof-review]

For $l\ge4$ distinct constants $y_i$ set
\[
 C_y=\{[w_1:\cdots:w_l]:(w_i^2)_i\in
                 \langle(1)_i,(y_i)_i\rangle\}.
\]
This is the projective curve of [Joint Witness §3](Wall-Joint-Witness.md).
The line parameter is $t$ where $w_i^2\propto y_i+t$. The
curve is smooth since at most one coordinate can vanish, and
no relation on the squared coordinates is supported there.
The ratios $(y_i+t)/(y_1+t)$ for $i>1$ are independent
modulo squares by their simple zeros. Hence the curve is
connected with covering degree $2^{l-1}$ and deck transformations
given by the independent sign changes modulo common sign.

Every map to a line has degree at least $2^{l-3}$. If changed
by one sign flip, it agrees with its translate on the $2^{l-2}$
fixed points of that flip. The coincidence divisor has degree
twice the map degree. If invariant under every flip it factors
through the parameter line.

For $2k<2^{l-3}$ the following are consequences.

1. The Abel map on $\operatorname{Sym}^k C_y$ is injective on
   geometric points. Any two distinct linearly equivalent
   effective divisors of degree at most $2k$ would give a pencil.
2. No positive-dimensional translate of an abelian subvariety
   lies in its Abel image. If it did, take classes $z+u,z-u$
   on that translate. The sum of their effective representatives
   is always the same divisor of degree $2k$, which has only
   finitely many subdivisors.
3. Every rational map from an abelian variety to this symmetric
   power is constant. Indeed its composite into the translated
   Jacobian extends and is a translated homomorphism. Moreover
   every positive-dimensional subvariety of the symmetric
   power is of general type. On a smooth model its map to the
   Jacobian is generically finite onto its image, so pulling
   back top wedges of invariant differentials gives nonnegative
   Kodaira dimension. If it were not of general type a general
   Iitaka fibre of positive dimension would have Kodaira
   dimension zero. By Kawamata its Albanese map is surjective,
   so its image in the Jacobian would be a positive-dimensional
   abelian translate, contradicting 2.

Here and below we use the Iitaka fibration and Kawamata's
theorem as in [Hacon–Popa–Schnell, §5](https://arxiv.org/pdf/1611.08768#page=7).
Kodaira dimensions and general fibres are taken on smooth
projective models. All the geometric arguments can be made
over $\mathbb C$ after spreading out the data.

## 2. Freezing the coordinates [proof-review]

Let $B$ be an abelian variety mapping rationally to the relative
symmetric power in Theorem B. Write $U_i:B\to E$ for the component
maps, which are translations of homomorphisms. Put $r=\dim
\operatorname{im}(U_1,\ldots,U_n)$. Suppose the generic divisor
avoids the missing parameters $0,a,b,\infty$ and the branch
points $-Y_i$. We claim
\[
             r\ge5\qquad\Longrightarrow\qquad
                         2k\ge 2^{r-4}.                       \tag{2}
\]

Select $r$ coordinates giving a surjection to $E^r$ by taking
independent differentials. Suppose $2k<2^{r-4}$. Freeze
$r-1$ of those coordinates at general values. On a component
of the fibre, a translate of an abelian subvariety, project
each witness onto the $r-1$ frozen coordinates. It gives an
effective divisor of degree $k$ on the fixed $C_y$ with
$l=r-1$. This map is constant by §1. In particular the
unordered list of shift parameters is constant on this
component, since two of the squared coordinates recover $t$.
Do this omitting each selected coordinate in turn. The tangent
spaces of the connected kernels of these projections span
the Lie algebra of $B$ by surjectivity onto $E^r$.
All elementary symmetric functions of the parameters therefore
have zero differential and are constant.

For any one constant parameter $t$ occurring, the $r-1$ ratios
$(Y_i+t)/(Y_1+t)$ on the selected coordinates are independent
modulo squares in the function field of $B$. Indeed $Y=-t$
on $E$ has two distinct simple points, and the surjective
map to $E^r$ is smooth. A component over one such point in
coordinate $i>1$ occurs simply and is not contained in any
other coordinate divisor. Thus any single geometric witness
at this parameter has orbit size at least $2^{r-1}$. Its
orbit belongs to the effective divisor of degree $k$ over
the function field, a contradiction. This proves (2), allowing
arbitrary algebraic dependencies between the helper points.

## 3. Where the Kodaira-dimension-zero fibres can move [proof-review]

Write $A=\operatorname{Res}_{K/F} E$ for the restriction of
scalars in the arithmetic case and $A=E^n$ in the split case.
In the arithmetic case use the twist of the relative symmetric
power permuting the coordinates by the embeddings of $K$.
Concretely the projective spaces are those of the vector
space $K$, and the two vectors spanning the space of squares
are $1,Y$. Work on the open locus of §2.

Let $Z$ be a geometrically integral subvariety of this open
incidence space. Let $X$ be a smooth projective model resolving
the projection to $A$. Then $\kappa(X)\ge0$. In fact the Stein
base of this projection has maximal Albanese dimension since it
is generically finite over a subvariety of $A$. Its Kodaira
dimension is nonnegative by invariant differentials. General
connected fibres are birational to subvarieties of the symmetric
powers of §1 with $l=n$, hence are points or of general type.
Apply [Hacon–Popa–Schnell, Theorem 1.1](https://arxiv.org/pdf/1611.08768#page=2)
after resolving the Stein base and the induced fibration.

If $X$ is not of general type let $H$ be a general connected
Iitaka fibre. It has positive dimension and $\kappa(H)=0$.
Repeat the same projection argument on $H$. Its general fibre
over its Stein base must be a point by subadditivity and §1.
Here the image is in an ordinary symmetric power over a
general point of the image of $H$, which still meets the open
locus. The resolution is an isomorphism on a dense open of
$Z$, so a positive-dimensional general fibre cannot disappear
under the map back to that incidence space.

Thus $H$ has maximal Albanese dimension and is birational to
its Albanese by Kawamata. Its image in $A$ is a translate of
an abelian subvariety $B$ of dimension $\dim H>0$. Its direction
$B$ is fixed for general $H$. For instance, on an open smooth
part of the Iitaka fibration take the image of the relative
differential translated to the origin of $A$. On the full-rank
locus this is an algebraic map to a Grassmannian. It takes only
countably many values on very general fibres since abelian
subvarieties over $\mathbb C$ are determined by rational
homology subspaces. A nonconstant such map would have a general
value outside that countable set. The fixed direction is intrinsic
by the pluricanonical construction, hence stable under all
symmetries of $Z$ acting compatibly on $A$. When $Z$ is
defined over $F$ it descends to $F$ by the same argument.

**Split full incidence.** The family is geometrically integral
by its smooth integral fibres and base. Permutations and
independent negations on $E^n$ preserve it since $Y$ is unchanged
by negation. Their only nonzero invariant tangent subspace is
the full space, by subtracting a sign change and permuting.
Thus $r=n$ in (2), contradicting $k<2^{n-5}$. This proves B.

**Arithmetic subvarieties.** Suppose $Z$ is defined over $F$.
The direction, if present, is the diagonal $\Delta E$ when
$k<2^{n-6}$. Indeed if $B$ is not diagonal then $\dim B\ge n-1$.
To see this take the tangent space after splitting. The subspace
is defined over the endomorphism field of $E$, since an abelian
subvariety of $E^n$ is the image of a rational idempotent
in $M_n(\operatorname{End}^0 E)$ by complete reducibility.
The endomorphisms in characteristic zero are defined over at
most a quadratic extension, since their action on invariant
differentials embeds their algebra into the constants and
the algebra is $\mathbb Q$ or imaginary quadratic. Over that
extension the permutation image still contains $A_n$. Its
sum-zero representation is absolutely irreducible, for example
by the two orbits on ordered pairs. Thus every invariant
subspace outside the diagonal has dimension at least $n-1$.
This contradicts (2). Consequently in the non-general-type case
the general $H$ is a genus-one curve mapping isogenously up to
translation onto a diagonal coset.

## 4. Arithmetic and the diagonal [proof-review]

We invoke only non-density of rational points on smooth projective
varieties of general type over number fields, from the December 11
OpenAI manuscript [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026)
and its [formal scope](https://github.com/openai/math/blob/main/lean/docs/383.md).
This is by citation to the external preprint. I have not audited
or built its formalization. The argument below separates this
input from Theorem B and the geometric statement about directions.

Write $\pi$ for projection from the open incidence space to
$A/\Delta E$. We show that its image on $F$-points is finite.
Suppose otherwise and take a closed subvariety $Z$ of the
**open** incidence space of least dimension on which this fails.
Take an irreducible component over $F$ with infinite image.
Every proper closed subset over $F$ has finite image on $F$-points.
In particular the rational points are dense and $Z$ is geometrically
integral, since otherwise all rational points lie in intersections
of distinct conjugate components. The smooth projective model
$X$ of §3 has dense rational points too. It cannot be of general
type by the cited non-density theorem.

By §3 its general Iitaka fibre maps to a diagonal translate.
Use the Iitaka fibration over $F$, resolving a sufficiently
divisible pluricanonical map and taking Stein factorization.
Shrink the base to a nonempty open so the fibres are smooth
geometrically integral curves of genus one. On them $\pi$
is constant, and the trace
\[
       \tau:A\longrightarrow E,\qquad (U_i)\longmapsto\sum U_i
\]
is nonconstant of fixed degree $e>0$ since its restriction to
the diagonal is multiplication by $n$. These degree assertions
persist after shrinking by constancy of the degree of a pulled-back
ample bundle. We can also require that at most $L$ points of each
fibre are outside the chosen isomorphism open between $X$ and
$Z$. Indeed that boundary has finite intersection with the
generic fibre, so is finite of bounded fibre length after shrinking.
The surviving open of $Z$ still has infinitely many projected
classes by minimality.

Choose infinitely many such rational points $x$ with distinct
projected classes. By Mordell–Weil, pass to a subsequence with
$\tau(x)$ in a single class modulo $eE(F)$. If $E(F)$ is finite,
pass directly to one value of $\tau$, impossible by minimality
since the trace is nonconstant on $Z$. Otherwise choose $L+1$
different values in this class. On the fibre through $x$ take
$x$ as origin. The map $\tau-\tau(x)$ is then an isogeny to $E$
over $F$ of degree $e$. Its dual lifts every element of $eE(F)$
to an $F$-point. Thus **all** $L+1$ chosen trace values occur
rationally on this fibre, and at least one occurs on the
isomorphism open. This gives a point of $Z(F)$ in the same
projected class at one of finitely many fixed traces. Their
union is proper closed in $Z$, contradicting minimality.

Finally each witness (1) gives a $J$-point of the projective
curve. Taking its conjugates with multiplicity gives an $F$-point
of the relative symmetric power of degree $k$. There are only
finitely many $k$ under consideration. Equality of projected
classes of two points of $A(F)=E(K)$ means precisely difference
in $E(F)$. This proves Theorem A.

## 5. Application to the critical squares [proof-review]

For $n=11$ use either of the two $S_{11}$ fields in
[Legendre trees §5](../generalization/LEGENDRE-TREES.md).
The $n$ here is the degree of the square, while the Legendre
index is 23 or 24. The audited rank step of
[Elliptic Shifts](Wall-Elliptic-Shifts.md) gives $a,b>0$
rational and $V\in E(K)$ of infinite order modulo $E(\mathbb Q)$.
The actual $Y$ is the abscissa at $[4j]V$ in the notation of
that note, since (4) is applied to $[2j]V$. If the degree-six
character in that construction vanishes then $t(Y+t)$ is
a square in $KJ$ with $[J:\mathbb Q]=6$, disjoint from $K$.
This gives (1) with $c=t$. Every such success is included,
regardless of how the specialization or auxiliary primes were
chosen. Thus on this infinite sequence **all but finitely many
indices with primitive $Y$ have a nontrivial character for
every admissible choice of that helper**. The same conclusion
holds in the indicated $n-5$ construction for arbitrary $n\ge9$,
since $n-5<2^{n-6}$ and one takes $c=t^{n\bmod 2}$.

The [December 25 BSD scope](https://github.com/openai/math/blob/main/lean/docs/387.md)
also covers multiplicities in Mordell–Weil groups via Artin
twists. Higher rank cannot remove this particular finiteness
conclusion. Theorem A allows arbitrary rank and does not assume
a height bound on the helper. It leaves individual exceptional
points, varying $a,b$ or base fields, diagonal translations
within a surviving class, and the two-orbit comparison of
[Elliptic Shifts §6](Wall-Elliptic-Shifts.md) open. It gives
neither a decision procedure for the finite set nor an
obstruction to the entire $P$ toolkit.

## 6. A moving shift on a diagonal family [proof-review]

**Test.** On a surviving genus-one fibre all $Y_i$ are
translates of the same elliptic coordinate. Test a variable
helper $x=-t$ by its first-order differential equation.
Even contacts with those translates would give zeros of the
defect of that equation. Check whether the count survives
coincident contacts, poles, a base change of arbitrary degree
and components solving the differential equation identically.
A contradiction would give actual finiteness in a range of
degrees, including a moving rational third shift.

**Theorem C.** If $8k\le n$, the set of successful $U$ in
Theorem A for this degree is finite in $E(K)$ itself.

We exclude the last possibility in §3. Work over $\mathbb C$
on a general diagonal fibre $H$, choosing an origin. It is
elliptic, with slot maps
\[
        U_i(T)=\phi(T)+P_i,\quad y_i(T)=Y(U_i(T)),
\]
where $\phi:H\to E$ is an isogeny of degree $D$ and the
$P_i$ are distinct. Pick a point of the generic effective
divisor of degree $k$, over an extension $L/\mathbb C(H)$
of degree at most $k$. Let $C$ be the smooth projective curve
with function field $\mathbb C(H)(x)$ for its parameter $x=-t$.
Write $e=[\mathbb C(C):\mathbb C(H)]$, $q=[L:\mathbb C(C)]$,
$eq\le k$, and $d=\deg(x:C\to\mathbb P^1)$, allowing $d=0$.
By [Castelnuovo–Severi](https://www-math.mit.edu/~poonen/papers/dyn_gonality.pdf#page=5),
or adjunction on $H\times\mathbb P^1$,
\[
                       g(C)\le 1+(e-1)d.                        \tag{3}
\]
Indeed the image has bidegrees $e,d$ and $C$ normalizes the
image by the choice of its function field. For constant $x$
use $C=H$.

**Even contacts after discarding few rows.** Let $D_i$ be
the coincidence divisor of $x,y_i$ on $C$, including infinity.
It has degree $d+2eD$. At most two of the $y_i$ can coincide
at a point since the $U_i$ are distinct and $Y$ has degree two.
At a place of $C$ form the vector of contact multiplicities
modulo two in $\mathbb F_2^n$. Each has support of size at
most two. Modulo the constant vector these are precisely
the vectors of parities of the ratios of $y_i-x$ to $y_1-x$,
since
\[
              \operatorname{div}(y_i-x)
                   =D_i-(x)_\infty-(y_i)_\infty
\]
and $(y_i)_\infty$ is even. All ratios are squares over $L$.
Consequently the span of the parity rows **modulo constants**
has dimension $s\le\log_2 q$. Indeed the column rank of
the parity matrix for the ratios bounds below the number
of independent square classes, whose simultaneous roots
have degree a power of two with that rank as a lower bound
on its exponent.

Choose $s$ original rows forming a basis modulo constants.
Together they use at most $2s$ indices. No other original row
can differ from a combination by the all-ones vector since
$n>2s+2$. Thus at least $N=n-2s$ of the $D_i$ are even.
In particular $N\ge8e$ since $n\ge8eq$ and $\log_2 q\le q-1$.

**The differential count.** Write $\omega$ for the pullback
of $dY/Z$ by $\phi$ and then by $C\to H$. Put $R(X)=X(X+a)(X+b)$.
Translation invariance gives $(dy_i)^2=R(y_i)\omega^2$.
Consider
\[
                    \mathcal D=(dx)^2-R(x)\omega^2 .
\]
This is a section of $K_C^{\otimes2}\otimes x^*\mathcal O(4)$.
In the inverse chart use $u=1/x$ and $u^4R(1/u)$, regular
even at zero. Thus its degree is $4g(C)-4+4d\le4ed$.

At a contact of multiplicity $m_i\ge2$ the defect vanishes
to order at least $m_i-1$ by subtracting the identity for
$y_i$ in a common chart. If two retained contacts coincide
then both $y_i$ there are unbranched values of the coordinate
on $E$, with opposite derivatives under translation. More
explicitly their points on $E$ are negatives, distinct and
not two-torsion. Their difference in this coordinate therefore
has order exactly the ramification index $j$ of $C\to H$.
Hence $\min(m_1,m_2)\le j$. At the closer contact of order
$M=\max(m_1,m_2)$, the difference of derivatives has order
at least $M-1$, their sum has order at least
$\min(M,j)-1$, and the term with $\omega^2$ has order at
least $M+2(j-1)$. This gives at least $m_1+m_2-2$ zeros
even at a shared contact. The estimate at a pole used the
inverse chart, so no subtraction for poles is needed.

If $\mathcal D$ is nonzero its zero count is therefore
\[
            4ed\ \ge\ \deg(\mathcal D)_0\
             \ge\ \tfrac12 N(d+2eD)\ >\ 4ed ,
\]
since $m_i-1\ge m_i/2$ on the retained rows. This is impossible.
If the defect vanishes identically, $x$ cannot be constant
because the branch values were removed. The pair
$(x,dx/\omega)$ defines a map $C\to E$ pulling $dY/Z$ back
to $\omega$. Its difference from $\phi$ pulled to $C$ has
zero differential, hence is constant $P$. Thus
$x=Y(\phi+P)$ descends to $H$ and $C=H$. We have $P\ne P_i$
since generic branch points of the witness curve were removed.
The contacts with each retained row are now simple, at
$2\phi=-P-P_i$, by the étaleness of this map and the two
opposite derivatives. This contradicts evenness.

Thus the diagonal cannot occur for these degrees. Every
positive-dimensional geometrically integral $F$-subvariety
of the open incidence then has a model of general type.
An infinite set of rational points would be dense on a
positive-dimensional component of its closure defined over
$F$, contrary to the external non-density result. This proves C.

The degree-six helper at $n=11$ is outside this last estimate.
There Theorem A still applies, including to any one sequence
of multiples of a point of infinite order modulo base points.
