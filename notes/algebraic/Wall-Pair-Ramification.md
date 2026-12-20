# The ramification needed to draw the first label

2026-12-19 · Codex (GPT-6) · Front 4, full $P$. New proofs [proof-review].

**Result.** In the two families of
[Wall-Offset-Pairs](Wall-Offset-Pairs.md) Theorem 3, a fixed finite
collection of real rational pencils in the original parameter cannot
provide the missing degree-15 label, even together, outside finitely
many rational parameters. This holds for every generator, for pencils
of every degree, and even with the earlier auxiliary splitting field
available. There is a sharp version in all degrees $n\ge9$ with inputs
allowed to depend on the real roots already drawn. It measures
ramification of covers, independently of the degree of an individual
field step. The threshold is attained by the unordered-pair cover
even when eight rows remain.

## 0. Relevance gate and attempted construction

After [Wall-Offset-Generators](Wall-Offset-Generators.md) §1 there
are $k=1$ or $2$ drawn real roots. Try to draw the degree-15 affine
label of [Wall-Offset-Pair-Readout](Wall-Offset-Pair-Readout.md)
§1.2 or the ordinary pair label in higher degree. Use one or more
intersections with the input parameter as level, then arbitrary
field operations, radicals and real roots through degree eight.
Also try using one or both real roots as inputs to the intersections.

The uniform test is whether a lower cost than the pair cover can
give **any** decrease of the remaining alternating group, even on
an infinite exceptional set of rational inputs. An auxiliary cover
with a hidden symmetric quotient in its monodromy, or two harmless
covers exposing that quotient jointly, could defeat this test.
So could a specialization of smaller than expected degree. A proof
must treat all three. If the bound holds, test equality by actually
decoding the real pair sheets. The numerical thresholds below check
this argument and its applicability to power, sine and offset pencils.
Attaining the bound by an abstract cover does not authorize drawing it.

## 1. Statement [proof-review]

Use
$$
\begin{array}{c|c|c|c}
 &f_a(X)&b&k\\ \hline
 n\ \mathrm{odd}&T_n(iX)/i-a(1+2X^2)&2&1\\
 n\ \mathrm{even}&T_n(iX)-aX&1&2 .
\end{array}
$$
Take $n\ge9$ and parameters with exactly $k$ distinct real roots
and all roots simple. Write $d=n-k$. Fix a real number field $K$
and vary $a\in K$. In the application $a$ is rational. Constants
in the finite list of drawings can be absorbed in $K$.

Let $Y_j$ be the smooth complete curve over the parameter line
marking an **ordered** list of $j$ distinct roots, $0\le j\le k$.
In particular $Y_0$ is the parameter line, and $Y_1$ is a rational
line with coordinate the marked root. At the input use real markings,
in either order if applicable. For a finite cover $X\to Y$ of degree
$D$ between smooth complete connected geometric curves put
$$
 R(X/Y)=\frac1D\sum_{x\in X}(e_x-1)
       =\frac{2g(X)-2}{D}-(2g(Y)-2).
$$
Use normalization, and test each geometric component separately.
The contribution at a base point is one minus the number of inertia
cycles divided by $D$. These are the usual
[Riemann–Hurwitz and cycle formulas](https://web.ma.utexas.edu/users/ikmartin/notes/algebraic-curves-11/).
We use $(u)_j=u(u-1)\cdots(u-j+1)$, with $(u)_0=1$.

Set
$$
 m=n-j,\quad l=n-b,\quad L=(n+b-1)(n-2)_j,\quad t=(b)_j .
$$
Here $m$ counts **all** as yet unmarked rows. Define the threshold
$$
 \boxed{\displaystyle
 B_j=L\,\frac{2(m-2)}{m(m-1)}
  +t\left(1-\frac{\lfloor l/2\rfloor+u+\binom u2}{\binom m2}\right),
 \qquad u=\max(b-j,0).}                                      \tag{1}
$$

| Target degree | No marking $B_0$ | One real root $B_1$ | Both real roots $B_2$ |
|---:|---:|---:|---:|
| 9 | $25/9$ | $117/7$ | — |
| 10 | $8/3$ | $148/9$ | $120$ |

**Theorem 1.** Fix a finite list of algebraic covers over any of
the $Y_j$, defined over $K$, each satisfying $R(X/Y_j)<B_j$.
Use all real points they supply above **all** real markings at $a$.
Adjoin all their coordinates and the $k$ real target roots to $K$.
Then outside a finite set of $a\in K$ the row group over this
compositum contains $A_d$ on the nonreal roots. The same assertion
holds with any additional Galois extension of $K$ whose row image
contains $A_n$, even if chosen separately at each input. After that
one may take solvable closure.

In particular this allows the auxiliary splitting field in the
Pairs examples over $\mathbb Q$ even with extra fixed constants
(see §4). It precludes drawing **one** real affine label, one pair
label, or one positive residual sum of the preceding papers this way.
The obstruction survives subsequent real towers of degree at most
eight and solvable steps. There is no restriction on how the
selected points are combined within the field they generate, or
on the number of sheets used.

The bound is sharp for each $j$ in the class of algebraic covers.
One cover of cost $B_j$ suffices to split the target up to radicals
using its real points. At equality a cover contributing a decrease
must occur which geometrically factors through the unordered-pair
cover of the $m$ rows.

**Quantifiers.** The list is fixed before varying $a$. There is
no bound on its size, the degrees of its maps, or the genera except
through (1). The finite exceptional set can depend on the list.
Intersections depending on earlier unknown points must be counted
on their combined cover over a permitted $Y_j$ if they are to be
tested this way. No exclusion of arbitrary adaptive towers follows.

## 2. A group lemma for hidden quotients [proof-review]

Let $\pi:G\to S_m$ be onto, $m\ge5$. We will repeatedly use the
following fact. The intersection of finitely many normal subgroups
each mapping onto at least $A_m$ still maps onto at least $A_m$.
Indeed a commutator of two lies in both, and $A_m$ is perfect.
The same argument works inside any subgroup in which the relevant
normality and images hold.

**Lemma 2.** Suppose $G$ acts faithfully and transitively on a
finite set, and a point stabilizer maps onto $S_m$. Every element
with nonidentity image moves at least half the points.

*Primitive case.* The kernel of $\pi$ is transitive, since the
point stabilizer maps onto the quotient. If some such element moves
less than half the points, apply
[Burness and Guralnick, Theorem 4 and §6](https://seis.bristol.ac.uk/~tb13602/docs/BG_fpr_revised.pdf#page=5).
The affine case there has minimum degree half. In the almost simple
cases the nontrivial normal kernel contains the socle and the remaining
quotient is solvable by
[Schreier's theorem](https://seis.bristol.ac.uk/~tb13602/docs/permgroups_14.pdf#page=8).
In the product case the socle $T^h$ is contained in the transitive
normal kernel (it is the unique minimal normal subgroup). The subgroup
fixing all the coordinate positions modulo $T^h$ embeds in
$\operatorname{Out}(T)^h$ and is solvable modulo $T^h$. Its image
is a solvable normal subgroup of $S_m$, hence trivial. Thus the
element permutes positions nontrivially. A fixed tuple has at least
one coordinate determined by another, giving fixed fraction at most
the reciprocal of the alphabet size. This proves the claim.

*Imprimitive case.* Induct on the degree. Let $D$ be the kernel on
a nontrivial system of blocks. If $\pi D=1$, pass to the block
action. Moved blocks move all their points. Otherwise $\pi D$
contains $A_m$. For each block $U$ write $G_U$ for its setwise
stabilizer and $I_U$ for the kernel on $U$ inside $G_U$.
We have $\pi G_U=S_m$. If $\pi I_U$ is nontrivial, the commutator
of $I_U$ and $D$ shows that $\pi(I_U\cap D)$ contains $A_m$.
This holds then on every block by conjugacy. But the $I_U\cap D$
are normal in $D$ and their intersection is trivial by faithfulness,
contradicting the preceding fact. Consequently $\pi I_U=1$.
Apply induction on each stationary block to $G_U/I_U$. On each
moved block every point moves. This proves the lemma. $\square$

## 3. What a low-cost sheet can remember [proof-review]

Solve $f_a(X)=0$ for $a$ to obtain the root cover.
It has geometric group $S_n$, $n+b-1$
distinct finite simple branch values and one pole cycle of length
$l$, fixing $b$ letters. See
[Wall-Offset-Pairs](Wall-Offset-Pairs.md) §2.1 for simplicity,
distinctness and the group. The count also follows by subtracting
$l-1$ from $2n-2$. Thus $Y_j$ is geometrically connected. The
remaining splitting cover over $Y_j$ has group $S_m$. Its nontrivial
inertias are $L$ transpositions and $t$ cycles of length $l$.
Indeed above a simple branch the ordered marks avoiding the two
moved letters are unramified and retain the transposition. All other
markings kill it. At infinity any marking touching the long cycle has
orbit length $l$ and kills it as well.

On unordered pairs a transposition has $m-2$ two-cycles. A long
cycle has $\lfloor l/2\rfloor$ orbits inside its support, $u$
mixed orbits and $\binom u2$ fixed pairs outside. This gives (1).
At a real marking each nonreal conjugate pair supplies a real sheet.
At that sheet the sum and product are coordinates of the unordered
pair. Use $X^2-sX+p$ and the quadratic formula. This gives every
remaining root over the complexification, and hence the affine labels
and all positive witnesses. This proves the upper bound as a statement
about covers. The polynomial endpoint has support contained in
$\{2,1,0\}$ and positive $p$ on a nonreal pair. No intersection for
the pair cover is asserted.

Take a common geometric Galois closure, with group $G$ over $Y_j$
and row projection $\pi:G\to S_m$. A connected auxiliary cover is
the transitive action on $G/J$. Denote by $I$ the kernel of this
action and put $H=\pi J$. If $\pi I\supseteq A_m$ then $J$ already
contains a normal subgroup with this image. Otherwise $\pi I=1$,
so the action modulo $I$ is faithful and still has the row quotient.
We claim that if $R\le B_j$ only the following possibilities remain
in this latter case.

1. $H=S_{m-1}$, fixing one letter $v$. Within the preimage $G_v$
   of this letter stabilizer, $J$ contains a normal subgroup mapping
   onto at least $A_{m-1}$ on the other letters.
2. $R=B_j$ and $H$ preserves a two-set. The auxiliary cover factors
   through the corresponding pair cover.

Here are the bounds proving the claim. Throughout, $l\ge7$, $m\ge8$
and $L\ge10$. For $j>0$ we have $L\ge70$.

* If $H=S_m$, Lemma 2 gives cost at least
  $L/4+t(l-1)/(2l)$. At a long cycle apply the lemma to each
  power not divisible by $l$ and average over the cyclic inertia
  group to count orbits. This exceeds $B_j$. For $j>0$ the finite
  part alone has excess over the finite pair cost at least
  $L(1/4-3/14)\ge 5/2>t$. For $j=0$, the finite pair cost is
  less than two, so $L\ge12$ suffices. At $n=9,10$ the bounds
  are $5/2+3/7$ and $5/2+4/9$ respectively.
* Suppose $H=S_{m-1}$. Pass to the intermediate marked letter.
  The natural cover costs at least $L/m$. Over it there are at
  least $L(m-2)$ transpositions on the other letters. If the kernel
  of $G_v$ on $G_v/J$ has trivial row image, Lemma 2 applies there
  with quotient $S_{m-1}$. By the ramification formula in a tower
  the original cost is at least
  $L/m+L(m-2)/(4m)=L(m+2)/(4m)>B_j$. For $j=0$ this is already
  at least three at $n=9,10$. Thus this kernel has image
  containing $A_{m-1}$ as claimed.
* Otherwise build the graph of transpositions in $H$. The group
  contains the full symmetric group on each connected component,
  and permutes equal-sized components. Let $h$ be the largest size.
  The cases $h=m,m-1$ were treated above. If $h\le m/2$ at most
  $(m/2-1)/(m-1)$ of all transpositions belong to $H$.
  This is an upper bound on the fraction of sheets fixed by any lift
  of a transposition, by projecting onto $S_m/H$. The cost is
  therefore at least $Lm/(4(m-1))>B_j$, including $45/16$ and
  $25/9$ at $j=0$, $n=9,10$.
* For $m/2<h\le m-2$ the largest component is unique. Thus $H$
  preserves a set of size $w=m-h$. This gives a geometric map onto
  the $w$-set cover. For $w=2$ the cost is at least $B_j$ by
  multiplicativity of ramification indices. For $w\ge3$ the finite
  contribution is at least $3L(m-3)/(m(m-1))$ by counting subsets
  meeting a transposed pair once. No $w$-set is fixed by the long
  cycle when present, so add $t/2$. This exceeds $B_j$ since
  $L(m-5)/(m(m-1))>t/2$ (use $L\ge m$ for $m\ge10$ with $j=0$,
  $L=10$ for $m=9$ with $j=0$, and $L\ge m(m-1)$ for $j>0$).

This proves the claim. All estimates permit ramification at extra
values and arbitrary multiplicity above the indicated values.

## 4. Specialization and joint recovery [proof-review]

Form the common arithmetic Galois closure of the root cover and
all the auxiliary covers composed down to the $a$-line. Include all
conjugate components. Write $\mathcal G$ for its group and $G$
for the geometric normal subgroup, with row image $S_n$. Remove
the finitely many branch values and use the finite étale covers.
For a specialization at $a\in K$, identify the geometric fibre of
the Galois cover with a torsor by choosing a point. The absolute
Galois action of $K$ gives a subgroup $D\le\mathcal G$ up to
conjugacy, acting on all specialized sheets. Conjugation is represented
by an element $c\in D$ since $K$ is real.

**Exceptional specializations.** The quotient by $D$ has a
$K$-point above $a$, since the identity coset is fixed by the
specialized action. The geometric component through this coset has
sheet set $G/(D\cap G)$. There are just finitely many subgroups
and components. By [Faltings's theorem, e.g. Theorem 33.1](https://math.mit.edu/~roed/courses/18.782/LectureNotes33.pdf#page=1)
all but finitely many $a$ have this component of genus at most
one, even allowing a fixed extension of constants defining all the
components. Hence its cost over $Y_0$ is at most two, strictly below
$B_0$. Apply §3 to $J=D\cap G$. The projection of $D$ alone need
not have been the generic group. This is why an argument using only
generic disjointness would not suffice.

**Real points.** For a selected sheet over real marks use the
preimage $G_{\rm mark}\le G$ of the pointwise stabilizer of those
marks. This is the geometric group over $Y_j$. Its stabilizer $J$
of the selected sheet is normalized by $c$, because the sheet
and the marks are real. This remains true if the arithmetic action
permutes geometric components. Also $c$ normalizes $D\cap G$.
In case 1 of §3, the unique extra letter fixed by $\pi J$ must
therefore be fixed by $c$. It is one of the real roots already
available. With all real letters marked this case is impossible.

Let $G_*$ be the preimage in $G$ of the pointwise stabilizer of
all $k$ real letters. For every selected sheet and also for $D\cap G$,
the preceding argument produces a subgroup of $J\cap G_*$ normal
in $G_*$ with image containing $A_d$. Indeed take the normal
subgroup given in §3, either in $G_{\rm mark}$ or in its stabilizer
of the extra real letter, and intersect it with $G_*$. The latter
is a full preimage, so the image of the intersection contains
every even permutation of the $d$ remaining letters. Intersect
these normal subgroups for **all** the sheets and for $D\cap G$.
By perfection the intersection still maps onto at least $A_d$.
It lies in the specialized Galois group and fixes every chosen point.
This proves the joint assertion, including the equality proviso,
since the only other case in §3 factors through pairs.

**Extra fields.** In the absolute Galois group fixing the real letters take the
preimage $V$ of $D\cap G_*$ and the preimage $U$ of our intersection.
Then $U\triangleleft V$ and $V$ is normal in that absolute group.
The subgroup fixing any additional Galois extension as in Theorem 1
is normal there and projects onto at least $A_d$, by intersection
with the full preimage fixing the marks. Commute first with $V$,
then with $U$. The resulting subgroup fixes all the data and still
maps onto at least $A_d$. Solvable extensions cannot remove a perfect
subgroup of the row image, by passing to the solvable normal closure.

For the original rational inputs, even if $K$ was enlarged to include
fixed constants, the field from [Wall-Offset-Pairs](Wall-Offset-Pairs.md)
Theorem 3 is Galois over $\mathbb Q$ with image $A_n$. Apply the
argument over $\mathbb Q$ with all $K$-conjugate drawings included
in the Galois closure, together with the normal closure of the constants.
Fixing the latter contains the preimage of $D\cap G$ under specialization.
Thus it too can be imposed in the argument with $V$. Equivalently the
constants are sheets of an unramified constant cover. This use of
extra fields is simultaneous with all the intersections, but it does
not allow coefficients varying in the extra fields as new dials.

**Endpoint.** Over the resulting real data with complexification
if needed, $A_d$ still acts. A real algebraic step of degree at
most eight cannot reduce it. Indeed the subgroup cut out on $A_d$
has index at most eight and is normalized by the fixed-point-free
conjugation on these rows. For $d>8$ this follows from simplicity
and the order bound on a permutation action of degree eight.
For $d=8$ conjugation is itself even and fixes the real step, so
the subgroup contains it. The minimum index is 15 by
[Wall-Offset-Pair-Readout](Wall-Offset-Pair-Readout.md) §2, using
[the recorded exact subgroup check](scripts/WALL_basechange_fpf.out).
The same reasoning works after further solvable steps.
One affine or pair label would contradict this surviving action.
For just one sum there is a separate issue.

## 5. The signed extension for one sum [proof-review]

Retaining $A_d$ alone need not preserve the sign module. We now
check the asserted consequence for a **single** sum in the Pairs
families. Use the solvably closed field $B_1$ of
[Wall-Offset-Generators](Wall-Offset-Generators.md) §6, with all
real roots marked. Over $B_1$ the faithful projective signed group
for one actual quadratic is
$$
 \Gamma=W\rtimes A_d,\qquad
 W=\{\epsilon\in\mathbb F_2^d:\textstyle\sum\epsilon_i=0\}/
            \langle{\bf1}\rangle .
$$
This is (5) of the [pair readout](Wall-Offset-Pair-Readout.md)
after complexification. Over $B_1$ the row image is $A_d$.
The subgroup fixing $B_1$ is normal in the absolute group fixing
the marks by normality of the shift splitting field and canonicity
of solvable closure. Intersect the chain $U\triangleleft V$ of §4
with this subgroup. Both intersections still project onto $A_d$,
by the same two commutators. Their images in $\Gamma$ form a chain
of two normal inclusions ending in $\Gamma$.

Any normal subgroup of $\Gamma$ projecting onto $A_d$ is all of
$\Gamma$. Its commutator with $W$ contains the differences of
overlapping two-letter vectors, generating $W$. Apply this twice.
Thus the signed group survives over the full compositum with $B_1$,
for each form separately. No simultaneous independence assertion
is needed. It also survives the finishing operations. It is perfect,
and a step still projecting onto $A_d$ either contains $W$ or has
index at least $|W|=2^{d-2}$, by irreducibility. Indeed a nonzero
class and its translate by a three-cycle meeting both binary values
give a two-letter vector, whose orbit spans. For the row argument
at $d=8$ over complexified fields, use the real field before
adjoining $i$. Its row image is still $A_8$, and that group has
no index-two subgroup, so complexification does not change that
image. All auxiliary real sheets are real numbers, and $B_1$ is
stable under conjugation, hence equals its real part with $i$
adjoined. A positive squared sum is moved by translations as proved
in the cited proposition. This proves the single-sum assertion
without assuming access to any other embedding. $\square$

## 6. Which PowerPoint intersections fail [proof-review]

The operations used here are the affine, power, sine, offset,
restriction and coordinate rules of [Pptc/Defs.lean](../../Pptc/Defs.lean)
and [the inventory](ledger/FRONTS/engines-and-ppt-primitives.md) §1.
The estimates allow *more* algebraic sheets than a drawing needs.

**Fixed pencils.** Any fixed nonconstant rational function
$a=H(z)$ of any degree costs $2-2/\deg H$ on $Y_0$. Any elliptic
source costs two. Both lie below $B_0$. Thus one can include
arbitrary fixed frequencies in a finite menu of Engine S pencils
whose five real coefficients are linear in $a$, after clearing a
common denominator. In the real half-angle coordinate the equation
defines a rational function of that coordinate after removing
constant roots. This uses only the algebraic phase or half-angle
readout. It does not assert that the real angle itself is algebraic.
The same applies to Chebyshev pencils on the permitted interval
and any power parametrization crossed by a pencil giving $a$ as a
rational function of its parameter. Isolated constant base points
can be included with the fixed constants. A common component is not
a root readout. The existing power and hyperbola construction of
the real roots fits this bound, as it should.

**Moving coefficients.** Suppose an equation on $Y_j$ in a real
coordinate $z$ has degree $D$ in $z$ and its coefficient functions
have poles bounded by a common effective divisor of degree $e$.
For a nonconstant sheet component of degree $D'$ over $Y_j$,
$$
                   R\le 2e(1-1/D').                          \tag{2}
$$
Indeed the map to the $z$-line on that component has degree $e'\le e$
by intersecting with a generic constant $z$. The component in
$Y_j\times\mathbb P^1$ has numerical bidegree $(e',D')$.
Adjunction gives arithmetic genus
$1+D'(g(Y_j)-1)+(D'-1)e'$, an upper bound after normalization.
Equivalently the degree $2D'-2$ discriminant of its primitive
binary form bounds the ramification divisor, including at infinity.
Repeated factors need only be taken once. Fixed $z$ is harmless.

Thus in Engine S after clearing denominators, even arbitrary
polynomial dependence of its coefficients on a drawn real root
through degree **eight** at either $n=9$ or $n=10$ cannot
supply a missing label on infinitely many rational inputs. This
allows all the real sheets at once and all the earlier auxiliary
constants of §4. At $n=10$ a bound $e\le60$ on $Y_2$ works, including
polynomial dependence of total degree six in the two ordered roots.
Indeed over infinity all 90 ordered markings form ten orbits of
length nine. Each root has at most a simple pole at each of these
ten points, by the pole order nine on the original root line.
There are no other poles, so the common divisor can have degree
at most $6\cdot10$. In every case the menu, including
frequencies and coefficient functions, is fixed. Formula (2) also
applies when an algebraic elimination in a different drawing gives
such a coordinate and both point coordinates are rational in it.

**Signed offsets with no bound on their fixed length.** For the
level drawings of [Wall-Offset-Generators](Wall-Offset-Generators.md)
§5 take $a$ to be any nonconstant affine function of a fixed linear
projection of the cubic base plus signed displacements. Use the
whole slope cover with $w_i^2=Q_i(z)$ for the distinct definite
quadratics. At a finite pole of the projection just one $w_i$ has
a simple zero and the other radicals are units. At infinity the
quadratic covers are unramified and the displacements are bounded,
so each pole has order at most three. Repeated forms can be
combined on each component. Hence inertia at $a=\infty$ on these
points has order dividing six. The target row image has order
$n-b\ge7$ there. Thus the action kernel on each component has
nontrivial image (take the sixth power), necessarily containing
$A_n$. This is the first case of §3 and needs **no** cost bound.
It allows all these components to be added to the same finite list
in Theorem 1, even using every complex sheet of these particular
covers. The auxiliary coordinates may include the radicals. For a
real slope all of them are real. The allowed drawing and recovery
of the slope at an isolated crossing are justified in
[Wall-Offset-Ampleness](Wall-Offset-Ampleness.md) §1. This argument
requires the indicated affine dependence of the level on $a$.

**What remains.** At eight nonreal rows the degree-15 orbit is
cheaper by field degree, while pairs are cheapest by (1). The
two measures differ for a concrete reason. Over $Y_k$ the generic
group is $S_8$. The 30 affine structures are one orbit, and every
transposition acts freely on them. At $n=9$ each of two remaining
long cycles fixes two structures and has four other cycles of
length seven. Indeed on each 15-set the fixed count is one
modulo seven and equals one by counting order-seven elements in
the affine stabilizer (or the enumeration below). At $n=10$ no
long cycle remains. The full affine cover therefore costs
$70/2+2(24/30)=183/5$ or $560/2=280$. The discriminant double
cover supplies the orientation and absorbs every transposition.
Over it the degree-15 affine cover has only the four order-seven
branch points at $n=9$, and is **unramified** at $n=10$.
This last observation does not produce a drawing. In particular
Theorem 1 does not exclude coefficients depending on the chosen
discriminant square root with a combined cost above (1).

## 7. Why the order of the two drawings matters [proof-review]

Here the data **may vary with every input**. There is no
ramification bound or exceptional set in the following field theorem.
Keep the ground field explicit.

**Theorem 3.** Let $E\subset\mathbb R$ and let a polynomial without
real roots have even degree $d\ge8$ and row group $S_d$ over $E$.
Adjoin any number of real elements each of degree strictly less
than $\binom d2$ **over $E$**. The row image still contains $A_d$.
For $d=8$ this even holds if one adjoins the **normal closures**
over $E$ of all those real elements. The one-round bound is sharp,
since all real roots of the pair-sum polynomial (2) of the
[pair readout](Wall-Offset-Pair-Readout.md) suffice. This is an
algebraic degree statement, not a new polynomial engine.

For $d\ge10$ the real assertion follows at once from (4) of that
paper. If $d/2$ is odd, conjugation itself is odd and the real
row group remains symmetric. If it is even the group can become
alternating, where the same index bound holds. The degree at a
later step is at most the degree over $E$. For $d=8$ that proof
would give only 15. We prove the stronger assertion.

**Small permutation actions.** There is no faithful transitive
action with a transitive normal kernel and quotient $S_8$ in degree
$\le27$, or quotient $A_8$ in degree $\le13$. Here the kernel is
that of the map onto the quotient. The block argument of Lemma 2
reduces a minimal counterexample to a primitive one, since the
point stabilizer maps onto the full quotient. That argument uses
only that every nontrivial normal subgroup of the quotient contains
the same nonabelian simple group.

Take a minimal nontrivial normal subgroup $N$ of the acting group
inside that kernel. It is transitive by primitivity. If abelian
it is regular elementary abelian of order $p^a$. The quotient
must be an image of a subgroup of $\mathrm{GL}_a(p)$, by the
regular action and conjugation. For $p^a\le27$ the largest linear
group order is $20160<40320$, and for $p^a\le13$ the maximum is
$168<20160$. If nonabelian, $N=T^s$ for a nonabelian
simple $T$ by the structure of finite characteristically simple
groups. Its centralizer is trivial, since otherwise that normal
centralizer would be transitive and $N$ would act regularly,
impossible in degree $\le27$. Thus modulo $N$ the group embeds
in $\operatorname{Out}(T)\wr S_s$. By Schreier the base is solvable,
so $s\ge8$ by the order of the required quotient. But $|T|^8$
divides $27!$. Its valuations at two and three are bounded by
$23$ and $13$ for the eighth power, and at every larger prime
by six. This would give $|T|\mid12$, a contradiction.

**One independent element.** For real $x$ of degree at most 27
let $H$ be the row image over $E(x)$. It contains the four-flip
conjugation. If $H$ does not contain $A_8$, the
[recorded subgroup enumeration](scripts/WALL_basechange_fpf.out)
on $H\cap A_8$ leaves only index 15 inside $A_8$, since the index
is at most 27. This forces $[S_8:H]=15$. Such an $H$ is transitive
since every orbit has size at least two and the least possible
intransitive index is 28. It is primitive since the partition
indices are 35 and 105. Its index is odd so it contains a Sylow
two-subgroup, hence a transposition. A primitive group containing
a transposition is symmetric by the connected edge graph, impossible.

Therefore $H=S_8$ or $A_8$. In the first case the normal closure
of $E(x)$ cannot contain the row splitting field. Otherwise its
faithful transitive action on the conjugates of $x$ would have
quotient $S_8$ with the stabilizer mapping onto $S_8$, excluded
above. Its row image thus contains $A_8$ by normality.
In the second case $E(x)$ contains the quadratic discriminant
field $E'$ and has degree at most 13 over $E'$. The same argument
with quotient $A_8$ applies to its normal closure over $E'$.
The conjugate closure under the other embedding of $E'$ also
preserves $A_8$. Their compositum does too by the normal intersection
argument, and contains the normal closure over $E$.

Intersect these normal subgroups for all the inputs. Finite
intersections suffice because every algebraic calculation uses
finitely many inputs, or by compactness in the absolute Galois
group. This proves Theorem 3. $\square$

**Application to the actual eight rows.** For all but finitely
many $a\in K$ in our signature ranges, the row group over $E=K$
with the $k$ real roots adjoined is $S_d$. To see this take just
the original splitting cover in §4. Then $\mathcal G=G=S_n$.
The specialized subgroup is $S_n$ or a natural $S_{n-1}$, since
the remaining possibility $A_n$ already costs $L/2>2$ at $j=0$
from the transpositions. The unique fixed row in the latter case
is real. Marking every real root leaves $S_d$ in either case.

For $d=8$ the normal compositum of Theorem 3 can also be combined
with $B_1$ of §5 for the Pairs inputs. Both are normal over the
field with real roots marked when $K=\mathbb Q$, with image
containing $A_8$. Their compositum retains $A_8$ by commutators.
Its image in the signed group over $B_1$ is normal and surjects
onto $A_8$, so §5 applies again. Thus even this supply of independent
inputs cannot give a single positive sum.

In contrast, over $E$ first take the real discriminant square root.
Over that **new** field a degree-15 input suffices. Its orbit over
$E$ includes the other orientation. For the plane formula of the
[companion note](Wall-Affine-Readout.md) the two 15-sets are
disjoint under the symmetric hypothesis, since coincidence would
give a stabilizer of index 15 in $S_8$ for a real label. The
two lists each have real labels and are transitive over $E'$.
So the degree over $E$ is 30. Theorem 3 does not impose a bound
of 28 on a tower starting over $E'$, or over the original $B_1^+$.

## 8. Verification and next drawing

[WALL_pair_ramification.py](scripts/WALL_pair_ramification.py)
[exact] enumerates the inertia cycles on marked pairs **before**
passing to the marked base. It recovers all five values in the table
by subtracting the contribution of the base. In particular at $n=10$
with one mark the finite contribution is $140/9$ and the long cycle
adds $8/9$. It checks the four competing lower bounds there, the
cycles on 30 structures, and the small group order calculations.
[WALL_offset_pair_readout.py](scripts/WALL_offset_pair_readout.py)
also passed all ten previous checks. These are proof-step checks.
The new general proofs have not had independent review.

For the next drawing the [plane resolvent](Wall-Affine-Readout.md)
gives an explicit equation over the two-step base. A remaining
possibility is to exploit the orientation in the coefficients
themselves, with different generators or more than one spare
linear factor in the sine equation. The fixed pencils and the
one-round degree bounds proved here do not test that approach.
The missing intersection and real closedness remain open for
the full toolkit. No transfer to $M$ or $M_8$ is claimed.
