# Squarefree field discriminants for real trinomial towers

2026-12-30 UTC · Codex · Front 4 · [proof-review] throughout except the checks

## 0. Question and failure tests

Can the odd squarefree **field** discriminant in
[Global Factors §§4–6](Wall-Global-Factors.md) be imposed on the
auxiliaries of [Sparse Degrees §§1–5](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/sparse-degrees.md)
([audit](Audit-sparse-degrees.md) [proof-audited])? This would give
the same restricted targets to $M,M_8$ as to $P_{\rm Alg}$, even
when only one real embedding is available. The mechanism is to get
a point on the labelled-pair variety and recover a prescribed number
by evaluating a quadratic at a real trinomial root.

A degree-one divisor alone need not supply a split member of each
large multiple over a small local field. A degree constrained to
multiples of an uncontrolled integer could miss the entire requested
sequence. The test is to construct a signed divisor of degree one
whose support splits at the small primes **after** fixing a bound for
the genus. The curve through that support must still work at primes
of collision and at primes introduced by choosing the curve itself.
Failure at any of these steps would leave at most the corresponding
restricted degree or prime lists. Failure of real lifting would
prevent the application to $M$ even with the right fields.

For a check of the proof, within one hour of computation test the
Sylow actions with repeated entries, the one-exception branch
argument against a two-exception control, a singular integral
reduction against a separating node, and actual recovery including
the support of the characteristic polynomial. These are tests of
uniform arguments, with no inference about a new degree from a sample.

## 1. Statement

**Theorem.** Fix any unbounded set of positive integers. At each
allowed $d$ prescribe an admissible signature $(r,(d-r)/2)$ with
$r\ge1$, any finite list of rational primes and any finite Galois
extension of $\mathbb Q$. There exists a sequence of fields of
strictly increasing allowed degrees with the following properties.

* The degree-$d$ field has the prescribed signature and **odd
  squarefree discriminant in absolute value**. It splits completely
  at the listed primes. Its normal closure has group $S_d$ and can
  be chosen disjoint from the compositum of the prescribed extension
  and all earlier normal closures.
* Adjoin **any one real embedding of each** to $L$. Closing under
  positive square roots and the real roots of
  $X^{2p}-uX+u$ for odd primes $p$ gives $\mathbb R_{\rm alg}$.
  The trinomials used have exactly two real roots.

Consequently for each $F=M,M_8,P_{\rm Alg}$ it is equivalent to
real closedness that **every** field satisfying the individual
conditions in these degrees have *at least one* embedding in $F$. One may
restrict to sufficiently large degrees. One may prescribe a nonempty
open root configuration of the given signature for a primitive
element, by density of the field in its archimedean algebra.
No integral power basis is asserted. The second bullet does not
construct the chosen embeddings using the allowed operations.

Here is the proof. Sections 2–3 give the arithmetic tools, §§4–6
construct the signed divisor, and §7 returns to the actual tower.
The pointed case alone is enough for the first, cyclic, part of §7.

## 2. Local divisors and specialization

### 2.1. Sums on one component

Let $C/\mathbb Q$ be smooth projective geometrically integral of
genus $g$, $D$ a rational divisor of degree one, possibly signed.
At infinity suppose its support consists of real points on one
component. Then $|dD|$ has simple divisors of every prescribed
signature for all sufficiently large $d$, with all real points in
any given open arc of that component. This is
[Sparse Degrees §2.3](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/sparse-degrees.md).
Take sums in the identity component of the real Jacobian relative
to a point of the arc. Both $g$ real points and $g$ nonreal pairs
give open balls of sums, by independent evaluations of differentials
and, for pairs, moving just off the arc. Enough copies of either ball
fill this compact connected torus. Reserve three submersive blocks
of the abundant type to avoid coincidences. The target class belongs
to the torus by the support hypothesis.

At a finite prime where **all** the support is rational over
$\mathbb Q_p$, $|dD|$ has a simple completely split divisor for all
large $d$, with threshold allowed to depend on $p$. Fix a local
point $O$ and put $A=\{[x-O]:x\in C(\mathbb Q_p)\}$. It contains
zero. A sum of $g$ copies contains a translate $a+U$ of an open
subgroup of the compact local Jacobian, even using only submersive
tuples. Indeed the dual differential is evaluation of regular
differentials, and no nonzero differential vanishes on a whole disk.
Some multiple of $a$ lies in $U$, so a bounded sum contains $U$.
In the finite quotient by $U$ the semigroup generated by the image
of $A$ is a group. Thus one bounded sum covers the whole subgroup
generated by $A$. This includes $d[D-O]$ for **every** $d$, since
the divisor is locally split. Reserve three submersive blocks before
taking the bounded sum and pad with $O$. A coincident pair can be
separated while compensating in a block disjoint from it, so each
diagonal has empty interior on the local smooth fibre. This gives
distinct points. Genus zero is immediate in both arguments.

### 2.2. Two successive degrees at large primes

For fixed arithmetic genus $g$, take $h=2g+6$. On **any**
geometrically integral projective curve over $\mathbb F_p$ of that
genus, smooth or with just one ordinary node, every line bundle of
degree $h$ or $h+1$ has a simple split divisor on the smooth locus
for $p>c(g)$. Indeed the complete system embeds the curve and admits
a hyperplane tangent to order exactly two at a smooth point,
transverse elsewhere and avoiding the node. For the nodal case work
on the normalization, imposing the single identification of values
at the two branches. Riemann–Roch gives independent evaluations on
the two branches and up to four further jets counted by length,
also allowing first derivatives on both branches for the embedding.
A triple or another double is therefore avoidable after imposing
one double. The same argument without gluing works on a smooth
curve. Apply [Entin, Theorem 1 and §2](https://arxiv.org/pdf/1805.05454#page=2)
to the identity class. The simple tangent is the quasireflexivity
hypothesis. The error is uniform in dimension and degree, and the
main proportion is $1/h!$ or $1/(h+1)!$. Hyperplanes through a node
can also be discarded at cost $O(1/p)$.

In a flat projective model over $\mathbb Z_p$ with such special
fibre and a line bundle extending one of these classes, the section
lifts by $H^1=0$ and base change. Its simple smooth zeros lift
individually. Products of sections give split divisors of any
nonnegative sum of the two degrees for powers of the **same**
degree-one bundle, hence all $d\ge h(h-1)$. Choose the lifted
divisors successively disjoint by small local perturbations in
their base-point-free systems. This last step is over $\mathbb Q_p$,
where the number of distinct points has no residue-field bound.

### 2.3. From local divisors to a single field

Suppose for each large $d$ a rational degree-$d$ line bundle on
$C$ admits the real divisor of §2.1 and a simple split divisor over
**every** finite completion. Then it has a closed point divisor
giving a field as in §1, with the real points in the arc. It can
avoid any fixed finite subset. Here and below the chosen arc can
be shrunk in advance.

For clarity here is a check of the two-section argument of
[Global Factors §5](Wall-Global-Factors.md) in this generality.
For $d\ge 2g+3$ length-four subschemes impose independent conditions.
The closure of the locus of a triple or two doubles has codimension
at least two. Choose a rational section $s_0$ with simple divisor,
by weak approximation at infinity and at the prescribed primes,
including 2 and those ramifying in the fields to avoid. Require
splitting there. Avoid the finite exclusions. At the finitely many
primes ramifying in the splitting field of that divisor choose a
second rational section $s_1$ with simple split divisor locally.
Choose it generally enough that the pair has no base point and
its line misses the codimension-two locus. The directions from
$s_0$ meeting that locus are a proper closed subset.

Outside finitely many primes the morphism to the parameter line
remains finite flat of degree $d$ and all geometric fibres have at
most one double and no worse multiplicity. This follows by spreading
out and the jet incidences, or by spreading the distinct simple
branch points and the étale complement. At the exceptional primes
choose a parameter near $s_0$ if its divisor is unramified there
and near $s_1$ otherwise. Simple points persist in their unramified
local fields. At the listed primes and at infinity stay near $s_0$.
[Hilbert irreducibility with approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
gives an irreducible fibre avoiding the exclusions.

At every remaining prime inertia fixes each reduction. A geometric
special-fibre point of multiplicity $e$ receives $e$ geometric
generic points, by lifting the factor idempotents of the finite flat
algebra over a strictly henselian local base and counting ranks.
Thus nontrivial inertia is a single transposition, tame since 2
was listed. The field discriminant exponent is then one. Finite
inertias generate the normal group since $\mathbb Q$ has no
nontrivial extension unramified at all finite primes by Minkowski.
Transitivity gives $S_d$. Splitting at the ramified primes of the
prescribed compositum gives disjointness by the same argument.

In particular this recovers the pointed specialization used here
by taking $D=O$ rational, using §2.2 at good large primes and
§2.1 elsewhere. It does not need the stronger shrinking-disk
assertion of [Global Factors §4](Wall-Global-Factors.md).

## 3. Controlling primes introduced by a choice

### 3.1. Avoiding codimension two

We use the following elementary version of the two-section trick.
In a rational projective parameter space with linear coordinates
over a localization of $\mathbb Z$, let the generic forbidden
locus have closure of codimension at least two. Suppose outside
a finite set $S$ we require avoidance of a closed incidence on
reduction, with that generic bound, and a good residue parameter
exists at every such prime. At $S$ and infinity allow arbitrary
nonempty local open conditions. We can also impose a dense
Zariski open condition over $\mathbb Q$.

Choose a first rational parameter in the opens and outside the
generic forbidden closure. Its reduction is forbidden at only
finitely many primes outside $S$. Choose a second parameter good
at those primes and general enough that the line misses the
generic forbidden closure. Outside a further finite set the whole
line reduces well and misses the incidence, by properness. At
every exceptional prime use an open neighborhood of a good end
of the line, and at $S$ and infinity stay near the first end.
Weak approximation on the line suffices. The same proof permits
finitely many extra local opens in place of residue requirements.
For a constructible failure condition take its closure in the
parameter space over the localization. Extra vertical components
affect only finitely many primes, where one can instead impose
any verified good local open.

### 3.2. A curve with local points everywhere

Let $V/\mathbb Q$ be smooth projective geometrically integral of
dimension $b\ge2$. In a sufficiently high projective embedding
take a tuple of $b-1$ forms of the same high degree, up to common
scale. We will also use this with the forms constrained to vanish
on a finite subscheme $Z$ of bounded length, reduced in
characteristic zero. In this paragraph work over algebraically
closed constants of characteristic zero with $Z$ reduced.

Outside a locus with closure of codimension at least two, the
intersection is a geometrically integral curve, smooth at $Z$,
with at most one ordinary node and otherwise smooth. Here are
the counts and the irreducibility check.

* At a free point the values cost $b-1$ and failure of full rank
  of the $(b-1)\times b$ derivative matrix costs two. Moving
  the point leaves codimension one. Two different free singular
  points therefore cost at least two. At a prescribed reduced
  point only rank failure is needed, already of codimension two.
  Corank at least two costs at least six on the derivative matrix
  when possible. At corank one the quadratic part of the last
  equation on the two-dimensional tangent kernel is arbitrary,
  so a degenerate quadratic costs one further condition. All
  these counts use simultaneous interpolation of second jets at
  up to two points in addition to $Z$. High projective degree
  separates schemes of bounded length. For example, on an affine
  chart the filtration by polynomial degree grows strictly until
  it generates the finite algebra, then homogenize.
* Positive excess dimension or a multiple component would give
  infinitely many rank failures. Otherwise this is a complete
  intersection, connected by the Koszul resolution and Serre
  vanishing with duality, with globally generated dualizing sheaf
  by adjunction in high degree. A reducible connected curve with
  only one ordinary node would have a separating node between
  two smooth components. Every dualizing differential then has
  zero residue there by the residue theorem on either component,
  so vanishes in the dualizing fibre. This contradicts generation.
  The node argument applies after extension of constants.

The same connectedness and adjunction argument applies to
smooth or singly nodal complete intersections in large
residue characteristic. The needed vanishings and generation
spread out for the fixed degrees. In the unmarked case use §3.1
to choose a smooth curve over $\mathbb Q$ with the above integral
smooth or nodal reductions at every sufficiently large prime.
Indeed the generic failures are contained in the closed incidence
just bounded, after discarding finitely many primes by
constructibility. At large primes a good residue choice exists,
for instance by reducing one fixed smooth section tuple. Increase
the finite list to ensure a smooth residue point on every permitted
curve at the remaining primes by the Weil bound on its normalization,
discarding at most two preimages of a node. The arithmetic genus
is fixed by the complete intersection.

If $V$ has points over every completion, at each of the finitely
many discarded primes arrange a transverse cut at a local point
and at infinity do the same in a specified real patch. Existence
of a nearby point is open by the implicit function theorem. Thus
one obtains a smooth geometrically integral curve with a real arc
in the patch and points at **all** finite places. For dimension
one use the original curve.

### 3.3. One pencil with a split fibre over every completion

Let $C$ be such a curve, with designated real arc $I$. There
exists a rational base-point-free pencil of some degree $a\ge 6$
with simple branching and distinct branch values, with a simple
completely split fibre in $I$ and a simple completely split fibre
over each $\mathbb Q_p$. The parameters of these fibres need
only be local.

First take a high-degree rational line bundle $H$, of degree
$e\ge2g+8$. At almost all primes it has a simple split divisor
by the same argument as §2.2 at degree $e$. At each remaining
prime, choose $O_p\in C(\mathbb Q_p)$. In §2.1 the subgroup
generated by the differences contains an open subgroup and
hence has finite index. A suitable positive multiple of
$[H-eO_p]$ lies in it. Use a common large multiple $m$ of
these finitely many orders, also even for the components of the
real Jacobian. Then $H^m$ has a simple split divisor at all
places, in $I$ at infinity. At the previously good primes use
disjoint perturbations. Put $a=em$. This is the only place
where divisibility is used.

Now vary **both** sections in the space of pairs up to common
scale. Outside a closed locus of codimension at least two
in characteristic zero the following alternatives suffice.

1. The pencil has no base point and at most one fibre worse
   than one simple double.
2. It has one simple common point and after removing it the
   residual pencil has only simple branching with distinct
   branch values.

Indeed dependent pairs have codimension at least two. For
independent pairs, requiring two different parameters to give
bad sections costs at least $2+2-2=2$, by independent evaluation
at the two parameters and the section count in §2.3. A common
subscheme of length two costs four with two dimensions of choice.
At one imposed common point the residual pair varies freely in
$H^m(-P)$, so a bad residual pencil adds at least one to the
net cost one. These are constructible incidences, so taking
closures preserves the bounds.

For sufficiently large $p>a$ both alternatives guarantee a
split member over $\mathbb Q_p$ when they hold in reduction.
In the second alternative the unique base point is rational.
For the moving degree $j=a$ or $a-1$, the geometric monodromy
is transitive and generated by transpositions. In fact quotient
by the normal subgroup generated by inertia at the ordinary
simple branch values. The resulting connected cover of the
line is tame and branched over at most one point. Riemann–Hurwitz
forces degree one. Thus the group is $S_j$ and so is arithmetic
monodromy. The ordered cover is geometrically connected. Its
smooth completion has genus bounded in terms of $a,g$ by
Riemann–Hurwitz, since the degree is at most $a!$ and the number
of branch values at most $2g+2a-2$. The Weil bound gives a
rational point off the branch fibres and off the fibre through
any common point, uniformly for large $p$. The resulting simple
split divisor lifts, even when the pencil itself had a common
point **in reduction**.

Apply §3.1 to pairs. A fixed general pair supplies good residue
parameters for almost all primes. At the finite exceptions take
a section giving the local split divisor already proved to
exist, and likewise at infinity. Require a base-point-free
simply branched generic pair over $\mathbb Q$. This proves
the pencil assertion. Requiring *no* exceptional fibre or
*no* common point at every large prime would have imposed
codimension-one exclusions.

## 4. Getting to the locally soluble curve

Let $X/\mathbb Q$ be smooth geometrically integral of positive
dimension with a specified nonempty real open patch. We may
shrink to an affine neighborhood and take a smooth projective
compactification $\bar X$ in characteristic zero. At all but
finitely many primes there are local points by spreading out,
[Lang–Weil](https://kskedlaya.org/weil-cohom/Weil-cohom-10.html)
and Hensel lifting. There is a number field $b\subset L$ such
that $\bar X$ has points at **every** completion of $b$.

Here are details keeping the adjunctions absolute. At each bad
prime choose a finite local extension supporting a point. Its
Galois closure is solvable by the wild inertia, tame inertia
and residue filtration. The image of $\mathbb Q^{\rm solv}$
under a chosen embedding into $\overline{\mathbb Q}_p$ is dense
there. Indeed its closure inside the algebraic local field
contains $\mathbb Q_p$ and is closed under radicals, by
continuity of the simple roots away from zero and radical
closure of $\mathbb Q^{\rm solv}$. Every finite local Galois
extension is solvable and hence lies in a radical tower.
Approximate a local generator and use Krasner's lemma. Taking
normal closures and a compositum gives a finite solvable Galois
field $E/\mathbb Q$ whose completions at **every** place over
the bad primes contain the required local fields up to isomorphism.

Adjoin an imaginary quadratic field split at these primes,
chosen by weak approximation. In the new Galois compositum
$E'$ complex conjugation fixes no place above them, since it
interchanges the two quadratic places. Take $b$ to be its
fixed field, meaning $(E')^{\langle c\rangle}$ for the chosen
complex conjugation $c$. Thus $b\subset L$, and the completions
in question are unchanged since the decomposition groups for
$E'/b$ there are trivial. Real places work by the real patch.

Apply §3.2 to the Weil restriction of $\bar X_b$ from $b$ to
$\mathbb Q$, a smooth projective geometrically integral variety
since geometrically it is a product. Prescribe the patch in the
factor given by our embedding of $b$. We obtain $C,I$ as in
§3.3. A point in $I$ over any real number field $H'$ gives
a point of $X$ in the patch over $bH'$, by evaluation of
$b\otimes H'\to bH'$ in the chosen embeddings.

## 5. One solvable group and moving divisors of coprime degrees

Fix the degree-$a$ map $C\to\mathbb P^1$ from §3.3. For each
prime $\ell\mid a$ let $m_\ell=\ell^{v_\ell(a)}$ and take
$P_\ell$ a Sylow $\ell$-subgroup of $S_{m_\ell}$. Use the grid
and group
\[
  \Omega=\prod_{\ell\mid a}\{1,\dots,m_\ell\},\qquad
  W=\prod_{\ell\mid a}P_\ell
\]
with the coordinatewise action. This is a single nilpotent group
on $a$ slots. Let $Y^\circ$ be the quotient by $W$ of the ordered
configurations of $a$ **distinct** points of $C\times\mathbb A^2$.
The $C$-coordinates can repeat. The action is free, the quotient
is smooth geometrically integral and the map to it is a finite
étale $W$-torsor. Let $Y$ be a smooth projective compactification.
The images of configurations in $I\times\mathbb R^2$ form one
connected open real patch $U$. Ordered configurations there are
path connected since removing finitely many points does not
disconnect this open three-manifold. A point in $U$ over a real
number field lifts to an ordered configuration over a real
Galois extension with group a subgroup of $W$, by the torsor
action and the fact that the entire fibre is real.

Take the following covers of the parameter line on the open of
simple fibres, and take their smooth projective completions.

* $B_0=C$, of degree $a_0=a$.
* $B_\ell$ selects an ordered injection of $m_\ell$ slots into
  the fibre, modulo $P_\ell$. Its degree is
  \[
           a_\ell=\binom{a}{m_\ell}\frac{m_\ell!}{|P_\ell|}.
  \]

The covers are geometrically connected by the $S_a$ monodromy
of the pencil. The degrees have gcd one. Indeed $a_\ell$ is
prime to $\ell$ by the Sylow order and the coefficient of
$T^{m_\ell}$ in $(1+T)^a$ modulo $\ell$, equal to
$a/m_\ell$ modulo $\ell$. This uses the same count as
[Sparse Degrees §3](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/sparse-degrees.md).
Here all the covers map to **one** $Y$.

For $B_\ell$, if the selected entries are $x_j$, put in grid
slot $\omega$ the pair
\[
                 (x_{\omega_\ell},\,c_{\widehat\omega_\ell}),
\]
where the hats omit that index and the $c$'s are distinct
rational markers in $\mathbb A^2$ indexed by the remaining
coordinates. Entries really are distinct, and changing the
selection by $P_\ell$ changes the list by $W$. For $B_0$ use
one $x$ everywhere and distinct markers in every slot. The
resulting maps to $Y$ extend over the complete curves by
properness. To make them disjoint closed immersions, replace
$Y$ by $V=Y\times\mathbb P^N$, using their graphs with projective
embeddings in pairwise disjoint linear subspaces of a large
$\mathbb P^N$. Use the inverse image of $U$ as patch, still
connected.

For a simple parameter $t$ let $Z_j(t)$ be the **whole** fibre
on the embedded $B_j$ and put
\[
       Z(t)=\coprod_j Z_j(t),\qquad D(t)=\sum_j n_j Z_j(t),
       \qquad \sum_j n_j a_j=1,\quad n_j\in\mathbb Z .
\]
The degree of $Z(t)$ is fixed. At every finite place there is
a local open of $t$ where $Z(t)$ is completely split. At the
real place take $t$ near a fixed real parameter $t_*$ with
all $a$ points in $I$. All marks then lie in the desired
connected patch. Away from a **fixed** finite set of primes
the disjoint embedded curves have smooth models, and their
maps are finite flat of the same degrees. Thus for any rational
$t$, using its integral projective coordinate, the special
fibre of the closure of $Z(t)$ is curvilinear, even at a
collision. It is a disjoint union of divisors on smooth curves.
This is the reason for retaining the graphs.

## 6. Cutting through the marks without a circular prime list

We construct a smooth projective geometrically integral curve
$C'$ in $V$ through $Z(t)$ carrying $D=D(t)$, with the local
properties of §2. The order of choices matters.

**First fix the cutting degree.** Use the tuple of §3.2,
constrained to contain the marks, in a sufficiently high common
even degree. At $t_*$ require the real cut to have a smooth
circle through all the marks in the patch. To see that one can
do this, place the finite set in a coordinate ball in the patch
by taking a small smooth neighborhood of an embedded tree.
There is an embedded circle through the set inside the ball,
obtained by a diffeomorphism moving a finite set of points.
Use a radial equation and transverse coordinates, with a smooth
cutoff outside a tube. Approximate in $C^1$ on the real variety
by homogeneous forms divided by the corresponding power of the
sum of squared coordinates, as in
[the sparse audit §2](Audit-sparse-degrees.md). One can use
polynomial approximation on a box after the embedding by the
normalized quadratic monomials and smooth extension. Subtract
small interpolation corrections at the finite set using fixed
interpolants raised to the common degree by the same denominator.
The transverse circle persists and contains the marks by local
uniqueness. Interpolation varies continuously for nearby $t$,
so the same degree works throughout a real neighborhood. Increase
the degree as needed for the jet, adjunction and vanishing
conditions of §3.2. This fixes the arithmetic genus $g'$ before
choosing any new local splitting requirements.

**Next fix a finite set $S$.** Include the model exceptions of
§5 and §3.2, all primes up to $c(g')$ of §2.2, and enough small
primes for the following uniform assertion. For every $p\notin S$
and every residue parameter there exists a tuple of the fixed
degree containing its marks with smooth curve intersection
over $\mathbb F_p$. Here smoothness is geometric, and the tuple
itself is rational over $\mathbb F_p$.

Indeed the linear conditions of containing the marks have
constant rank, by bounded-length interpolation and flatness.
Off the marks the single-singularity count of §3.2 gives a
proper bad locus. At each geometric marked point the marks
are curvilinear. Locally at a point of length $r$ their ideal
in regular parameters has form
$(z_2,\ldots,z_b,z_1^r)$ with $b=\dim V$, since they are
divisors on a smooth embedded curve. Hence $b-1$ independent
gradients are possible, also for $r>1$, by interpolation
modulo the intersection of this ideal with the square of the
maximal ideal. Failure at any mark is a proper condition.
Thus the geometrically smooth choices form a nonempty open
in each parameter fibre. There is a **uniform** degree bound
for an equation cutting out a proper hypersurface containing
the bad choices in each fibre. For instance, over the parameter
line the linear systems form a projective bundle. The incidence
of a rank failure somewhere on the projective $V$ has closed
image. Trivialize on finitely many affine charts of the base,
take finitely many homogeneous generators of the image ideal,
and in each fibre use one that does not vanish identically.
For $p$ larger than the maximum degree a nonzero polynomial
cannot vanish on every vector over $\mathbb F_p$. All this
precedes the choice of $t$. The same interpolation gives a
lattice of sections reducing onto the constrained residue
space, by surjectivity of evaluation on the finite flat marks.

**Now choose rational $t$.** By weak approximation take it in
the indicated real neighborhood with all marks split over
$\mathbb Q_p$ for $p\in S$, avoiding the branch parameters.
The support is reduced in characteristic zero. At primes
outside $S$ where marks collide, of which there are only
finitely many for this $t$, impose the verified smooth
residue cut. In particular we do **not** claim codimension
two for rank failure at a nonreduced marked point.

**Finally choose the rational tuple.** Use §3.1 and the
characteristic-zero codimension bound of §3.2 for the now
fixed reduced support. Require smoothness in characteristic
zero and the real open just constructed. Outside $S$ the
required reductions are geometrically integral, smooth at
the marks, and at worst singly nodal away from them. To be
precise, take the closure of the generic bad locus. Outside
a finite set its complement suffices by constructibility, and
good choices outside that closure exist by reduction of a
single generic good tuple. At *any* further exceptional prime
outside $S$, including the collision primes, impose instead
the smooth residue cut proved above. Thus no extra prime ever
requires splitting of the marks. The models are flat at these
primes by the complete-intersection dimension criterion
(the uniformizer followed by the equations is a regular
sequence locally on the intersection). Each marked divisor
extends as a Cartier divisor there since the marks are
finite flat in the relative smooth locus of a curve.

On this $C'$ the bundle $\mathcal O(dD)$ works at infinity
and at $S$ by §2.1. Elsewhere it works by §2.2 since
$\mathcal O(D)$ extends and has degree one. The threshold
for $d$ is simultaneous at **all** primes. Apply §2.3 on a
real arc in the patch. This proves the following unconditional
point statement [proof-review].

> For every $X$ and patch as in §4 and all sufficiently large
> $d$, with any admissible signature having a real place,
> split list and disjointness requirement as in §1, one such
> field $H$ suffices. From **each** real embedding of $H$ one
> obtains a point of $X$ in the patch over the compositum of
> a fixed $b\subset L$ and a real Galois extension of the
> embedded $H$ with group a subgroup of the fixed $W$ of §5.

The threshold, $b$ and $W$ may depend on the request. The
point follows by projecting into $U$, lifting the configuration,
taking any coordinate on $C$, and using §4. The lift is relative
to $H$, so it still needs justification for $M$.

## 7. Returning to the actual field operations

### 7.1. Two lists, with no assumption of relative radical closure

Enumerate simultaneously the requests of §4 with basic real
patches, and the sublist of requests with a $\mathbb Q(i)$-point.
Use separate entries for the latter. All requests are countable,
using rational boxes in affine charts. For the first list use §6.
For a sublist entry we can avoid the relative $W$-step altogether.

Indeed the Hilbert square of a smooth projective compactification
has a rational point from the conjugate pair or, at a rational
point, a rational double with rational tangent direction. It
belongs to the component meeting the patch of two distinct real
points in the request, by [Sparse Degrees §§2.1–2.2 and the
audit](Audit-sparse-degrees.md). Cut a smooth geometrically
integral rationally pointed curve through that point with a
real arc in the patch on the same component. Apply the pointed
case of §2. Each real embedding now gives a point of the original
request by at most a positive quadratic step.

For each entry choose a larger allowed degree beyond the threshold
of the construction, imposing its prescribed signature and prime
list, and avoiding the prescribed normal field and all earlier
ones as in §2.3. Let $F$ be generated by $L$ and any one real
embedding of each field, closed under positive square roots
and real roots of the two-real-root trinomials of §1.

For a smooth geometrically integral affine variety over $F$ with
an $F(i)$-point, the sublist already gives $F$-points in every
nonempty real open patch. Descend the equations and point to
a number field $k\subset F$ and $k(i)$, respectively. Enlarge
$k$ by a square root positive at our place, with radicand
negative at the other real places of the old field, by weak
approximation. The enlarged field stays inside $F$. Every
real embedding of it lies over our original place. The Weil
restriction to $\mathbb Q$ has a real patch with the requested
condition on our factor, and a $\mathbb Q(i)$-point since
$k\otimes\mathbb Q(i)=k(i)$ for the enlarged real $k$.
Evaluation back at our embedding gives the assertion.
This is the descent in [the audit §4](Audit-sparse-degrees.md).
If shrinking is needed one must keep the specified point as
well as the real patch. The affine varieties used below work
without shrinking.

### 7.2. Cyclic steps first, general steps second

Use the labelled-pair surface of
[Sparse Degrees §5](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/sparse-degrees.md)
([proof-audited](Audit-sparse-degrees.md)). For an étale
$F$-algebra $T$ of odd prime dimension $p$ with a chosen real
embedding, the unknown is a monic quadratic $g$ over $T$ with
\[
     \chi_x(X)=N_{T/F}g(X)=X^{2p}+aX+b,\qquad
        x=X\bmod g\ \text{in }T[X]/g.
\]
Remove the discriminant zero locus, allowing $a=0$. This is
a smooth geometrically integral affine variety by the ordered
complete intersection and free pair swaps. Its real patch
assigns both real roots of $X^{2p}-X-1$, and of nearby
members, to the designated pair. Each other real slot takes
one nonreal conjugate pair, and each two conjugate slots take
two upper roots together and their conjugates. On the patch
$ab\ne0$ and the characteristic support is **exactly**
$\{0,1,2p\}$. The substitution $X=(-b/a)Y$ gives
$Y^{2p}-uY+u$ with $u=a^{2p}/b^{2p-1}$. It preserves the two
distinct real roots. This is an allowed step in $F$.
For the full toolkit, the positive-root version is
[Roots.lean](../../Pptc/Algebraic/Trinomial/Roots.lean#L190)
[Lean], with $D>0$, constructible coefficients and a nonzero
polynomial. Reflect a negative root, changing the linear
coefficient in even degree. The power-law constructor is in
[Defs](../../Pptc/Defs.lean#L244). The absolute solvable
adjunctions use [RealRoots](../../Pptc/Algebraic/Solvable/RealRoots.lean#L54)
[Lean] for a nonzero rational polynomial with solvable Galois group.

Suppose $T/F$ were a real cyclic extension of odd prime degree.
Then $T(i)/F(i)$ is Kummer since $\mu_p\subset L(i)$.
If $w^p=c$ generates it, $g=X^2-w^2$ has norm $X^{2p}-c^2$.
This gives the required $F(i)$-point, even though it is outside
the chosen real patch. By §7.1 we obtain an $F$-point **in**
the patch. Either real trinomial root $\rho$ in original
coordinates is now in $F$. Its quadratic vanishes in the
designated embedding, hence in $T$ by injectivity. Every
conjugate quadratic would vanish there, contradicting
separability. This excludes such extensions. Real quadratic
extensions are already excluded by positive square roots.

Now a real $W$-lift in §6 is available. Composing its finite
real Galois field with $F$ gives a real Galois extension of
$F$ with group a subgroup of the nilpotent $W$. A nontrivial
such group has a cyclic quotient of prime order, just
excluded. Also $b\subset L\subset F$. Thus every first-list
request has an $F$-point in the patch. The Weil restriction
argument of §7.1 without the complex point now gives this
for every smooth geometrically integral affine request over
$F$ with a real patch.

Finally let $\alpha$ be any prescribed real algebraic number,
$e=[F(\alpha):F]$, and take $T=F(\alpha)\times F^{p-e}$
for an odd prime $p\ge e$ with the given embedding of the
first factor. The same surface and real-root argument force
$e=1$, since otherwise at least two conjugate quadratics
would vanish. Equivalently, one may use the rational input
algebra with a label for each conjugate, padded by copies
of $F$, and the trace formula of Sparse Degrees §6. For a
chosen real root $\rho$ of $G=\chi_x$, the element
\[
     \frac{(G(X)/(X-\rho))|_{X=x}}{G'(\rho)}
\]
is the idempotent selecting just that root, as evaluation on
the distinct roots shows. The trace of multiplication by it
times the input label gives the designated conjugate. This
uses only linear algebra in the presented algebra. No target
value is needed as an input coefficient. This proves §1.

The earlier [Global Factors §6](Wall-Global-Factors.md)
construction directly supplies offset settings in full $P$.
The argument here changes the auxiliary construction and
does not transfer an offset to $M$. It leaves actual acquisition
of the prescribed squarefree-discriminant fields open. In
particular the local split fibres of §3.3 are not a global
split fibre, and the degree-$d$ field in §6 is generally
nonsolvable.

## 8. Failure controls [exact]

Run [the replay](scripts/WALL_squarefree_trinomials.mjs) with
`node notes/algebraic/scripts/WALL_squarefree_trinomials.mjs`.
It uses integers, finite sets and polynomial quotients.

* On a $4\times3$ grid the order-24 group gives cover degrees
  $12,1485,440$ with $1485-440-87\cdot12=1$. The script
  tests all injection classes, including that a changed
  representative gives the same orbit. Dropping the markers
  gives nontrivial stabilizers.
* For every subset of transpositions on five letters, in a
  fixed order, take the inverse product as exceptional
  permutation. All 728 transitive choices among 1,024 give
  $S_5$. With two exceptions the cycle types of $(x^2-1)^2$
  instead give a transitive order-eight group on four letters.
* On the rational nodal curve obtained by identifying zero
  and infinity, all 22 nonzero gluing ratios over $\mathbb F_{23}$
  occur as signed products of both eight and nine distinct
  nonzero roots. The single-component residue equation allows
  a nonzero opposite pair, while separate component equations
  force zero. At a mark on a threefold over $\mathbb F_5$,
  two gradients fail independence in $745/15625$ cases for a
  reduced point and $145/625$ for a length-two curvilinear
  mark. This tests the different treatment of collision primes.
* For the endpoint use the sextic and cubic label from the
  [S110 digest](ledger/digests/02_claude_core_status.md#L1031),
  checking them anew. In the basis $1,y,y^2$ with
  $y^3+y^2-2y-1=0$ the recovered pair is
  \[
    g=X^2+(-3+y+2y^2)X+3-3y-y^2 .
  \]
  Indeed in the sextic algebra with generator $x$ the script
  verifies the cubic for
  $y=(623-7x+91x^2-21x^3+24x^4+20x^5)/581$,
  the six-element basis given by the cubic basis and its
  multiples by $x$, and $g(x)=0$. The characteristic
  polynomial of $x$ is $X^6+49X-49$, support $\{0,1,6\}$.
  The cubic norm of $g$ agrees independently at seven arguments,
  hence identically. The derivative is a unit, and strict
  convexity, growth and the sign at zero give two real roots.
  Both belong to the same quadratic label since the cubic is
  totally real. The projector trace after clearing the derivative
  recovers every power-basis element and the label $y$ in a
  second copy of the algebra. Omitting the constant
  $49$ in the divided difference breaks the readout.

These checks do not certify the arithmetic geometry in §§2–6.
In particular review §3.2 on the singular section locus, §3.3
on the residual map in reduction, and §6 on uniformity before
specializing the marks.
