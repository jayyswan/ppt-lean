# Joining local matches into a global factor

2026-12-29 UTC · Codex · Fronts 4–5 · full $P$

## 0. Relevance and failure tests

The target in [Available factors §9](Wall-Available-Factors.md)
is to obtain one global available scalar, starting with a
prescribed separable monic rational polynomial $f$ with a
real root. There are three separate tests.

1. For the original fixed pencil, do all the specified local
   simple roots of the quadratic equation belong to one
   **irreducible** global factor after a common preparation?
   Test the ordered hypersurface for geometric integrality
   after the quadratic substitution. A disconnected cover
   could separate the local branches even before specialization.
2. Can one get one global offset helper for every input with
   controlled inertia **at every prime**, split at any finite
   list, and with every conjugate usable over the reals?
   Replace the fixed weight pencil by a common scalar multiplying
   the input generator and solve the weights linearly in its
   square-root algebra. The singular configuration with all
   slopes zero should give a smooth rational point upstairs.
   The tests are failure of independence of the square classes,
   a local obstruction to split divisors in the required
   linear system, and unavoidable extra ramification outside
   a prescribed finite set.
3. Can local witnesses over an auxiliary field that is **already
   available** be joined even if different embeddings of the
   field work at different primes? Test the sign changes
   on all embeddings together. A simultaneous obstruction
   would give a way to certify global squares without matching
   the local labels. If there are always derangements when
   the squares fail, this gives a positive global test.

These are uniform questions about actual root acquisition.
An irreducible polynomial over the data field is not by
itself a constructible factor. Keep the acquisition cost
separate. Within one hour of compute check the local moment
construction, the signed lifting test and an actual
coefficient-to-offset endpoint. A failure of a required
rank, of the local labels argument or of the inverse
is a failure of the proposed chain. No degree census.

For §8 check the single-slot inference both at a good
prime and at a deliberately collided prime. Test the
splitting prescription for a cyclic helper and the
fixed-vector descent on the elementary groups of order
four. A collision at a good prime, incompatible local
requirements, or a missing complementary subgroup would
invalidate the corresponding proof step. In the same
compute budget check that a real square-norm control
actually yields the signed half product, including
its derivative and the power basis inverse.
For (11)–(13) also test the denominator valuations at
ordinary and dyadic places, the branch count and the
odd common pole discarded by taking ratios. A multiple
branch, denominator cancellation at a test prime or loss
of the ratio identity would defeat the substitution.

## 1. What globalizes [proof-review]

There are two global factor constructions for every such
$f$ of degree $n\ge11$, and separate tests that actually
give a drawing. All use the full $P$ model.

**For the direct rational point problem start at §8.4.**
Equation (11) gives one even integral polynomial $G$ of
degree $2nk$, $k$ the next even integer above $n$. For
every rational $z$, one rational square $G(z)$ is
equivalent to all the required square ratios in the
input algebra. Any finite rational point of $W^2=G(Z)$
gives all real roots by a signed offset construction.
This works with mixed signature and reducible inputs.
There are affine points in every completion. The only
guaranteed rational points are at infinity.

The alternative (13) has genus just $n$. It uses a
real cyclic helper, with infinitely many eligible
fields of arbitrarily large 2-power degree for the
odd symmetric targets of §6. A point of sufficiently
large coordinate degree in one of those fields gives
all the settings by conjugation. The checking primes
are fixed before the field, even for even class number.
This still leaves the global point problem.

* **Keep the old equation.** On the fixed rational pencil
  of [Iterated preliminary](Wall-Iterated-Preliminary.md),
  one may choose the common preparation so that the local
  branches from [Available factors §9](Wall-Available-Factors.md)
  are all branches of **one irreducible factor** over
  the prepared solvable field. This is true even after
  any preassigned finite extension of constants. The
  degree is at least $n!$. The result applies to arbitrarily
  small open neighborhoods of the prescribed local solutions.
* **Control every prime.** Allow $n+1$ fixed rational metrics
  and choose weights by linear algebra. There is a single
  irreducible rational scalar polynomial of **any sufficiently
  large degree** $d$. Every root supplies an exact offset
  match for the same input. Its roots are all real and it
  splits completely at any prescribed finite set of primes,
  including 2 and the entire input discriminant if desired.
  At every other finite prime the inertia group on its
  roots is trivial or generated by a single transposition.
  The splitting field can avoid any prescribed finite
  Galois field. Over its real quadratic discriminant field
  it is unramified everywhere with group $A_d$.
* **Use an available helper.** The local sign test of §7
  allows different choices of the helper root at different
  primes. Under the stated even symmetric action these
  choices can be joined into global square witnesses up
  to an available twist. This gives an actual acquisition
  when the helper is available and the test passes.

The first two assertions give global factors carrying all
the settings. They do **not** by themselves make a root
available in $P$. In the second construction the symmetric
group is forced by irreducibility and the local restrictions,
so even allowing arbitrary solvable steps and bounded
degree steps cannot in general complete that construction.
Neither the sign test nor the norm tests guarantee a
passing available helper for every input.

## 2. One irreducible factor for the original pencil [proof-review]

Use the ordered hypersurface of
[Offset hypersurface §§2,4,5](Wall-Offset-Hypersurface.md),
formed by the affine orbit of the marked slopes on the
fixed weight line and the degree-$(n-3)$ polynomial change.
Write $\Psi(z_1,\ldots,z_n)$ for a reduced defining equation
in **ordered roots**. This hypersurface is geometrically
irreducible. Indeed the ordered selection cover is irreducible,
and so is the cover selecting independent polynomial
preimages, by §2.1 there. Its affine-invariant image is
stable under all permutations. Thus $\Psi$ is homogeneous
and symmetric after scaling. The alternative sign character
would force all the diagonal factors, which is impossible.
It equals the coefficient equation $\Phi$ in elementary
symmetric coordinates up to a scalar. In particular use
$D=\deg\Psi$, the weighted degree of $\Phi$.

Take any number field $F$ as in the previous preparation.
In $K=F[X]/f$ take a general
$t=\sum_{i=0}^{n-1}a_i X^i$. Then
\[
       R(a,\lambda)=\Phi(\chi_{t+\lambda t^2})
               =\Psi((t_i+\lambda t_i^2)_i)                       \tag{1}
\]
is **absolutely irreducible** in $(a,\lambda)$. Its degree
in $\lambda$ is exactly $D$, since the leading coefficient
is $\Psi((t_i^2)_i)\ne0$ by dominance of coordinate squaring.
Over algebraically closed constants the slot evaluations
$t_i$ are independent linear coordinates. Invert $\lambda$
and start with the integral ring of $\Psi(z)=0$ with this
independent Laurent variable adjoined. The substitution
in (1) amounts to adjoining the $n$ square roots
\[
                         (1+4\lambda z_i)^{1/2}.
\]
They are independent over the fraction field, by the
distinct simple zeros at $\lambda=-1/(4z_i)$ for general
nonzero distinct slots. The resulting algebra is finite
free with the usual squarefree monomial basis, hence
injects into its generic field and is integral. The inverse
substitution uses $2\lambda t_i+1$ as the signed radical.
There is no removed factor $\lambda$ because the constant
coefficient is $\Psi(t)$.

On the generic hypersurface the map to the projective
marked curve $C$ from the weight line is dominant by
construction and rational by uniqueness of the normalized
change. This gives $D\ge\operatorname{gon}(C)\ge n!$.
For the first inequality, cut with a general affine
two-plane, taking an irreducible curve component on which
the map moves. One may instead take a two-plane through
a smooth point of nonzero differential, transverse to
the hypersurface with tangent line mapping nontrivially.
The component has degree at most $D$, so its normalization
admits a pencil of degree at most $D$. To pass a pencil
down a finite map of curves, push the fibres forward as
divisors. They remain linearly equivalent by the norm of
functions and cannot all be the same since their preimages
would have finite support. The second inequality is
[Inverse hypersurface §6](Wall-Offset-Inverse-Hypersurface.md)
for this fixed general line with $N\ge5n$.

The good recovery open is nonempty in (1). Its complement
has lower dimension, so a general $a$ has **all** solutions
on the good open. At the prescribed places use the local
simple roots and compatible input elements of
[Available factors §9](Wall-Available-Factors.md).
The implicit function theorem gives nonempty open boxes
in the coefficients $a_i$ retaining those branches.
By [Hilbert irreducibility with weak approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
we can impose those boxes and specialize preserving
irreducibility over any prescribed finite extension of
$F$. One uses the generic degree with that extension
adjoined as constants. Thus the roots at all these places
are images of a single abstract algebraic number under
possibly different embeddings. The real image gives all
settings by the rational inverse of the original pencil.
In particular no finite list of open local conditions of
this kind can **force** a small factor, although special
members of the boxes might have one.

## 3. A smooth rational point behind the collapsed matching [proof-review]

To control all primes change the target family. In particular
this part does **not** keep the original weight line. Take
$k=n+1$ and fix, independently of $f$,
\[
                p_j=j,\qquad Q_j(Y)=(Y-j)^2+3j^2 .
\]
Use the input algebra $K=\mathbb Q[X]/f$ and $t=X+c$ for
a rational $c$ chosen below. With **one scalar** $u$ put
\[
              z=t+ut^2,\qquad y=u z,\qquad
              w_j^2=Q_j(y)\quad\text{in } K.                     \tag{2}
\]
The last equations in coefficients define an affine curve
over the $u$-line. Over split constants its radicals have
radicands $Q_j(u t_i+u^2t_i^2)$ for all pairs $(i,j)$.
First take the four roots $\xi$ of $Q_j(V+V^2)$. They are
distinct, nonzero and disjoint between metrics, since the
critical value $-1/4$ is real while the branch pairs of
the $Q_j$ are disjoint and nonreal. The roots in $u$ are
$\xi/(x_i+c)$. Avoid the finitely many $c$ making a
denominator zero or two such values equal. This can be
tested by degree and squarefreeness of the norm product
in $\mathbb Q[u]$ without knowing an input root.

Each radicand now has a private simple zero. All signs
are independent geometrically, so the cover is integral
even over algebraically closed constants. Let $C$ be the
smooth projective model. The point
\[
                         O:\quad u=0,\quad w_j=2j
\]
is rational and smooth, since every radical is a unit
there. Although the slopes all coincide at $O$, the
map to $u$ is étale there. Thus every completion has
arbitrarily close nonsingular points with distinct slopes,
even at the primes dividing the discriminant of $f$.
This is an assertion over the local fields themselves.
It requires no smooth reduction of $C$ at those primes.

**How the point gives a drawing.** In $K$ extended to
the field of the point solve the single algebra identity
\[
                     \sum_j a_j(y-p_j)/w_j=0.                     \tag{3}
\]
It is $n$ linear equations in $n+1$ weights. On a nonempty
open the kernel is a line and every weight is nonzero.
Indeed in slot coordinates the maximal minors have
determinant terms belonging to distinct characters of
the independent signs. No cancellation is possible.
The same argument appending any constant sign row
excludes vanishing leading coefficient of the full
offset product.

There is exactly one killing sign row up to reversal
at each selected slope, with a nonzero derivative in
the slope variable at fixed weights. For this, append
to the slot matrix a second copy of row $i$ multiplied
entrywise by coefficients $b_j$. For a pair of columns
$j,l$ used by these two copies, the two determinant terms
combine with multiplier $\pm(b_l-b_j)$. The remaining
terms for different assignments or different unordered
pairs have distinct sign characters. Take $b_j$ to be
nonconstant signs for the first assertion and
\[
            b_j=\frac{3j^2}{(y_i-j)Q_j(y_i)}
\]
for the derivative. These rational functions are distinct.
All claims hold simultaneously off a finite set on $C$.
Also exclude poles, $u=0$, centres, branches and all
collisions among the $y_i$ or $z_i$.

The monic degree-$n$ characteristic polynomial $\chi_y$
divides the cleared homogeneous offset product of degree
$k2^{k-1}$, and its slots are simple in that product.
For a real point all real input slots give real signed
readings. Use the guarded offset construction of
[Projective offsets §2](Wall-Projective-Offsets.md) under
[the actual constructors](../../Pptc/Defs.lean). In each
frame the tangent is preserved by pulling the guard arc
back, offsetting by the negative signed weight and restoring
the frame. Remove the guard, cut by the vertical axis and
use the second circle to recover the slope. Express $X$
in $1,y,\ldots,y^{n-1}$ by linear algebra. Its evaluation
on each real reading recovers the prescribed root.
The only missing acquisition is the field of the point
on $C$. Section 5 makes $u$ alone generate it.

## 4. Uniform split divisors near a rational point [proof-review]

Let $C/\mathbb Q$ be **any** smooth projective geometrically
integral curve with $O\in C(\mathbb Q)$, of genus $g$.
Write $|dO|$ for the complete linear system of effective
divisors linearly equivalent to $dO$. We need the following
two facts for all sufficiently large $d$.

* At the real place there is a simple divisor consisting
  of $d$ real points in any fixed open arc on the component
  of $O$. The threshold may depend on the arc.
* At **each** finite prime $p$ there is a simple divisor
  consisting of $d$ rational points over $\mathbb Q_p$
  in an arbitrarily small neighborhood of $O$. A single
  threshold depending only on $g$ works for all finite
  primes and all the neighborhoods.

For $g=0$ both are immediate. In general use the
Abel map $P\mapsto[P-O]$ into the Jacobian. We require
the sum to be zero. Because $O$ is rational, vanishing
of the divisor class gives the required section over
the local field, also by linear algebra on sections.

**Real place.** This is the compact torus argument of
[Sparse degrees §2.3](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/sparse-degrees.md)
([audit](Audit-sparse-degrees.md)). The evaluations of
regular differentials on any open arc span the dual
space, so sums of $g$ points of the arc cover a ball
in the identity component. Sufficiently many copies
of that ball cover the entire compact connected torus
by lifting to the universal cover. Use extra points
for the remainder modulo $g$. Reserve three submersive
blocks of $g$ points, compensating their sums with
the other blocks. For any pair of coincident coordinates
one may vary one and compensate in a reserved block
disjoint from the pair. Thus every diagonal has empty
interior in the resulting smooth local fibre. Avoid them
all and any fixed finite set of points.

**Finite places, first the power sums.** Put $r=2g-1$.
We claim that for all sufficiently large $d$, uniformly
in $p$, there are $d$ elements $v_i$ of $\mathbb Q_p$
with
\[
           \sum_i v_i^a=0\quad(1\le a\le r)                       \tag{4}
\]
such that deleting **any two** entries still leaves a
Jacobian of rank $r$. The Jacobian has columns
$(a v_i^{a-1})_{a=1}^r$.

For $p>r+2$ solve (4) first modulo $p$ with
$b=r(r+1)/2+1$ entries. There is a nonzero solution
by Chevalley–Warning. Indeed the product over $a$ of
$1-(\sum v_i^a)^{p-1}$ summed over all tuples is the
solution count modulo $p$, and every monomial has a
variable of degree less than $p-1$, making that sum zero.
Concatenate $r+2$ scaled copies so one designated nonzero
coordinate has $r+2$ distinct nonzero values. Pad with
zeros. The Vandermonde determinant gives the required
rank even after any two deletions. Hensel lifting using
one invertible minor preserves all these rank tests.

For each of the finitely many smaller primes start with
the block $1,\ldots,r$. Its Jacobian determinant $\Delta$
is a nonzero integer. Repeat the block $p^{2v_p(\Delta)+2}$
times and pad with zeros. All sums have valuation greater
than $2v_p(\Delta)$. Multivariate Hensel lifting in the
first block alone solves (4). At least three untouched
blocks remain, giving the rank condition. Taking the
maximum of the displayed lengths proves uniformity.

**Moving to the curve.** Take a local parameter $s$ at
$O$. In additive logarithm coordinates near zero on
the Jacobian the Abel map has independent coordinate
series of the form
\[
             F_i(s)=s^{e_i}+O(s^{e_i+1}),\qquad
                    1\le e_1<\cdots<e_g\le 2g-1 .
\]
Indeed its differentials are a basis of regular
differentials on $C$. Row-reduce the expansions and
integrate, using the canonical divisor degree $2g-2$.
For this local logarithm it suffices to integrate closed
invariant differentials in a small coordinate polydisk.
The convergent primitives add under the group law by
invariance and vanish at the origin. On a sufficiently
small open subgroup the inverse function theorem makes
them injective. This uses characteristic zero and works
also at bad reduction by shrinking the disk.

Set $s_j=\epsilon v_j$. The equations
$\sum_j F_i(\epsilon v_j)/\epsilon^{e_i}=0$ extend analytically
to $\epsilon=0$, where they are a subset of (4). They
have full row rank even after deleting any two columns.
By the local implicit function theorem take nonzero
$\epsilon$ arbitrarily small and retain these rank
conditions. Varying either of two coordinates freely
and compensating in other columns excludes every
diagonal, just as at infinity. This proves the asserted
uniform splitting. In particular, increasing the list of
places after choosing $d$ causes no circular degree cost.

## 5. Two sections control all the remaining primes [proof-review]

**Specialization lemma.** In §4 fix the real arc and a
nonconstant rational function $u$ on the curve. For every
sufficiently large $d$ there is a degree-$d$ closed point
$P$ defined by a divisor in $|dO|$ such that

1. all geometric points lie on the real arc, avoiding
   any specified finite set, with distinct finite $u$ values,
2. the field $\mathbb Q(P)=\mathbb Q(u(P))$ splits
   completely at an arbitrary finite list of primes, with
   the points arbitrarily close to $O$ at those places,
3. its **field discriminant is odd and squarefree**.

The list of primes and the finite exclusions may be
chosen after $d$. The normal closure can be required
linearly disjoint from any prescribed finite Galois field.

*Proof.* Take $d\ge2g+3$ satisfying §4. In the projective
space $|dO|$ the sections vanishing to order at least
three somewhere, or to order at least two at two
different points, form a locus with closure of codimension
at least two. Indeed subschemes of length through four
impose independent conditions by Riemann–Roch. A triple
costs three conditions with one point moving, and two
doubles cost four with two moving. Sections having two
different points with the same $u$ are also contained
in a proper closed subset, since the pairs vary in at
most one dimension. These counts concern the curve
itself and are independent of any singular plane model.

Choose a rational section $s_0$ with simple divisor,
avoiding all excluded points and repeated $u$ values,
split as required over the reals and at the specified
primes, including 2. This follows by §4, openness of
these local conditions and weak approximation in the
linear system. Its finite reduced zero scheme is a
product of number fields. Only finitely many primes
ramify in its splitting field. At each of those primes
require a second section $s_1$ to have a split simple
divisor over the completion. Again §4 works **at the
same degree**. Choose $s_1$ rational with these conditions
and generally enough that it avoids the zeros of $s_0$
and their pencil misses the codimension-two bad locus.
Lines through the good point $s_0$ meeting that locus
are a proper closed subset of the lines through it.

The pencil is a morphism $C\to\mathbb P^1$ of degree
$d$ with only simple ramification and no two ramified
points above the same parameter. Outside finitely many
primes the same fibre multiplicity statement holds
over the algebraic residue fields. Spread out the smooth
projective curve and the base-point-free pencil over a
localization of the integers. The bad jet and double
point incidences above have empty generic fibre, hence
their constructible images in the base are finite.
Enlarge this finite list to include 2 and all requested
places.

At each exceptional prime choose a parameter close to
$s_0$ if its divisor is unramified there, and close to
$s_1$ otherwise. At the requested primes always use
$s_0$. The unramified condition is open at a simple
divisor. Each point lifts uniquely under small perturbation
in its finite unramified field by Hensel's lemma. Thus
after the pencil has been selected there is still a
permitted local choice at **every** exceptional prime,
even one that was unknown when both sections were made.
At infinity stay near $s_0$. Use
[Hilbert irreducibility with approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
on the degree-$d$ extension given by the pencil, avoiding
the finitely many further bad parameters. The resulting
divisor is one closed point. Its $u$ values are distinct,
so $u(P)$ generates its residue field.

At a remaining prime inertia preserves the reduction of
each point. A residue point of multiplicity $e$ receives
at most $e$ points, by the local disk argument of
[Available factors §2](Wall-Available-Factors.md). There
is at most one double point and every other point is
simple. Hence any nontrivial inertia is one transposition.
Since 2 was excluded this is tame. The tame discriminant
exponent, the degree minus the number of inertia orbits,
is one. This is a statement about the field discriminant,
without control of the index of a chosen generator.

Inertia subgroups generate the Galois group of the normal
closure. Their fixed quotient would otherwise give a
nontrivial number field unramified at every finite prime,
contrary to Minkowski. A transitive permutation group
generated by transpositions is the full symmetric group,
by the connected graph of its generating edges. The sign
subfield is the real quadratic field of the discriminant.
The alternating subgroup meets every inertia group
trivially, so the normal closure is unramified over that
quadratic field, also at infinity. To ensure disjointness,
include all ramified primes of the prescribed Galois
field in the split list. The intersection is then
unramified everywhere at finite primes. $\square$

For background on the discriminant and group argument
see [Kedlaya on squarefree discriminants](https://arxiv.org/abs/1103.5728).
Here the extra requirement is that the degree-$d$
field support the specified point of the given curve.
We do not claim a squarefree polynomial discriminant.
In fact requiring $d>2$ and complete splitting at 2
precludes an integral power basis by reduction modulo 2.

## 6. A smaller class of global helpers [proof-review]

Apply §5 to (2) on an open real arc near $O$ on its
component, deleting the failures in §3. The minimal
polynomial of $u(P)$ is the desired rational factor.
It can be formed as the characteristic polynomial of
$u$ on the zero scheme of the chosen pencil member.
All $w_j$ are represented in the input basis with
coefficients in $\mathbb Q(u(P))$. Compute them and
the weights by linear algebra in this zero scheme.
Every root of the scalar polynomial carries a matching
for the **same** $f$ by the same identities. Only the
signs and isolating windows of the real readings may
change. One may also enumerate rational polynomials
and coefficient witnesses for (2) and (3) and check
the field, degree, inverse and local conditions exactly.
The construction is existential and the genus grows
rapidly. This is a different scalar equation from (1).

**Consequence for the wall.** Fix in advance any unbounded
set of degrees and, separately at each degree $d$, any
finite set $S_d$ of rational primes, however large.
For the full PowerPoint toolkit the following statement
is equivalent to $P_{\rm Alg}=\mathbb R_{\rm alg}$.

> Every totally real degree-$d$ number field of odd
> squarefree discriminant split completely at $S_d$,
> for $d$ in the chosen set, has at least one embedding
> into $P_{\rm Alg}$.

Indeed choose a sufficiently large allowed $d$ for each
prescribed input, then impose $S_d$ in §5. Any one
embedding suffices for §3. The converse holds because
the fields are totally real. One may also restrict to
normal closures disjoint from any given finite Galois
field chosen separately at each degree. Compare
[Sparse degrees §§1–5](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/sparse-degrees.md)
for freely chosen degrees and signatures without the
squarefree-discriminant restriction. Here the auxiliary
directly supplies the offset settings, with no additional
cyclic acquisition step. The implication here is for full
$P$, with no claim for $M$ or $M_8$.

**Cost of this particular gluing.** For $d>\max(4,b)$
no root of this auxiliary polynomial can be obtained
in a tower of solvable and degree-through-$b$ extensions
from the rationals. In the normal closure of such a
tower, each step adds a subgroup of a product of solvable
groups or subgroups of $S_b$ by taking the conjugate
normal closures. No subgroup of $S_b$ can have a section
of order $d!/2>b!$. Induction down the tower and the
composition-series theorem exclude $A_d$. A field
containing a root would have normal closure containing
the whole $S_d$ field, a contradiction. Thus adding
further prescribed local splitting or allowing arbitrary
radicals does not by itself acquire this helper. This
does not exclude unbounded PowerPoint operations, or
different ways to acquire the original input.

## 7. Joining witnesses when the helper is already available [proof-review]

Here we reverse the order. Start with a real algebraic
$\theta\in P$ given by an actual construction, for instance
a real root of an irreducible even-degree trinomial with
verified symmetric group, or an available real offset
section. Set $J=\mathbb Q(\theta)$ and let $B$ be its
normal closure. Assume the group is $S_m$ in degree
$m=[J:\mathbb Q]$. Let $f$ be irreducible, $K=\mathbb Q[x]$
in a chosen real embedding, $N$ its normal closure.
Take $B,N$ linearly disjoint. The criteria below allow
different helper roots at different primes, and even
different choices for different metrics.

**Even helper, arbitrary input group.** Suppose $m$ is
even. Let $D\in(KJ)^\times$ be given as a polynomial in
$x,\theta$. Assume the following condition outside a
finite set of primes.

> Whenever the helper polynomial splits completely at $p$,
> for **each** simple degree-one input root $x_i$ at $p$
> there is **some** helper root $\theta_l$ such that
> $D(x_i,\theta_l)$ is square in $\mathbb Q_p$.

Then $D$ is a square in $KJ$ or the discriminant of the
helper times a square in $KJ$. In particular it is a
square up to a scalar in $J^\times$. It suffices that
the exceptional primes have density zero.

*Proof.* Fix the embedded $x$ and take the orbit of all
$m$ elements $D(x,\theta_l)$. Over $KB$ the sign changes
on their square roots form a subspace $W\subseteq
\mathbb F_2^m$, invariant under $S_m$ since $B$ is
disjoint from $N$. Every nonzero such subspace contains
the all-ones vector. A nonconstant word and its transposed
word add to a pair, whose translates give disjoint pairs
covering all $m$ positions. A nonzero constant word
already suffices.

If $W\ne0$, lift that simultaneous flip to the normal
closure over $\mathbb Q$, fixing $KB$. By
[Chebotarev's theorem](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf#page=6)
a positive density of primes realize its conjugacy class.
One may choose a prime above each with the specified
representative. The helper splits, $x$ gives a simple
degree-one root off the finite exclusions, and **all**
helper labels fail the square test there. Indeed the
local Frobenius on each nonzero unit radical is minus one.
Thus $W=0$. The square root in $KB$ transforms under
$\operatorname{Gal}(KB/KJ)=S_{m-1}$ by a character
of order dividing two. The only possibilities are the
trivial character and the restriction of sign. Divide by
the square root of the discriminant in the second case.
This proves the assertion. $\square$

**One pair per prime.** If $N$ also has group $S_n$ and
$n$ is even, it suffices at each prime splitting **both**
polynomials that just one pair $(x_i,\theta_l)$ works.
Indeed over $NB$ the flip space is now a subspace of
binary $n$-by-$m$ matrices invariant under $S_n\times S_m$.
From any nonzero matrix get a matrix with all rows equal
and nonzero by the same pair argument on whole rows.
Now repeat on columns. A simultaneous negative sign
everywhere is excluded by the hypothesis. Thus the
square root is in $NB$. The stabilizer $S_{n-1}\times
S_{m-1}$ gives only the two discriminant characters
and their products, so the conclusion allows also the
input discriminant as multiplier. These tests have genuine
parity content. For odd $m$, the even-weight subspace is
nonzero but does not contain the all-ones vector.

### 7.1 A density gap using square ratios

Suppose $N$ has group $S_n$, $n\ge5$, now with **either**
parity of $n$ and $m$. At primes splitting $NB$, call
a column good if all $D(x_i,\theta_l)$ have the same
local square class as $i$ varies. This asks only for
ratios to be squares. If the relative density of primes
with **some** good column is greater than
\[
                             m\,2^{2-n},                          \tag{5}
\]
then
\[
                     D=\gamma v^2,\qquad
                       \gamma\in J^\times,\quad v\in(KJ)^\times.  \tag{6}
\]
The bound is useful when $m<2^{n-2}$. In the success case
every column is good at every split place where defined.

Indeed if the flip space over $NB$ has a nonconstant
column, the projection onto that column contains all
even-weight vectors by transpositions. Each column
projection therefore has dimension at least $n-1$.
Conditional on splitting $NB$, Chebotarev counts the
conjugation-stable event by the uniform distribution
on the flip space. A specified column is constant with
probability at most $2/2^{n-1}$. The union bound proves
(5) forces all columns to be constant throughout the
flip space.

**Descent of the ratios.** Fix the helper label and
write $D_i=D(x_i,\theta)$. We have $\sqrt{D_i/D_j}\in
NB$. The stabilizer of the ordered pair and helper
label acts on such a square root by a character of
$S_{n-2}\times S_{m-1}$. For an ordered triple restrict
these characters to $S_{n-3}\times S_{m-1}$. All three
restrictions coincide, by conjugation and the description
by signs. Two radicals multiply up to sign to the third.
Thus that common character is trivial, which implies
triviality on the pair stabilizer since $n-3\ge2$.

Choose equivariant square roots $s_{ij}$ by transport.
On all ordered triples of distinct indices
$s_{ij}s_{jl}/s_{il}$ is the same sign. Change all signs
if necessary so it is $+1$. The triple identities then
give $s_{ij}s_{ji}=1$. Set $s_{ii}=1$. For some $a<n$
the equivariant vector $v_i=\sum_j s_{ij}x_j^a$ is
nonzero by Vandermonde. Since $v_i=s_{ij}v_j$ none
vanish. Hence $v_1\in KJ$ at the chosen slot and
$D_i/v_i^2$ is independent of $i$ and belongs to $J$.
This proves (6).

### 7.2 A finite version and the actual acquisition

Fix $K,J$ and a finite set $S$ of prime ideals of $KJ$.
If we restrict $D$ to elements of **even valuation off**
$S$, a finite set of rational test primes can be chosen
**before** the candidate $D$. The allowed square classes
are finite. The outside-$S$ ideal of $D$ is a square,
so its half class belongs to the two-torsion of the
$S$-class group. The remaining choices are $S$-units
modulo squares, also finite. Choose representatives.
For the even-helper or one-pair test take a failing
prime for every representative not square in the
corresponding upper field. For (5) with bound below one
take one split prime with no good column for every
representative failing (6). The proofs guarantee such
primes, found by enumeration and exact square tests.
The representative fields and choices are finite
number-field computations. Use the actual local square
class at the test primes, so multiplying by a square
with a zero in reduction cannot spoof the tests.

**Application.** Choose $y$ generating $KJ$ over $J$
and distinct positive definite monic quadratics
$Q_j=(Y-p_j)^2+b_j$ over $J$ in the given real embedding.
Take $k\ge n+1$. Apply any successful criterion to each
$D_j=Q_j(y)/Q_1(y)$ separately. In (6) the scalar
$\gamma_j$ is positive at the chosen embedding since
there is a real input slot. The witnesses may be
extracted by arithmetic in the finite fields of definition
or by enumerating the coefficients of (6). Put
$v_1=\gamma_1=1$ and take a nonzero $J$-linear relation
\[
                       \sum_j c_j(y-p_j)/v_j=0.
\]
It exists by dimension. Use weights $c_j\sqrt{\gamma_j}$.
At each real slot the signs of the $v_j$ give a vanishing
signed offset sum, after dividing by $\sqrt{Q_1(y)}$.
The signed analytic function is not identically zero
by independent radical signs from the disjoint branch
pairs. Thus the desired zero is isolated even without
a derivative test. The second circle cut of
[Projective offsets §2](Wall-Projective-Offsets.md)
remains isolated. Constant distance on a neighborhood
would force the unguarded sum to be constant there,
contradicting the nonconstant analytic first coordinate.
Invert the power basis of $y$ and evaluate at the signed
readings. This gives actual membership of all real roots
in $P_{\rm Alg}$ from the **available** $\theta$. One
may take $y=\theta t+\theta^2 t^2$ exactly as in (2)
when it generates. For fewer metrics the same result
requires the displayed dependence separately.

The finite test is useful only with control of the
support $S$. For example [Elliptic shifts §§3–4](Wall-Elliptic-Shifts.md)
explains one way both norm conditions can eliminate new
odd valuations for its different helper family. We have
not established that all ratios in (2) admit that
preparation over an available helper. Moving the candidate
can introduce new odd valuations. Weak approximation
at the test primes alone does not prevent this.

## 8. One norm equation, with the tests chosen before the field [proof-review]

Here is a way to avoid the dependence of the checking
primes on the helper. It works even when the input
class number is even. The price is a restriction on
ramification in the helper tower. First we give a
fixed-field version without that restriction.

### 8.1 One square for the whole list

Take $f$ irreducible and the data of (2), rescaling and
shifting so that $t$ is integral. More generally take
$y=h(ut)$ for a fixed integral polynomial $h$ with
$h(0)=0$, and distinct positive definite monic rational
quadratics $Q_j$ with $Q_j(0)$ nonzero rational squares.
Require the following product to have full degree
$2nk\deg h$ and be squarefree, as guaranteed in §3 for
its data.
\[
        R(U)=\prod_j N_{K/\mathbb Q}(Q_j(h(Ut))).                 \tag{7}
\]
Choose a finite set $S$ of rational primes including 2,
all denominators, the discriminant of the power basis of
$t$, and the primes where the leading coefficient,
constant coefficient or discriminant of $R$ is not a unit.
For a fixed number field $J$ disjoint from $K$, take
$u\in J$ with $R(u)\ne0$ of even valuation away from $S$.

Then **each** $Q_j(y)$ has even valuation outside $S$
in $KJ$. To see this work over a completion of $J$ away
from $S$, passing to an unramified extension splitting
the input. The polynomial in (7) still has squarefree
reduction of full degree. For integral $u$ at most one
of the $nk$ factors in the product can have positive
valuation. Its valuation equals that of the product.
At a pole every factor has valuation $2\deg(h)v(u)$.
Unramified base change preserves normalized valuations.

Require $u$ sufficiently close to zero at all places
over $S$, so each $Q_j(y)$ is a local square there.
The finite classes of §7.2, or just one nonsplit prime
for each nontrivial everywhere finitely unramified
quadratic extension of $KJ$, now give a further finite
list of places where the same condition forces **all**
the $Q_j(y)$ to be squares in $KJ$. No group condition
on $K$ or $J$ is needed here. With $k=n+1$ and $y$
primitive, (3) and §7.2 give the drawing over any
available real $J$. In particular the one equation
\[
                            V^2=R(U)                              \tag{8}
\]
with the stated open conditions suffices. It has a
rational point above zero, which fails primitivity.
Simply adjoining $\sqrt{R(u)}$ after selecting a rational
$u$ changes the field on which the finite list depends.

### 8.2 A fixed list throughout quadratic towers

Let $K$ be any number field. There is a finite list $T$
of finite primes of $K$, outside any prescribed finite
set, such that the following assertion holds.

> In **every** tower starting at $K$ with each step
> quadratic, ramified at exactly one finite prime of
> the preceding field, and split at all primes over $T$,
> there is no nontrivial quadratic extension of the top
> field unramified at all finite primes and split above $T$.

At the bottom there are finitely many candidate extensions
by the ideal and unit argument of §7.2 with empty support.
For each nontrivial one select one inert prime by
[Chebotarev](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf#page=6).
This constructs $T$. No assumption on infinite places is
necessary.

Suppose the assertion holds over $F$, and take an allowed
step $E/F$. If any such quadratic extensions over $E$
exist, their square classes together with the trivial
class form a nonzero binary vector space stable under
the involution. It has a nonzero fixed vector, since the
sum of any moved vector with its translate is fixed.
The corresponding field $M$ is Galois of degree four
over $F$. At the unique ramified finite prime of $E/F$
the inertia subgroup $I$ in $M/F$ has order two and
maps onto the group of $E/F$. Thus $I$ differs from
$\operatorname{Gal}(M/E)$, so the group is the four-group.
All inertia groups over that prime coincide by commutativity.
Consequently $M^I/F$ is quadratic, unramified at all
finite primes and split above $T$, contradicting the
induction hypothesis. This proves the assertion.

This replaces the odd narrow class number assumption of
[Odd Narrow §2](Wall-Odd-Narrow.md) by complete splitting
at **fixed** tests and local squareness there. We do not
claim that the class numbers of these fields become odd.
For (7) choose $T$ once over $K$, disjoint from $S$.
At all primes over $S$ and $T$ it suffices to take $u$
close to zero. The necessary precision can even be fixed
over the rationals by requiring the perturbation of the
constant square, divided by that square, to have valuation
greater than $2v(2)$. The same bound persists in extensions.
The test of §8.1 now works in every such tower.

### 8.3 One moving metric gives the whole drawing

There is a much smaller curve than (8). We may work with
**odd** $n$ and totally real $K$ of group $S_n$ by §6,
choosing an unbounded set of odd degrees there. This
choice is only to state a sufficient target for the full
wall. For a direct test take any odd-degree input field
with a real place and an $n$-cycle in its normal group.
Take an integral generator $t$ with $t^2$ primitive and
define
\[
        D(U)=N_{K/\mathbb Q}(1+Ut^2),\qquad H:\ V^2=D(U).         \tag{9}
\]
The polynomial has distinct roots and degree $n$. The
smooth projective curve has genus $(n-1)/2$. Take $S$
as above using $t^2$ and $D$, and choose $T$ by §8.2,
also avoiding all ramified rational primes of the normal
closure $N$ of $K$. Write $T_0$ for the rational primes
below $T$.

For **each** $m=2^r\ge n+1$ there are infinitely many
primes $q$ outside these lists with all the following
properties. The prime is inert in $K$. There is a real
cyclic degree-$m$ field $J\subseteq\mathbb Q(\zeta_q)$,
totally ramified at $q$, unramified elsewhere, in which
all of $T_0$ split completely. Indeed prescribe splitting in
\[
        A=\mathbb Q(\zeta_{2m},\, p^{1/m}:p\in T_0).
\]
Its group is a 2-group by the tower of radicals and roots
of unity. An $n$-cycle in $\operatorname{Gal}(N/\mathbb Q)$
has odd order, so acts trivially on $A\cap N$. It extends
with identity on $A$ to the compositum. Chebotarev gives
the required primes. In the cyclic group modulo $q$,
$2m\mid q-1$ puts $-1$ in the subgroup of $m$-th powers,
and splitting in $A$ puts each $p\in T_0$ there as well.
Its fixed field is the stated $J$. The unique prime of
$K$ above $q$ is unramified over $\mathbb Q$. Thus
$KJ/K$ has degree $m$ and is totally ramified at this
one prime. Its quadratic layers satisfy §8.2. The field
$J$ is available by [RealRoots](../../Pptc/Algebraic/Solvable/RealRoots.lean)
[Lean].

**Sufficient point test.** In any such $J$ it suffices
to find **one** point of (9) with $u=U$ primitive over
$\mathbb Q$, totally positive, and sufficiently close
to zero at every place over $S\cup T_0$. Even valuation
of $D(u)$ away from $S$ suffices in place of the equation.
At good integral places apply the single-slot proof of
§8.1. At a pole, $v(D(u))=n v(u)$ forces $v(u)$ even by
oddness. Hence $1+ut^2$ has even valuations everywhere
and is a local square above 2 and $T$. Adjoining its
square root is unramified at every finite place and
split above $T$. Section 8.2 forces
\[
                        1+ut^2=w^2\quad\text{in }KJ.              \tag{10}
\]
Apply every automorphism of $J$ fixing $K$ in $KJ$.
This produces $m$ **distinct** positive definite metrics
$Y^2+1/u^\sigma$ at $Y=t$ with square witnesses up to
the positive scalar $1/u^\sigma$. Choose any $n+1$.
Use the $J$-linear dependence of $t/w^\sigma$ in the
$n$-dimensional algebra and weights $c_\sigma/\sqrt{u^\sigma}$
to obtain the signed offset reading as in §7.2.
Indeed division by $\sqrt{t^2+1/u^\sigma}$ cancels the
extra denominator. Recover the input by the inverse
power basis. All coefficients of the witnesses can
be found in the presented field before reading a root.

The same argument works with several such cyclic fields
if the union supplies $n+1$ distinct positive conjugates.
After extending coefficients to the compositum the
original identities still hold in the input algebra.
This extends the norm approach of
[Odd towers without the pencil §1](Wall-Odd-Towers-General.md)
to **arbitrary class number** with the tests and an
infinite supply of eligible helper fields selected
independently of the sought point.

The finite local conditions themselves are compatible
for a common primitive $u$. At each finite place take a
small open ball about zero, where $D(U)$ is a square.
Choose distinct small positive values in the real
embeddings and use weak approximation. This gives
primitivity and all the local branches. What remains is
to force even valuations at **all other** primes.
We have no proof of such a primitive point. In particular
the rational point $(0,1)$ and the two signs at a local
point do not supply it. In conjunction with §6 a proof
of this point test for every totally real odd-degree
symmetric input of odd squarefree field discriminant in
any unbounded odd degree set would settle the full wall.

### 8.4 Absorbing every local restriction into one rational equation

There is also a direct version for **every** input,
without the odd degree reduction, without a helper field,
and without separate congruences on the answer. It uses
the fact that **ratios** suffice at poles.

Let $K=\mathbb Q[X]/f$ for the original separable monic
input, allowing a product of fields. Choose an integral
affine generator $t$ with nonzero slots. Let $k$ be
the least even integer $\ge n+1$. Take
\[
  A_j(U)=1+jUt^2,\qquad
  R_0(U)=\prod_{j=1}^k N_{K/\mathbb Q} A_j(U),\qquad d=nk .
\]
By varying the integral translation of $t$ make $R_0$
squarefree of degree $d$. Indeed the equalities
$j(t_i+c)^2=l(t_a+c)^2$ for different pairs exclude only
finitely many $c$. Take $S$ containing 2, the primes of
the power basis discriminant and of the leading coefficient
and discriminant of $R_0$. Take tests $T$ as at the bottom
of §8.2 for **each** field factor and let $B$ be the union
of $S$ and their underlying rational primes. Set
\[
  \delta=\prod_{p\in B}p,\quad M=\delta^3,\quad
  L(Z)=1+\delta Z^2,\quad
  G(Z)= L(Z)^d R_0(M/L(Z))
      =\prod_{j=1}^k N_{K/\mathbb Q}(L(Z)+jMt^2).                 \tag{11}
\]
Any positive integer multiple of $\delta^3$ also works
as $M$. Here $G$ is an explicit integral even polynomial of
degree $2d$, positive on the real line. Real slots are
positive factors, and conjugate slots contribute positive
products since the slots of $t^2$ are distinct. It is
squarefree. The branch values of $M/L$ are zero and
$M$, neither a root of $R_0$, and there is no zero at
a pole of $M/L$. The smooth curve $W^2=G(Z)$ has genus
$d-1$ and two rational points at infinity.

**For every finite rational $z$**, writing $u=M/L(z)$,
\[
 G(z)\in\mathbb Q^{\times2}
 \quad\Longleftrightarrow\quad
 A_j(u)/A_1(u)\in K^{\times2}\quad(1\le j\le k).                 \tag{12}
\]
For the forward implication $R_0(u)$ is square by
evenness of $d$. At each $p\in B$, $v_p(L(z))\le0$
since $1+2v_p(z)$ cannot be zero, with $z=0$ immediate.
Thus $v_p(u)\ge3$, so every $A_j(u)$ is a local square
even above 2. Away from $B$, at integral $u$ use the
single-slot argument of §8.1. At a pole every $A_j$
has valuation $v_p(u)$, **possibly odd**, and each
ratio has valuation zero. Consequently the square root
of each ratio defines an extension unramified at every
finite prime, split at the tests. It is trivial by §8.2
in each component. Conversely, if the ratios are squares,
the product of all $A_j$ is a square in $K$ since $k$
is even. Take norms and multiply by $L(z)^d$.

Thus **any affine rational point** of this one curve
gives the complete global construction. With $v_j^2=
A_j(u)/A_1(u)$ and $v_1=1$, take a rational relation
$\sum c_j t/v_j=0$. Draw with metrics
$Y^2+1/(ju)$ and weights $c_j/\sqrt{ju}$. At each real
slot choose the signs from the $v_j$. This is precisely
the signed vertical cut of §7.2. The inverse of the
affine preparation recovers all the original real roots.
In particular even the field of the ratios is accounted
for. If $f$ is reducible the linear algebra in the
whole algebra works unchanged. Equation (12) concerns
the indicated ratios, not all possible offset drawings.

There is no local obstruction to an **affine** point
anywhere. At every completion take finite $z$ sufficiently
near infinity and use $R_0(0)=1$. The two rational
points at infinity give $u=0$ and no drawing. The
unproved step is an affine rational point for some
choice of the preparation. In particular positivity
and local solvability alone have not been used to infer
one.

**Smaller curve if cyclic fields are allowed.** In §8.3
include all of $S$ as well as $T_0$ in the splitting
requirement on $J$. Adjoin the extra radicals to $A$.
The odd-order argument still applies. Now take
$B=S\cup T_0$ and $\delta,M,L$ as above. The single
curve, independent of $J$, is
\[
                 W^2=L(Z)^{n+1}D(M/L(Z)).                        \tag{13}
\]
It has genus $n$. Its $2n+2$ simple branch points come
from the $n$ distinct negative roots of $D$ in the
totally real case and the two zeros of $L$. For mixed
signature the same count uses $D(M)\ne0$. The local
denominator argument works over every completion above
$B$ because those places split. Every finite point
over an eligible $J$ gives a totally positive $u$
satisfying (10). If the degree of $z$ over $\mathbb Q$
is at least $2(n+1)$, the degree of $u$ is at least
$n+1$, so one point suffices. This drops both the
explicit local constraints and the sign constraints
from the remaining point problem. It does not produce
that point.

## 9. Failure controls and endpoint [exact]

[Replay](scripts/WALL_global_factors.py) uses integer,
rational and modular arithmetic. The checks are of steps
of the proof, with no inference of a uniform solution
from the examples.

* For $g=2$ the three sums vanish modulo $p^{24}$ at
  $p=2,3,5,7$ with respectively $192,243,75,35$ slots.
  Deleting any two slots leaves a nonzero Vandermonde
  minor. The small-prime determinant before correction
  is 12, including both nonunit cases.
* All 65,535 nonzero binary four-by-four matrices give
  the simultaneous flip by the two pair operations.
  For two independent even-weight columns of height six
  exactly 124 of 1,024 pairs have a constant column,
  below the bound 128. In the two groups of order four
  only the four-group allows an inertia complement.
* In the cubic $X^3+X^2-10X-4$ use $h=3-X$ and
  $t=X/h$. The quartic $X^4-10X^2+13-h^2$ is the
  cubic times $X-1$. Thus $u=10\pm2\sqrt{13}$ gives
  $1+ut^2=((X^2\pm\sqrt{13})/h)^2$ with paired signs.
  The cubic stays irreducible modulo 13. Both characteristic
  polynomials for $X,t$ have support $0,1,2,3$ and the
  inverse is $3t/(1+t)$. The norm cubic in (9) is
  $1+4137U/4+315U^2+4U^3$. This tests two conjugate
  metrics directly. Separately $q=4129$ is inert and
  admits the degree-four cyclic field splitting 3 and 5.
  These two illustrative primes are not a computed list
  of class tests.
* For a complete signed endpoint use $(X-1)^3-2$ and
  $Y=X-1$. In §8.1 take $h(V)=V$, $u=1$ and
  $Q_r(Y)=Y^2+Y/(2r^2)+r^2$, $r=1,2,3,4$. The roots
  $(Y^2+2r^2)/(2r)$ square to $Q_r$ in the input algebra.
  The norm product is squarefree of degree 24, with
  $\sqrt{R(1)}=171334747/8192$. The slot matrix has
  rank three. The kernel weights are
  $(-32263,1388212,-6736203,6314072)$. Characteristic
  supports for $X,Y$ are $0,1,2,3$ and $0,3$.
  The cleared half product has every degree $0$ through
  $32$, with $Y^3-2$ dividing it and coprime to its
  derivative. The signed vertical cut and guard of §3
  apply, followed by $X=Y+1$.
* For (2) at $t=1+\sqrt[3]2$ the norm product has
  degree 48 and is squarefree. At $p=157,u=6$ exactly
  one slot of the third metric contributes valuation one.
  Duplicating the product hides that odd valuation and
  fails the squarefreeness test.
* For (11) and (13) with $t^3=2$ the degrees are 24 and
  8, squarefree with square leading coefficients. At the
  illustrative $B=\{2,3,5,7,13,19,37\}$ the denominator
  test includes valuations from $-3$ to $3$. At $p=17$,
  $z=10$ each $A_j$ has valuation $-1$ while the ratios
  have valuation zero. At $z=0$ the degree-24 test fails
  rational squareness. A one-slot check with $t=1$,
  $M=24$, $\delta=2$ gives $G(0)=35^2$ and ratio $(7/5)^2$.

The paper proofs await independent audit. The checks
do not certify an affine rational point of (11) or a
large-degree point of (13) for arbitrary input.
