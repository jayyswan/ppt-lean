# Cosines as the first step of a reciprocal offset construction

2027-01-02 UTC · Codex (GPT-6) · Front 5 · Full $P$

## 1. What changes if the two constructions are combined?

The earlier obstacle was arithmetic. For a prescribed
field, making many square roots available at the **same**
generator and having a signed linear relation at that
generator are separate requirements. [Local Sections
§9](Wall-Local-Sections.md) can arrange every square
for a sufficient family but the linear relation there
fails. [Hidden Crossings §3](Wall-Hidden-Crossings.md)
found prescribed two-class crossings where either
block already had enough square witnesses. These are
reasons to stop repeating those attempts.

[Inertia Cycles](Wall-Inertia-Cycles.md) separates certain
offset inputs from full cosine presentations over abelian
constants. This does **not** prioritize offsets by itself.
[Global Factors §6](Wall-Global-Factors.md) shows that
obtaining one embedding of every totally real field of
odd squarefree discriminant in suitable unbounded degrees
would already suffice. Its fields have only trivial
inertia and transpositions at finite primes. In particular
the 5/7 test misses this whole sufficient class. The
[cosine construction](Audit-Sine-Settings.md) reaches
some fields of precisely this type in every degree.

**Mechanism.** Use a cosine construction for the smaller
field of all the shifts in [Reciprocal Sections §6](Wall-Reciprocal-Sections.md).
Then use the offsets to obtain the specified input label.
The two splitting fields may be disjoint. The first
field supplies settings, not a subfield of the answer.

**Tests before computation.** Can we keep the inverse from
coefficients, force a nonsolvable shift field of unbounded
degree, and impose the two isolated cycles on the output
simultaneously? Failure of density at the real or finite
places, or loss of the original presentation through
nonuniqueness, would spoil the comparison. Test a second
inverse, by lifting the coefficient equations at a public
split prime. Within one hour verify the Jacobian rank,
the full characteristic polynomial, group certificates
and recovery from coefficients in a single chain. A
perturbation preserving the lifted coordinates must fail
the final full-polynomial check. The replay tests the
mechanism. The general theorem requires the separate
argument below.

## 2. A composition in unbounded degree [proof-review]

Let $k\ge13$, $N=k2^{k-1}$. Fix **any** totally real
degree-$k$ field $F=\mathbb Q(\beta)$ of group $S_k$
whose conjugates can all be constructed by cosines.
There are infinitely many monic rational inputs of
degree $N$ with these simultaneous properties.

* All roots are positive and simple. The group is
  $S_N$ and its splitting field can be disjoint from
  the normal closure of $F$.
* Their degree-$N$ polynomial has both isolated cycles
  of [Inertia Cycles §2](Wall-Inertia-Cycles.md). Thus no
  full-degree two-frequency cosine generator over abelian
  constants, even with the indicated moving first cover,
  gives this field. The full pairing exclusion applies too.
* In the normalized reciprocal family with $k$ terms
  and this abscissa, the unordered shifts and squared
  weights are unique. Each shift generates a conjugate
  of $F$. No tower of arbitrary solvable and degree-at-most-ten
  number-field steps can supply even one of them.
* All the input roots can be obtained from the coefficients,
  the fixed rule for constructing $F$ and rational arithmetic
  followed by cosines, square roots, affine operations,
  offsets and isolated intersections. The first field
  can be fixed for each $k$ independently of the input.
  The inputs are Zariski dense in the $2k$-dimensional
  reciprocal coefficient image.

The uniqueness assertion uses the generic inverse of
[Reciprocal Sections §6.1](Wall-Reciprocal-Sections.md)
[proof-review]. The positive construction below also
works without that assertion. This comparison is with
the two specified classes. It makes no minimality claim
against a change of abscissa, another offset system, or
general towers in $P$.

### 2.1. Construction and real readings

For example use a fixed field from [Sine Audit §5](Audit-Sine-Settings.md).
Take $\ell$ the least prime dividing $2k-1$, $B$ the
product of the other distinct primes dividing $2k-1$,
and $A$ a power of $\ell$ strictly greater than $B$.
Take $\beta$ a root of $A C_k+B C_{k-1}$ with
$C_j(2\cos\theta)=2\cos(j\theta)$. The theorem there
gives group $S_k$ [proof-review]. All $k$ roots are
read by crossing $2\cos(k\theta)$ with
$-2(B/A)\cos((k-1)\theta)$ on consecutive intervals
of length $\pi/k$ in $[0,\pi]$, using the endpoint
signs and degree. This is a real construction with
rational settings and $\pi$.

Let $b,a\in F$, with conjugates $b_i,a_i$ indexed
together. Construct the rational polynomial
$$
  G(X)=\prod_i(X+b_i)^{2^{k-1}}
       \prod_{\epsilon\in\{\pm1\}^k}
          \left(1+\sum_i \frac{\epsilon_i a_i}{\sqrt{X+b_i}}\right).
                                                               \tag{1}
$$
It is a polynomial symmetric in the pairs $(b_i,a_i^2)$.
It requires no choice of square roots. The simultaneous
Galois action gives rational coefficients. Use ordered
positive shifts and positive weights at the real place.
For distinct positive simple roots of (1), the prescribed
one determines the vanishing sign choice uniquely. Refine
a rational isolating interval until all other signs are
excluded, using exact real algebraic comparisons. No
target is used as a setting.

With the $k$ cosine roots in hand, evaluate the rational
polynomials for $b,a$ on those roots. The offset readout
of [Inertia Cycles §§5.3–6](Wall-Inertia-Cycles.md)
now applies verbatim. For the largest root put $S=\sum a_i$,
$h=\max b_i$, with $S^2>2h$. On $1/2\le t\le1$ put
$L=S^2-2h,\ U=S^2+2h$ and
$$
 q_i^2=(L+b_i)/(U+b_i),\qquad
 d_i=a_i\sqrt{U+b_i}/(L+b_i).
$$
Build $W=\sum_i d_i(t,-q_i^2)/\sqrt{t^2+q_i^2}$
by stretching and successive offsets. Its unit offset
meets the horizontal axis at $D$. A circle of radius
one there meets $W$ at $Q$. Read
$t=-(Q_x-D_x)/(Q_y-D_y)$ and return $(L+Ut^2)/(1+t^2)$.
The derivative and unique contact checks of the cited
proof use positivity, not rationality. For other roots
use the signed construction with its guard circle.
See [sine](../../Pptc/Defs.lean#L270),
[whole-arc offset](../../Pptc/Defs.lean#L438) and
[singleton readings](../../Pptc/Defs.lean#L112).

### 2.2. Keeping a prescribed shift field

Use the $2k$ rational coefficients of $b=P(\beta)$ and
$a=Q(\beta)$ as parameters, $\deg P,\deg Q<k$. Over the
normal closure $E$ of $F$, the map to the two lists
$(b_i),(a_i)$ is an invertible linear transformation
by Vandermonde. In particular even for **one fixed**
cosine field, these parameters dominate the coefficient
image. Passing from $a_i$ to $a_i^2$ and forgetting
the order is finite. This is why restricting the first
field does not destroy the generic inverse.

Over algebraically closed constants the generic group
of (1) is $S_N$. Here are details. For fixed distinct
shifts use the curve $w_i^2=X+b_i$. The private branch
values give geometric integrality. The ordinary
coordinates $1,1/w_i$ separate points. Hyperplanes
through two distinct ordinary points form a projective
bundle over the ordered pair open, so the ordered pair
cover of general hyperplanes is irreducible. A generic
section is simple by a base point free pencil, with
$N$ zeros by its pole degree. Two lifts of the same
abscissa vary in dimension one and impose two conditions.
Hence the action on abscissae is doubly transitive.
An order-two section at a chosen ordinary point with
simple remainder exists by the argument below. Adding
a small constant splits this double point with local
order two, giving a transposition. This suffices for
$S_N$, also over the generic shifts. Thus extending
constants by $E$ does not lower this group. The joint
generic group with $E$ is $S_N\times S_k$.

For the local conditions we give the essential jet
check of [Inertia Cycles §5.1](Wall-Inertia-Cycles.md).
Start with rational shifts $b_i^0=1296^i$, at the sheet
$X=0,w_i=36^i$. Use the coordinates $36^i/w_i$ and
1 with nodes $1/b_i^0$ and 0. Their Taylor rows are
the powers of the nodes times nonzero binomial
coefficients. After imposing $r$ vanishing rows, for
$r=2,5,7$, the residual system with the $r$-fold
point subtracted has no base point. Indeed another
ordinary base point over $x$ gives a polynomial
$D$ of degree $<r$ with $D(0)=1$ and
$(1+xZ)D(Z)^2=1$ at all $k+1$ nodes. Since $2r-1\le k$
this holds identically, forcing $x=0,D=1$, the chosen
point. At the mark the next row is independent, and
at infinity or a pole the evaluation is a coordinate
vector, excluded by the other $k$ nodes. The same
argument at an ordinary sheet works over general
shifts. A pencil without common zeros has finitely
many branch values. We can therefore arrange exact
order $r$ with all other points simple, rational
coefficients for the rational shifts, and every
weight and the constant nonzero.

Choose large good primes $p_5,p_7>2N$ splitting
completely in $E$, with $p_r\equiv-1\bmod r$.
These exist by [Chebotarev](https://encyclopediaofmath.org/wiki/Chebotarev_density_theorem)
applied to complex conjugation on $E(\mu_r)$, since
$E$ is totally real. At each prime add $p_r$ to the
constant of the chosen section, then normalize the
constant to 1. After $X=p_r^{1/r}Y$ the section divided
by $p_r$ reduces to $1+cY^r$ with $c$ a unit before
normalization. Thus one inertia cycle has length $r$.
All other points lift unramified. Simplicity at the
residual points and the unit tests only excluded
finitely many primes. These conditions persist in
local neighborhoods of both lists of parameters.

At these split primes the Vandermonde transformation
is invertible over $\mathbb Q_p$. It is also invertible
over $\mathbb R$. Consequently we can approximate
independent local lists separately, including the
positive real open of [Inertia Cycles §5.2](Wall-Inertia-Cycles.md)
with shifts near $1296^i$ and weights near $M6^i$
for $M$ sufficiently large. The endpoint signs at
the shifts account for all $N$ positive roots.
[Hilbert irreducibility with approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
preserves the joint generic group and avoids every
specified proper closed exception. In particular
we can avoid the exceptional set of the inverse.
This gives density. Choosing a fresh ramified prime
gives infinitely many distinct output fields.

### 2.3. What is forced

[Reciprocal Sections §6.1](Wall-Reciprocal-Sections.md)
shows generic rational recoverability of
$\prod(T+b_i)$ and the polynomial interpolating
$a_i^2$ at $-b_i$. To use its uniqueness against *all*
alternative normalized presentations, discard also
the image closure of the bad parameter locus. That
locus has dimension below $2k$ and its image cannot
dominate. Thus every presentation of a retained
input lies in the good open. Distinct conjugates
imply $b$ generates $F$. A tower built using solvable
extensions and arbitrary steps of degrees at most ten
cannot contain a root of this shift polynomial. Its
normal closure is built from solvable factors and
subgroups of products of $S_j$, $j\le10$, by taking
the conjugates at each stage. No such subquotient
has a composition factor $A_k$ for $k>10$.
For instance filter a subgroup of a product by the
successive kernels of the coordinate projections.
This also explains why a mere degree count does not
justify the assertion.

The generic inverse is finite but can be expensive.
After obtaining the shift polynomial one can factor
it over the *presented* field $F$ to find $P(\beta)$
and evaluate $P$ on all the cosine readings. This is
exact number-field arithmetic on known polynomials.
The squared weights then give positive square roots.
Alternatively enumerate rational $P,Q$ and check all
coefficients of (1) on promised inputs. The following
much shorter method works with a specified local chart.

## 3. A coefficient inverse at one split prime [proof-review]

Fix an integral generator $\beta$ and a good split
prime $p$ for its minimal polynomial. Choose a public
ordering of the simple roots modulo $p$ and a pair
of residue lists $(b_i^0,a_i^0)$ at which (1) has
Jacobian of rank $2k$ in the coefficient space.
One can impose this extra congruence in §2.2. The
full rank follows on an open set from the two rank
tests in Reciprocal Sections. One can choose a rational
point of this open set and a sufficiently large split
prime avoiding its denominators and nonzero minor.

Given an input, lift the residue lists as follows.
Choose $2k$ coefficient indices giving an invertible
Jacobian minor $J$. If the current vector $v$ matches
modulo $p^s$ on these indices, replace it by
$$
             v+p^s J^{-1}((f-G(v))/p^s\bmod p).
$$
The correction is taken modulo $p$, using only the
selected coefficients. Taylor expansion proves the
new match modulo $p^{s+1}$ and uniqueness of this
lift. Interpolate the recovered lists at the lifted
cosine roots. This returns the **rational coefficients**
of $P,Q$ modulo $p^{s+1}$ on the promised chart.
With integral coefficients bounded by half the modulus,
take centered representatives. More generally use rational
reconstruction with growing bounds prime to $p$ in the
denominators and check the result. A search without a
height bound only guarantees termination on the chart.

Require positivity and recompute **the full polynomial**
before drawing. The $p$-adic computation recovers rational
settings, with no limit operation in $P$. The public
residue lists describe a family with infinitely many
possible lifts. They are not hidden input roots. The
chart does not replace the generic uniqueness argument
or give a decision procedure for all of coefficient space.

## 4. Test against the squarefree target [proof-review]

There is a real cost to using conjugate settings. At
a prime $p>3$, suppose exactly two shifts collide, over
a tame quadratic extension of an unramified local field.
Suppose the two are $b\pm\sqrt p\,d$ with $d$ a unit,
their respective weights are $a\pm\sqrt p\,e$ with $a$
a unit, and all displayed parameters are integral over
unramified constants. Assume the other shifts and
weights are integral over unramified constants and
their shifts have different residues from $b$. Then
the field of an irreducible (1) cannot have squarefree
discriminant. Test whether the cosine fixture below
meets these exact conditions. A negative result leaves
this obstruction unverified there.

Indeed take $s^6=p$, put $X=-b+s^2 u^2$ and use opposite
branches
$$
          w_\pm=\pm su\sqrt{1\pm sd/u^2}
$$
with the square roots near 1. At a unit $u$ the two
terms together reduce to $-ad/u^3$ after cancellation.
The rest of the section reduces to
$c=1+\sum_{i\ge3}\epsilon_i a_i/\sqrt{b_i-b}$,
indexing the collision first. One can choose $c\ne0$
by averaging over signs. Enlarge the unramified field
as needed. The simple equation $cu^3=ad$ lifts by
Hensel's lemma. Thus a root satisfies $v_p(X+b)=1/3$.
Unramified base change does not remove this ramification
index divisible by three. The discriminant exponent
is at least two. This argument does not cover shifts
with higher contact or nonunit common weight. For
example one can change their local orders by choosing
different $P,Q$ in the same field. No squarefree
conclusion either way follows for those choices.

## 5. Two constructions on the same input [exact, interval]

Run [the replay](scripts/WALL_cosine_offset_composition.py)
with Python and python-flint. The smaller case $k=7$
tests arithmetic and geometry alone. Since degree
seven is already available by the decic theorem,
it does not test the need for a large initial step
or certify generic uniqueness of this particular input.

Use the fixed first polynomial
$$
 H(Z)=C_7+2C_6-1=Z^7+2Z^6-7Z^5-12Z^4+14Z^3+18Z^2-7Z-5.
$$
Its factor degrees at 41 and 3 are $(7)$ and $(2,5)$.
Prime degree gives primitivity, and taking a fifth
power supplies a transposition, giving $S_7$.
Six interior readings come from
$2\cos(7\theta)=1-4\cos(6\theta)$, one in each
successive interval of length $\pi/6$ by signs.
The last coordinate lies in $(-3,-2)$ by signs
and is minus two minus the sum of the other six.
Thus the cosine step supplies the whole first field.

The input generator in the script uses four split
primes of $H$. At each, order the seven roots by
least nonnegative residue. Take $b_i=1296^i$ modulo
each prime for $0\le i<7$. At 139967 and 218797 use
the order-5 and order-7 Taylor weights of the script.
At 230341 and 303593 take $a_i=j6^i+i^2$ with $j=1$
and $j=134$ respectively. Interpolate to impose these
congruences on integral $P,Q$ and use CRT. With $D$
equal to a million times the four-prime product, the
real interpolation followed by rounding gives
$b_i,a_i$ within one percent of $D1296^i,D6^i$ in
increasing order of the real cosine roots. These
inequalities are certified with Arb. At $X=b_i$
scale the terms by $6^i/\sqrt D$. The main magnitude
is at least $0.99/\sqrt{2.02}$ and the other terms
together with the constant cost at most
$2(1.01)/(5\sqrt{0.99})+1/\sqrt D$. Hence the
same sign test gives $448$ positive roots once
simplicity is checked.

**Integer expansion.** All coefficients of (1) are
rational algebraic integers. On the complex unit circle
an upper bound for the absolute value is
$$
               \prod_i(1+b_i)^{64}\,(1+\sum_i |a_i|)^{128}
$$
since $b_i>2$. Round up the factors and apply the
coefficient bound from Cauchy's integral formula.
Use Hensel lifting of the seven split roots at 230341
to a modulus more than twice this bound. Take the
norm of $\prod_i w_i+\sum_i a_i\prod_{j\ne i} w_j$
by successive products with its sign conjugates,
reducing $w_i^2=X+b_i$. Centering the residues now
gives every integer coefficient, with all powers 0
through 448 present. The constant term has 60379 bits.

**Only the polynomial passes to the inverse.** Use the
fixed public rule at 230341. The Jacobian modulo that
prime, computed by differences at increments $p$
modulo $p^2$, has a full rank minor in degrees 0
through 13. Lifting through $p^{11}$ recovers both
integer polynomials, verified by reconstructing all
449 coefficients. Adding $X^{14}$ gives the identical
proposal and fails the full identity. The sign and
crop tests in §2.1 verify the readout of the largest
root from these recovered settings.

At the first two primes the orders at zero are
5 and 7, the residual factors are squarefree and
nonzero there and the constant term divided by
the prime has respective residues 78392 and 196898.
Thus these give single cycles as in [Inertia Cycles
§7](Wall-Inertia-Cycles.md). At the last two primes
the squarefree degrees are $(1,447)$ and
$(2,9,9,61,367)$. The first allows only a linear
proper factor up to complementation and the second
excludes one. The group is doubly transitive by
the first row. An odd power of the second Frobenius
gives a transposition. Thus the group is $S_{448}$.
The last prime splits in $H$ and supplies an odd
permutation here, excluding a shared quadratic
subfield. This suffices for disjointness by the
normal subgroups of the two symmetric groups.

**Squarefree diagnostic.** At 67 the discriminant
of $H$ has valuation one and its sole double root
modulo 67 is 55. The recovered $P'(55)=66$ and
$Q(55)=58$ modulo 67, with
$\gcd(H,P-P(55))$ of degree one modulo 67.
The pair of roots of $H$ differ by a unit times
$\sqrt{67}$ over unramified constants, by the
discriminant of the lifted quadratic factor. The
unit derivative preserves this valuation, and all
other shifts avoid the common residue. These are
exactly the hypotheses of §4. The resulting failure
of squarefreeness follows from that paper proof.
The example was designed to carry the isolated cycles
as well, which already preclude squarefreeness
elsewhere.

## 6. Decision

**Completed in scope.** The smaller field can be
prescribed in advance from the cosine family, and
one can recover and draw inputs over its conjugates.
This supplies an actual use of the cosine results in
offset arithmetic. It is not a way to turn any given
polynomial into (1).

**Keep both methods available.** The input class in
§2 occupies dimension $2k$ in degree $k2^{k-1}$.
Global Factors allows a choice of which auxiliary
field to acquire for an arbitrary input, but it
does not put that auxiliary in this coefficient
image. The more relevant test is to start from the
specific settings curve of [Local Sections §10](Wall-Local-Sections.md)
and permit the cosine field to supply the coordinates
of a point. A point of sufficiently large degree
with distinct positive conjugate settings supplies
the whole final offset drawing. Equal discriminant
types or a square after multiplying over the whole
cosine orbit do not establish this, as [Offset Sweeps
§§6–7](Wall-Offset-Sweeps.md) illustrates. The first
success criterion must be the individual square
identity modulo the prescribed polynomial.
