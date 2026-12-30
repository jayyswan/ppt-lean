# Forcing the offset hypersurface with a quadratic change

2026-12-29 UTC · Codex · Fronts 4–5 · full $P$

## 0. Uniform objective and failure tests

Take any prescribed monic separable $f\in F[X]$ of degree $n$
over a real field with at least one real root. Use the inverse
offset construction of [Inverse hypersurface](Wall-Offset-Inverse-Hypersurface.md).
Can one force the remaining condition with just
\[
                     z=X+\lambda X^2\pmod f ?
\]
No preliminary high-degree approximation of the input generator.
Require a simple real intersection in any preassigned open
interval of $\lambda$, including intervals arbitrarily close to
zero, and recovery of all settings from $F(\lambda)$ alone.
Use more rational metrics, fixed before the input, but still
only a weight line or plane. Require the final weight space to
be rational, chosen after seeing $f$. Only field operations
will evaluate large polynomials.

**Strategy.** Prescribe the transformed output first and choose
the offset weights last. For a candidate rational function
$R=A/B$, select one preimage of each $z_i$ under $R$, and
solve the homogeneous offset constraints linearly in the full
weight space. Intersect this incidence with a rational weight
plane of the required dimension. Its points should have
distinct $\lambda$ even for this fixed input.

**What could fail.** If the quadratic path is tangent for every
parameter, the simple-root test fails. If two matchings at
the same parameter survive a general section, the scalar no
longer supplies the drawing. A singular offset section, a
wrong real signature or a nonprimitive transformed generator
also loses the acquisition. If the remaining scalar has high
degree, distinguish finding its equation from drawing it.

**Replay plan.** Within one hour of compute test the forced
incidence and its full Jacobian by exact arithmetic, including
the tangency at $\lambda=0$, distinctness of the transformed
slots and the inverse in the original algebra. Test the
rank loss when preimages of an identity map are used for a
nonlinear map. These are tests of a uniform proof, with no
field census and no conclusion based on one degree.

**End-to-end real test.** Use a totally real Eisenstein input
chosen independently of the offsets. At $\lambda=1$ invert
$R=Y^{17}$ on its 37 transformed slots. Pick rational centres
between consecutive preimages and small positive heights, solve
the weights linearly, then round the resulting line to rational
data. Check the joint Jacobian by a rigorous interval inclusion
after rounding. Require a nonsingular root for the *rational*
line, rather than only for a line through exact unknown weights.
At zero the quadratic direction is the infinitesimal fractional
linear direction $z^2$, so it must fail the transverse test.
The interval experiment checks the local argument only. It cannot
certify that no other sign assignment works globally.

## 1. Quadratic forcing [proof-review]

**Theorem.** Let $F\subseteq\mathbb R$ and let $f$ be monic
separable of degree $n\ge11$ over $F$, with at least one real
root. Set
\[
  q=1\ \text{for odd }n,\qquad q=2\ \text{for even }n,\qquad
  d=(n-q-2)/2,\qquad k=4n+4 .
\]
One can fix $k$ positive definite rational quadratics in advance,
depending only on $n$. For **every** such input and every nonempty
real open interval $J$, one can choose a rational projective
$q$-plane of weights and form a univariate polynomial over $F$
with a simple real root $\lambda\in J$ giving
\[
             x_i+\lambda x_i^2=R(y_i),\qquad R=A/B,\quad
                 \deg R=d .                                      \tag{1}
\]
Here $x_i$ are the input slots and the $y_i$ are distinct roots
of the homogeneous offset product for a **single** point on
that weight plane. The transformed slots are distinct. One can
require the following.

* The intersection is transverse in the valid presentation
  equations. The weight point, the normalized map and the
  matching are unique at the selected parameter among the
  regular presentations specified below. They are defined
  over $F(\lambda)$, with the matching represented by a
  polynomial in the input algebra.
* The input transformation has degree just two, even if the
  coefficients, signature and degree of $f$ are arbitrary.
  No preliminary change of basis selected by approximation
  in the input field is needed. If $F$ is a number field,
  $F(\lambda)$ may be taken linearly disjoint from any
  prescribed finite Galois extension of $F$.
* When $F\subseteq P$ and the selected $\lambda$ is in $P$,
  all real input roots are in $P$. For the actual weight
  plane in the theorem, the valid presentations (1) fill
  a hypersurface in the transformed coefficients.

**What is forced.** This is the one coefficient condition
of [Inverse hypersurface](Wall-Offset-Inverse-Hypersurface.md)
with an enlarged set of fixed metrics. The weight plane can
depend on the input. We do not prove that a previously specified
plane or the earlier logarithmic metric count works for a pure
quadratic preliminary change. The result replaces a moving
high-degree numerator and a pole with a quadratic applied to
the original slots. It does **not** prove $\lambda\in P$.
The last unknown is an actual coefficient of the preliminary
quadratic. Its size can be made arbitrarily small, which gives
no degree or constructibility bound.

## 2. Preparing an overdetermined supply of metrics [proof-review]

Write
\[
 Q_j(Y)=(Y-p_j)^2+b_j,\qquad
 v_j(Y)=\frac{Y-p_j}{\sqrt{Q_j(Y)}} ,\qquad
 v'_j(Y)=\frac{b_j}{Q_j(Y)^{3/2}} .
\]
At a finite slot away from all branch points take any signs
for the square roots, up to simultaneous reversal. The row
$v(Y)$ is then projectively defined. We use the cleared
half product of [Projective offsets §1](Wall-Projective-Offsets.md)
with $H(Y)=a\cdot v(Y)$ for $a\in\mathbb P^m$, $m=k-1$.
Its full degree is $N=k2^{k-1}$. Work with distinct centres
and pairwise disjoint branch pairs. All $b_j$ will be positive.

**Uniform separation lemma.** For general rational choices of
the metrics, on any subset of at least $2l$ coordinates the
rows at any $l$ distinct finite slots away from the branch
points are independent, for every sign choice. One can
include derivatives paired with their value rows, counting
each extra derivative toward $l$. One may also include one
row at infinity with entries $\pm1$. Require only $2l\le k$.

*Proof.* Fix the type of relation and a set of $s\ge2l$
coordinates. The distinct slot values and projective relation
coefficients have together at most $2l-1$ parameters. For fixed
slots and coefficients the relation in any one coordinate
is a nontrivial condition on its own two metric parameters.
Indeed over $\mathbb C(p,b)$ the distinct prime divisors
$b+(Y_i-p)^2=0$ give independent signs. Flipping one sign
isolates a numerator
\[
    c_i(Y_i-p)\big((Y_i-p)^2+b\big)+d_i b .
\]
It can vanish identically only if $c_i=d_i=0$. An infinity
term would then have to vanish as well. Clearing by the
finite sign norm therefore gives a nonzero polynomial
condition. The $s$ coordinate choices cost at least $s$
dimensions, more than the moving data can supply. Projection
of this incidence misses a dense open. There are finitely
many subsets, types and choices of signs. The common open
meets the rational positive region. This also permits
effective selection by elimination in advance. $\square$

**Using prescribed slots.** For any distinct admissible $y_i$
also avoiding the centres, and one signed row over each, the
weights annihilating all these rows form $\mathbb P^{m-n}$.
A general such weight gives a simple full product, nonzero
weights and no vanishing leading term. Here are the details.

* Deleting a coordinate leaves the rows independent, so the
  linear space is in no coordinate hyperplane. An infinity
  row or a derivative at a prescribed slot adds rank one.
  A second inequivalent sign choice at the same slot adds
  rank one too. On at least half the coordinates its row
  agrees with the first after possibly reversing it.
  There the original rows are independent. The relation
  would force agreement everywhere, impossible since no
  entry there is zero.
* At any extra slot a value and its derivative add rank two.
  So do two inequivalent signed rows at that extra slot,
  provided it is not a centre. Use the same majority argument
  on $n+1$ slots since $k/2\ge2(n+1)$. Both bad events
  impose two conditions while the extra slot varies in one
  dimension. Avoid the finitely many centres by one extra
  row each. A root at a zero of $Q_j$ is impossible for a
  nonzero weight $a_j$ by the pure term left after clearing.

Thus it is legitimate to impose the good open of simple
products, nonzero leading coefficient, selected slots off
all centres and branch points, and no zero weights. On this
open a slope determines a unique projective sign row. The
same independence lemma works on unions of at most $2n$
distinct slots, needed in §5.

## 3. Removing projective symmetries of the input [proof-review]

Put $z_i=x_i+\lambda x_i^2$. Discard the finitely many
collisions. For any fixed distinct $x_i$, the generic list
$z$ has trivial fractional linear stabilizer as an unordered
set.

Indeed a putative generic permutation preserving cross ratios
would preserve them identically in $\lambda$. Use the homogeneous
parameter $[s:t]$ and slots $s x_i+t x_i^2$. At the value
$s+t(x_i+x_j)=0$ the pair $i,j$ collides. Every collision
class has size at most two, including the parameter at infinity.
For fixed $i,j$ the ratio
\[
             \frac{(z_i-z_j)(z_l-z_h)}
                  {(z_i-z_l)(z_j-z_h)}
\]
vanishes there for **every** pair of other distinct indices
$l,h$. Conversely if $i,j$ do not collide one can choose
$l,h$ outside their classes and in distinct classes from
one another since $n\ge11$. The ratio is then finite nonzero.
The colliding pairs are thus detectable at each parameter,
even if several pairs collide together. A permutation must
preserve every pair sum $x_i+x_j$. Subtraction or the three
pair sums on a triple gives $x_{\pi(i)}=x_i$ for each $i$.

Also the velocity $v_i^*=x_i^2$ is outside
$\langle 1,z,z^2\rangle$ for $\lambda\ne0$. Otherwise
$X^2=P(X+\lambda X^2)$ at $n>4$ points for a quadratic
or lower $P$. This is impossible as a polynomial identity
by the fourth and first coefficients. At $\lambda=0$
the velocity is exactly the infinitesimal fractional linear
direction $z^2$. This explains the need to move away from
zero even when working very close to the identity.

## 4. The incidence and its tangent [proof-review]

Work first over $\mathbb C$. Fix a parameter as in §3, and let
$R=A/B$ vary over degree-$d$ rational functions. Their parameter
space has dimension $u=2d+1=n-q-1$. Restrict to the open where
each $A-z_i B$ has $d$ distinct finite roots avoiding all
centres and branches. Mark one root $y_i$ in each fibre. The
resulting finite étale cover is irreducible. Already on
$R(Y)=Y^d+c$, loops around the separate points $c=z_i$ cycle
the choices independently, and deleting further finitely many
bad values does not prevent these loops.

The further cover choosing square roots of every $Q_j(y_i)$
is still irreducible. Indeed each has a private simple zero
on the marked cover extended across the corresponding deleted
divisor. Impose $R(\beta)=z_i$ at one branch $\beta$ of $Q_j$.
This is one linear condition. The generic map subject to it
has all the specified fibres simple and finite, with no other
branch hits. For example start with
$z_i+c(Y-\beta)+e(Y-\beta)^d$ for general $c,e$.
The value at $\beta$ varies transversely on releasing the
condition, so $y_i-\beta$ is a local parameter on the sheet
marking $\beta$. Valuation at this divisor proves independence
of all the square classes. Passing to the quotient by simultaneous
reversal within each row preserves irreducibility.

Finally attach the weights annihilating those rows. By §2
this is a projective bundle with fibre $\mathbb P^{m-n}$.
Restrict to the good open there. The incidence for fixed
$\lambda$ is smooth irreducible of dimension
\[
                 u+m-n=m-q-1 .
\]
Letting $\lambda$ move gives a smooth irreducible incidence
$\mathcal I$ of dimension $m-q$. The same cover argument
applies with $\lambda$ varying, or one can use the irreducible
fibres and smoothness over the parameter open. The weights
are projective, with **no** quotient by individual changes
of weight signs.

**Interpolation lemma.** Fix distinct $z_i$ and scalars $c_i$.
Suppose that for general $R$ and a generic marked tuple one has
\[
       D(y_i)=c_i B(y_i)^2\quad(1\le i\le n),
                     \qquad \deg D\le 2d .                         \tag{2}
\]
Then $c_i$ are the values of one polynomial of degree at most
two at $z_i$.

*Proof.* By irreducibility and finiteness the property holds
for **every** marking of a general map. Keep $2d+1$ marks
fixed, determining $D$. Vary one other mark in all possible
ways. Its entire fibre now satisfies (2) for this same $D$.
That fibre and $d+1$ other marks determine $D$. Keeping those
other marks fixed, release a second mark, obtaining a second
entire fibre. In detail, for each replacement of the second
mark one can repeat the first variation, and the resulting
polynomial agrees on the first fibre and the $d+1$ fixed
marks. With two full fibres and one further fixed mark, do
the same for a third fibre. There are enough indices since
$n\ge 2d+2$ and $d\ge 2$. Interpolate the three corresponding
constants by $P(Z)=a+bZ+cZ^2$. The polynomial
$aB^2+bAB+cA^2$ agrees with $D$ at $3d>2d$ distinct points,
hence identically. Evaluate at all original marks. $\square$

**Projection to weights.** With weight fixed, a tangent
variation has $\delta y_i=0$ since all the selected roots
of the full product are simple. Thus
\[
 \frac{(\delta A)B-A(\delta B)}{B^2}(y_i)=x_i^2\,\delta\lambda .
\]
The possible numerators form the entire space of degree at
most $2d$. The kernel before projectivizing is just common
scaling by coprimality and exact degree, giving dimension
$2d+1$ for the image. If $\delta\lambda=0$, interpolation
forces $\delta R=0$. If $\delta\lambda\ne0$, the lemma
and §3 exclude this for a generic marking. The projection
$\mathcal I\to\mathbb P^m$ is therefore immersive on a
dense open, with tangent image of codimension $q$.

**Real section.** Choose $\lambda_0\in J$ avoiding the
finite exclusions. Take a real map of degree $d$ close to
$Y$ on neighborhoods of the finite $z_i$, for instance a
small degree-$d$ perturbation. Each desired fibre has a
simple point near $z_i$, and choose these points compatibly
with conjugation. A generic small perturbation avoids all
the additional bad loci in the base. Choose real signed
rows at real slots and conjugate rows at paired slots.
The linear kernel then has a real projective space of the
stated dimension. These choices give a smooth real chart
of full real dimension on the form descended by the input
permutation action (§6). Such a chart is Zariski dense by
irreducibility and analytic continuation. In particular
one may require both the good open and the tangent conclusion
above, also with $\lambda$ fixed at $\lambda_0$.

Take a real projective $q$-plane through this weight
complementary to the projected tangent. Its intersection
in the incidence is isolated and transverse. The implicit
function theorem preserves a real solution with parameter
in $J$ on a Euclidean neighborhood of this plane. This
leaves room to choose a rational plane avoiding any given
proper algebraic exceptional set.

## 5. Separating the answers by the quadratic coefficient [proof-review]

**Same weight and parameter.** Fix a parameter as in §3.
Consider two regular presentations at that parameter with
the same weights. Suppose exactly $r<n$ slopes are shared,
with any specified partial matching. After the first map
and its marks are specified, the second map has at most
$\max(u-r,0)$ parameters. Indeed the prescribed evaluations
have independent differentials for $r\le u$ by the tangent
formula in §4 and polynomial interpolation. For $r\ge u$
there is at most one map, by cross multiplication. The other
marks and signs have finitely many choices for each map.
The shared slopes have only one projective sign row each
on the good open. The other $n-r$ rows impose independent
conditions on the weights by §2, even after the first $n$
conditions. The dimension loss relative to a single
presentation is at least
\[
                     n-r-\max(u-r,0)>0 .
\]

If $r=n$, a second answer gives a permutation $\pi$ with
$R_1(y_i)=z_{\pi(i)}$. If this works generically, it works
for every marking of a general $R$ by the finite cover
argument in §4. Keeping $2d+1$ marks fixed determines $R_1$.
As in the interpolation lemma, first vary an unused mark,
then a second mark, retaining the first full fibre and
$d+1$ other marks. Uniqueness at $2d+1$ points suffices for
this argument. Thus two different entire fibres of $R$ are
fibres of $R_1$. Each corresponding numerator
$A_1-z_{\pi(i)} B_1$ is proportional to $A-z_i B$ since
both have the same $d$ distinct zeros. The two pencils
coincide, so $R_1=M\circ R$ with $M$ fractional linear.
By §3 this forces $M=1$ in $\mathrm{PGL}_2$ and $\pi$
the identity. Taking the finite union over matchings proves
generic uniqueness at a common weight and parameter.

**Restricting the weights.** Write $G$ for the Grassmannian
of projective $q$-planes in $\mathbb P^m$ and form
\[
 \mathcal J=\{(I,\Lambda)\in\mathcal I\times G:
                        a(I)\in\Lambda\}.
\]
This is geometrically irreducible of dimension $\dim G$.
Containing a specified weight costs $m-q$ conditions and
containing two distinct specified weights costs $2(m-q)$.
The first calculation shows that the exceptional locus of
same-weight duplicates in $\mathcal I$ has dimension at
most $m-q-1$, so a general plane misses it. The locus of
pairs in $\mathcal I$ having one parameter but two distinct
weights has dimension at most
\[
                       2(m-q-1)+1<2(m-q).
\]
Thus a general plane misses these pairs also. The restrictions
on $\lambda$ in §3 can be included as open conditions. Even
if one keeps the finitely many nonsingular exceptional values
with distinct $z_i$, each has incidence dimension $m-q-1$.

The projection $\mathcal J\to G$ is dominant by §4. Shrinking
the target to a dense open gives a finite étale cover, since
the dimensions agree and the characteristic is zero. We can
also discard any fixed lower-dimensional locus in $\mathcal I$
by the same one-weight count. On this open different geometric
points of a fibre have different $\lambda$. In particular
the coordinate $\lambda$ generates the entire finite algebra
of the fibre, including all normalized drawing settings.
Intersect the open with the neighborhood from §4 and use
rational density in a Grassmannian chart.

**Arithmetic option.** Let $F$ be a number field and $E/F$
any prescribed finite Galois extension. On a rational chart
with coordinates $T$, let $D$ be the generic covering degree.
The extension $F(T)(\lambda)/F(T)$ remains of degree $D$
over $E(T)$ by geometric irreducibility. The composite
$E(T)(\lambda)$ therefore has degree $[E:\mathbb Q]D$
over $\mathbb Q(T)$. Apply
[Hilbert irreducibility with real approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=42)
to a primitive element of this composite over $\mathbb Q(T)$,
avoiding poles and the deleted loci. This gives **rational**
planes in the neighborhood preserving the entire degree.
For the selected real branch one obtains
$[E(\lambda):E]=[F(\lambda):F]=D$. In particular even
taking $E$ to contain all the input roots need not make
the scalar easier to acquire. The disjointness assertion
here concerns $F(\lambda)$ itself.

## 6. The coefficient condition and the actual readout [proof-review]

**Why this is a hypersurface.** Keep the chosen plane $\Lambda$
and allow the target coefficients to vary. Selecting $n$
distinct slopes of a good section is finite étale over the
weight open. Adding the rational function gives dimension
$q+u=n-1$. At a transverse intersection from §§4–5, consider
the map to the $n$ outputs $R(y_i)$. If its differential
applied to a variation of the settings equals
$(x_i^2)\,\delta\lambda$, that variation with $\delta\lambda$
lies in the tangent kernel of the section of $\mathcal I$,
which is zero. Here the local equations really do coincide,
since the slopes are simple and the rational fibres regular.
Consequently the map has rank $n-1$ there and the quadratic
path supplies the missing direction. Passage to monic
coefficients is étale at a distinct list. The closure of
the image component through this presentation is therefore
a hypersurface. Its dense constructible image contains an
open part of that hypersurface. This differential argument
concerns the valid presentation. It requires no smoothness
of the implicit closure at a point also reached by a boundary
degeneration.

**Equations over the prescribed field.** Write $G_a$ for the
cleared half product. In $K=F[X]/(f)$ use an unknown
$h=\sum_{j=0}^{n-1}h_j X^j$. In affine charts on the two
projective factors solve
\[
 \begin{split}
          a&\in\Lambda,\\
          G_a(h)&=0,\\
          A(h)&=(X+\lambda X^2) B(h).
 \end{split}                                                     \tag{3}
\]
The last two equalities are coefficient equalities in $K$.
Include the following nonvanishings, for example by adjoining
inverses.

* Require $1,h,\ldots,h^{n-1}$ to be a basis and likewise
  for $z=X+\lambda X^2$. Exclude zero and the stabilizer
  exceptions of §3 for $\lambda$. The latter can also be
  tested by a finite permutation test over a splitting algebra.
* Require the good weight open of §2, including full degree
  and simple $G_a$. Require coprime $A,B$ of maximum degree
  $d$, with $B(h)$ invertible. Require the regular fibres of
  §4, by taking the norm in $K$ of the tests on $A-zB$.

After splitting $f$ these are the incidence equations already
analyzed. At each selected simple root of $G_a$ exactly one
projective sign row vanishes. It is recoverable, for instance
from the projective gradient in the weights. Thus eliminating
the signs in (3) introduces neither an extra cover nor an
extra tangent direction. The use of $h$ implements the
descent by the permutations of the $x_i$, including conjugation.
The squarefree elimination polynomial in $\lambda$ on the
finite open of §5 is the promised univariate polynomial.
One may take a union of charts using least common multiples,
or discard fixed chart boundaries by the one-weight count.
Uniqueness gives the normalized $a,R,h$ over $F(\lambda)$
by descent, or directly by linear algebra in the finite
algebra generated by $\lambda$. With effective real algebraic
data one can enumerate rational planes and test the finite
systems, isolation in a rational subinterval of $J$, and
uniqueness. Neither this search nor expanding $G_a$ is
intended as a practical computation at large $n$.

**Endpoint.** Use the basis for $z$ to write $X=b(z)$
with $\deg b<n$ by linear algebra. The characteristic
polynomial of $h$ divides $G_a$ by (3) and separability.
For each real input root the corresponding $y_i=h(x_i)$
is real. There is a signed row for this slope. Under
[the actual constructors](../../Pptc/Defs.lean) the crossing
of [Projective offsets §2](Wall-Projective-Offsets.md)
starts with a cropped lower guard circle, pulls the arc
back by the inverse matrices
$\left(\begin{smallmatrix}1&0\\p_j&\sqrt{b_j}\end{smallmatrix}\right)^{-1}$,
offsets by the negatives of the signed weights, then restores
each frame. Remove the guard with the last positive offset,
use the vertical cut and the second circle to read the
slope. The signs and a small rational isolating window can
be chosen separately for each real reading. Evaluate
\[
                            b\big(A(y_i)/B(y_i)\big)
\]
by field operations. All settings are available if $F\subseteq P$
and $\lambda\in P$. No high-degree graph or unrestricted
polynomial root constructor occurs. This is a full-$P$
statement giving $P_{\mathrm{Alg}}$ for algebraic outputs.
No conclusion follows for $M$ or $M_8$.

## 7. Two controls and a rational line [exact, interval]

Run [the script](scripts/WALL_quadratic_preliminary.py)
against the [saved line](scripts/WALL_quadratic_preliminary.json)
with python-flint.

~~~text
python notes/algebraic/scripts/WALL_quadratic_preliminary.py --replay
~~~

The input $f=\prod_{j=1}^{37}(X-2j)-2$ is Eisenstein at two.
Fixed point enclosures separately near each $2j$ give 37
positive roots. Here $d=17$, $k=152$. At the seed $\lambda=1$
use $y_i=(x_i+x_i^2)^{1/17}$ and $R(Y)=Y^{17}$. Exact power
basis inversion has degree 36. The first 37 centres start
at 1 and continue in gaps of the $y_i$. Solve the first 37
weights linearly at this seed, then round down at scale
$10^{260}$ and take the first weight direction. With no
argument the script builds the data again. The proof with
the saved data only needs the rational line.

In 74 variables use $\lambda$, the line coordinate, all 35
free coefficients of $A,B$ with $B(0)=1$, and the 37
slopes. The equations are the 37 signed offset sums and
$A(y_i)-(x_i+\lambda x_i^2)B(y_i)=0$. For their vector $V$
take a fixed dyadic approximate inverse $C$ of its Jacobian.
With 1408-bit Arb enclosures on the box of max radius
$10^{-112}$ around the seed centre $c$, the script proves
\[
 \|CV(c)\|_\infty<1.307\cdot10^{-202},\qquad
 \|1-CV'\|_\infty<1.44\cdot10^{-51}.
\]
Thus $u\mapsto u-CV(u)$ maps the box into itself contractively.
The Jacobian is invertible there and the local solution unique.
Bounding the tail after the first step gives
\[
        \lambda-1=-3.2317122853180\cdot10^{-220}
                              \ \pm 2.74\cdot10^{-234}.
\]
In particular replacing the parameter by the rational seed
would miss this local solution. The numerator has degree 17
and a common factor of $A,B$ would give a Jacobian kernel
by varying the common factor with constant coefficient fixed.
The denominators and rational fibre derivatives are positive,
the signed offset derivatives nonzero. The input, transformed
and selected slope polynomials each have support $0,\ldots,37$.
The endpoint is the signed cut of §6.

The two singular controls use exact polynomials. At zero the
variation $\delta\lambda=1$, $\delta A=A(0)A$,
$\delta B=A(0)B-A$ preserves $B(0)=1$ and cancels the
motion since $\delta R=R^2$. At the identity map a common
multiplier $1+tY$ gives a nonzero kernel in the oversized
coefficient space even with $\lambda$ fixed. The enclosure
at the regular seed certifies neither global uniqueness for
this particular line nor availability of its coefficient.
The uniform theorem makes a generic choice of line or plane.

## 8. Further reduction

[Iterated preliminary](Wall-Iterated-Preliminary.md) keeps
the small rational pencil fixed, at the cost of a preliminary
rational iteration. Either approach still needs one actual
scalar acquisition. The paper proofs await independent review.
