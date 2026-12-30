# Lines on the first three odd traces

2026-12-27–28 UTC · Codex · full $P$, beyond octics

**The sharp degree for the circle map at 23 and 24 is three**
[proof-review, exact mod p, interval]. No rational $z=A/B$
of degree at most two works in (3), even over complex numbers.
At degree three both inputs have certified unit-circle maps,
with all seven directions usable. Their coefficients are real
algebraic data (in real and imaginary parts). **Constructing
those coefficients in $P$ remains open.** See §§8–10 for the
map test, the hidden quadratic family it solves and the cubic
certificates. The degree here is the degree of $z$, distinct
from the common parametrization degree in §§1–7.

## Test

Can the plane of [Legendre shears §5](LEGENDRE-SHEARS.md) be
replaced by a line on which even the fifth trace vanishes? A
septic on that line is an allowed step. Seek the two coordinates
as rational functions of the input with a shared denominator.
Test degrees two and three on all eleven slots. With spare slot
zero, a quadratic parametrization should force a centered conic,
and a cubic one should force a central involution. In either
case test whether the span contains a fractional linear function
with vanishing first, third and fifth traces, even over complex
parameters. A nonempty list at 23 or 24 would give poles for
an exact line construction. An empty list should exclude the
entire low-degree class, not just a finite choice of functions.
Test the scope of this argument with a free spare slot.

For an acquisition result, try to recover a hidden centered conic
over the coefficient field by counting pairs of poles. The test
is whether all real-rooted inputs on this locus can be solved
even at exceptional inputs with extra pole choices. Demand a
totally real symmetric example, compare the earlier cubic and
padded fractional-linear tests, and check the actual degrees in
the last crossing. Try the next rational parametrizations if a
low-degree obstruction survives.

**Cubic test.** For a genuine central cubic try the coordinates
$t,t/(t^2-a)$. Translate the mixed traces into order-six
contact of the odd and even parts at the poles. Test whether
the resulting rational map can have two opposite totally
real fibres of size eleven. If so seek an actual construction
from these parameters and a hidden-pole recovery. Otherwise
try to classify every real line of degree through three for
the eleven unpadded slots. Check twelve slots separately.

**Spare and recovery test.** Use the same six-jet at the two
imaginary poles for twelve slots. Tune the top three coefficients
near a cubic in $t^2$ to make three additional positive squares
large. Keep one rational slot by adjusting the odd part. To test
the whole hidden central-cubic prescription on eleven inputs
eliminate a free spare and a fractional linear change from the
third and fifth moments. At *every* remaining pole require the
order-five critical point of the rational map. Check the resulting
polynomial over the whole quotient algebra rather than factoring
over a small extension. A unique pole would give a coefficient
recovery by field operations. If no pole works on the Legendre
inputs, this excludes this prescription even after freeing the
spare. Check the absence of boundary poles separately.

**Descent for almost paired sets.** A spare on a conic could
leave five matched pairs among eleven real points. Test whether
this alone forces constructibility, even if the involution is
not supplied. A transitive group has an eleven-cycle. If there
is a unique matching per omitted point, translate the first
matching by that cycle. Test every possible first matching for
a non-affine automorphism of the resulting structure. Such a
permutation would require further field analysis. If all are
affine, rule out this Galois action over $P$. For multiple
matchings use the circular order, checking that conjugating
the transformations does not require an order-preserving
Galois action.

**Next test beyond cubics.** Precompose the conic with a
quadratic polynomial $x^2+b x$. Two poles would give a
multiple zero of the resultant of the centered third and
fifth coefficients in the pole. Check for hidden double
zeros outside the pair collisions, and check whether a single
double zero suffices for descent on a larger family. The
degree-four parametrization need not pass §3 on the original
variable. A surviving double zero on the two Legendre inputs
would merit a direct check of the inverse poles.

**Rational precomposition.** Now use arbitrary quadratics
$A,B$ to form $z=A/B$, with no spare on the conic. In the
denominator plane intersect the three resultant curves from
indices $(1,3,j)$ for $j=5,6,8$. Test whether the common
projection in the linear coefficient of a monic $B$ consists
only of the 55 vertices from pairs of slots. Near each vertex
the respective multiplicities should be at least $3,4,6$.
If this is sharp in the projected gcd, a genuine denominator
would be impossible on the two critical inputs. If a residual
factor survives, recover its points before testing the last
index 10. Try to make the same projection recover hidden
rational quadratic maps from coefficients on the larger family.

**Cubic rational precomposition.** Test the next map
$z=q(x)/\overline q(x)$ with $q$ a monic complex cubic.
The six real equations in six real coefficients could
reach an open set of arbitrary inputs. Seek a nonsingular
zero at each Legendre input and certify a neighborhood by
outward rounding. If a zero exists, test whether all seven
directions have the required support, give separated readings,
and permit coefficient recovery by tracing back from the
slots. This tests real feasibility of the first uncovered
degree. It is not a test of membership of the coefficients
in $P$. A failure of the Jacobian test could also indicate
a lower-degree compression of the equations.

## 1. Results [proof-review, exact]

Write $f$ for a monic polynomial over a real subfield of $P$,
of degree eleven or twelve, with distinct real roots $x_i$.
A line of degree at most $d$ here means two independent
coordinates
\[
           U=A(x)/D(x),\qquad V=B(x)/D(x)
\]
of common degree at most $d$ (all three polynomials bounded by
$d$), finite on the slots, satisfying
\[
             \sum_i (uU_i+vV_i)^j=0,\qquad j=1,3,5                 \tag{1}
\]
identically in $u,v$. In degree eleven one additional real pair
$(U_*,V_*)$ is allowed in (1). Unpadded means this pair is zero.
The line is in projective trace space. Its **image curve** below
is the parametrized curve in the affine $(U,V)$-plane.

* **Real existence suffices** in degree eleven for any such line
  of degree at most two even with an arbitrary spare, and for
  every unpadded line of degree at most three. All roots are
  in $P$. No coefficients of the line need be supplied. In
  particular this gives the three frequencies $11,7,3$ with
  independent amplitudes and phases, including hidden real
  projective changes of the input coordinate in the totally
  real case. See §§2–4.
* **A genuine cubic works on twelve slots.** A family in
  degree twelve and a family in degree eleven with a nonzero
  spare admit rational recovery of the line on nonempty open
  subsets. After this recovery **one trinomial of degree seven**
  suffices for the auxiliary step. There are totally real
  $S_{12}$ and $S_{11}$ examples. The latter misses both tests
  of [Odd traces §§1,4](../beyond-octics/Odd-traces-11-12.md)
  and has no quadratic line even with a free spare. In degree
  twelve the degree-two case alone forces a projective symmetry.
* **At the critical squares for 23 and 24**, there is no real
  line through degree two, no unpadded cubic line, and no
  degree-three line with centrally symmetric cubic image even
  with a free spare. These statements allow arbitrary real
  coefficients in the original square coordinate. The last
  test treats 102 finite pole candidates per input. It leaves
  open cubic images with a spare **off** the image, higher
  rational degrees and other methods, including §5 of
  [Legendre shears](LEGENDRE-SHEARS.md).

For any constructed line, choose a nonzero real $(u,v)$ killing
the binary septic $p_7$ on it. A real projective zero exists
by oddness, and the coefficients give it by
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean].
With $w=uU+vV$, the twelve-slot characteristic polynomial is
\[
 W^{12}+e_2W^{10}+e_4W^8+e_6W^6+e_8W^4-e_9W^3+e_{10}W^2-e_{11}W+e_{12}.
                                                                    \tag{2}
\]
Indeed $e_1,e_3,e_5,e_7$ vanish by Newton's identities. Use its
even coefficients for the sextic graph, and the cubic Bézier
$(W^2,e_9W^3+e_{11}W)$ for its partner. Crop the finite
crossings and take signed square roots, including a possible
zero, as in [Odd traces §1.1](../beyond-octics/Odd-traces-11-12.md)
using [Defs](../../Pptc/Defs.lean). Invert the rational function
by at most a cubic and filter by $f$. No direction here can be
constant on the input slots. A constant $b$ forces $b=0$ by
(1) at $j=1,3$, including the spare $-11b$ when present.
The zero vector is excluded by independence. All traces, norms,
and characteristic polynomials used to prepare a drawing are
computed in the quotient algebra with a separate scalar for
the spare. Algebraic inputs have algebraic outputs. No claim
about $M$ or $M_8$ is made.

## 2. Five matched pairs suffice [proof-review, exact]

**Lemma.** For eleven distinct real projective points over a
coefficient field $F$ of characteristic zero (the set is
Galois invariant), if a Möbius involution interchanges five
disjoint pairs, the Galois action, if transitive, is contained
up to labelling in the affine group on $\mathbb F_{11}$.
Consequently if $F\subseteq P$ the points belong to $P$.

The transformation is determined by any three of its images,
hence defined over the real splitting field. Every conjugate
is a real projectivity. We never require the Galois group to
preserve circular order.

First suppose the eleven points have a nonidentity projective
symmetry as a set. Their projective automorphisms act faithfully
by rotations and reflections of the cyclically ordered labels,
since real projectivities preserve or reverse circular order.
This subgroup of the dihedral group is normalized by Galois.
If it contains rotations of order eleven, the unique cyclic
subgroup of that order is normalized too. Labelling its generator
by translation by 1, its normalizer consists of $i\mapsto ai+b$.
Otherwise there is just one reflection, and its unique fixed
label contradicts transitivity.

Now assume no such symmetry. For each omitted point record
**all** involutions pairing the other ten. Their number is the
same positive integer for each omission by transitivity.
In cyclic order on ten points a fixed-point-free involution
is either the half turn or one of five edge-axis reflections.
Two different such reflections generate a rotation of order
five and hence give all five reflections. This cannot happen.
Indeed for two adjacent omissions label the remaining ten in
order so the common nine have the same labels. Choosing the
same reflection for both gives agreement on at least four
whole pairs. The transformations would coincide, hence preserve
the union, a contradiction.

There are at most two involutions per omission. In the case
of two, the half turn and reflection commute and their product
fixes exactly two of the ten labels. Thus to each omission
there is an equivariantly assigned two-element subset. A
transitive group of degree eleven contains an eleven-cycle.
Label this by translation by 1. The orbit of the assigned
subset consists of the eleven translates of one edge, forming
an eleven-cycle graph. Its automorphism group is dihedral and
lies in the affine group.

In the case of one involution, let $m$ be its matching at the
omission 0, extended by $m(0)=0$. The whole table is
$M(i,j)=i+m(j-i)$ in the same labelling. It is enough to
check automorphisms $u$ fixing 0. For each of the 945 matchings
of $1,\ldots,10$, [affine_test](scripts/shear_lines.py) checks
all $2^5 5!$ permutations commuting with $m$. Every one satisfying
$u(M(i,j))=M(u(i),u(j))$ has $u(i)=iu(1)$ [exact].

To conclude the assertion about $P$, work over $P$ itself.
Intransitivity gives factors of degrees through ten. In the
affine group the fixed field of the translations has degree
at most ten and is real, hence trivial over $P$. A cyclic
real extension of degree eleven is impossible too. Adjoin $i$,
so the eleventh roots of unity are present. A cyclic generator
on the extended field has a nonconstant eigenvector with
eleventh power in $P(i)$, by diagonalization. Every eleventh
root of a number in $P(i)$ is in $P(i)$ by polar coordinates,
real radicals and angle division. This contradicts the
nontrivial eigenvalue. The elementary number operations used
here are listed in [Front 5](../algebraic/ledger/FRONTS/engines-and-ppt-primitives.md).

The analogous **symmetry** case for twelve points also suffices
over $P$. For a nontrivial subgroup of the dihedral group on
twelve letters one can pick an element of order two or three
with at most three Galois conjugates in that group. Indeed a
rotation subgroup of order $>2$ is characteristic (generated
by elements of order $>2$) and contains a unique subgroup of
order two or three for some such prime. Otherwise there are
at most three nonidentity elements. The projectivity is then
defined over $P$ by normalizing one nonzero matrix entry.
For its action on the slots the number of orbits is at most
seven, since a nonidentity projectivity fixes at most two
points. The coefficients of the orbit polynomials have at most
seven conjugates over $P$, all real, so are in $P$. Each orbit
has size at most three.

## 3. Quadratic lines and three harmonics [proof-review]

After cancelling base factors, the map $[D:A:B]$ in degree
at most two must parametrize a smooth conic isomorphically.
A line image is excluded by the constant-coordinate argument
after (2). Write the affine equation as $Q=E+L$, with $E$
even under negation and $L$ linear homogeneous. Choose a
nonzero homogeneous linear form $H$ vanishing at the spare,
or any $H$ if there is none. Sum $Q L H^2$ over the slots.
It vanishes, including at the spare, and the $E$ part vanishes
by (1). Thus $\sum L^2 H^2=0$. If $L\ne0$, two lines cover
eleven distinct points on a smooth conic, an impossibility.
The conic is centered at the origin.

Summing $Q$ times either coordinate shows that any nonzero
spare also lies on the conic. In complex linear coordinates
the conic is $z z'=1$, and $z$ is a fractional linear
coordinate in $x$ (the two points at infinity are distinct).
The traces say
\[
                     \sum z_i^j=0,\qquad j=\pm1,\pm3,\pm5.        \tag{3}
\]
For twelve points on the conic (3) forces the root polynomial
to be even by applying Newton to it and its reciprocal. Thus
$z\mapsto-z$ pairs the points. A repeated spare is impossible
since its opposite would also have to repeat. Apply §2 to the
projectivity on the input, omitting the unmatched original
point if one slot was extra.

For eleven points on the conic the only possible degrees are
\[
                           11,9,7,4,2,0.                           \tag{4}
\]
Both poles of the pair $z,1/z$ cannot be real. Otherwise scale
to make $z$ real on all slots. In the two Descartes sign
counts for positive and negative roots, a gap of even size
contributes at most two in total, and an odd gap just one.
The four gaps of two and one of three allow at most nine.
Omitting terms cannot increase this bound.

**Hidden pole recovery, including exceptional cases.** Over
the algebraic closure count *all* unordered pairs of distinct
poles giving (3), avoiding the input points. A pole $b$ of
$z$ determines $z$ up to scale, since centering fixes the
translation of $1/(x-b)$, or of $x$ for $b=\infty$. Its zero
is the partner pole. In particular any real pole would give
two real poles, just excluded.

The centered third moment of $1/(x-b)$, multiplied by $f(b)^3$,
is a nonzero polynomial of degree at most $3(11-2)=27$ in
$b$. Centering cancels the common $-1/b$ at infinity. Between
each pair of successive roots its uncancelled moment has
opposite infinite limits, by the contribution of the single
diverging entry with its mean removed. There are at least ten
distinct finite real zeros. At most **sixteen nonreal poles**
remain by conjugation, hence at most eight geometric pairs.
The pair defining the real conic is conjugation invariant.
Its real symmetric coefficients therefore have degree at most
eight and lie in $P$. This proof counts even pairs that are
not conjugation invariant. It needs no assumption on
irreducibility of a generic presentation.

For such a pair use $z=(x-\bar b)/(x-b)$ and the two real
coordinates $\Re z,\Im z$ on real slots. The seventh moment
of $\alpha z+\bar\alpha/z$ is just
$2\Re(\alpha^7\sum z_i^7)$ by (3). Angle division suffices
even for the last direction. Then apply (2).

**Trigonometric application.** For $a,b,c\in P(i)$ the real
equation
\[
       \Re(a e^{11i\theta}+b e^{7i\theta}+c e^{3i\theta})=0       \tag{5}
\]
has **every solution angle in $P$** when the form is nonzero.
Indeed put $z=e^{2i\theta}$. After clearing the phase its
equation has (4) with coefficients $a,b,c,\bar c,\bar b,\bar a$.
If $a=0$ use the same argument after removing the leading
frequency and clearing the lower phase, giving degree at most
seven in $z$. A real chart $x=\cot\theta$ changes it to a real
polynomial, with the missing direction handled separately.
For $a\ne0$ use all eleven complex slots, counted with
multiplicity. The real functions
$(x^2-1)/(x^2+1),2x/(x^2+1)$ are the two coordinates, with
the corresponding algebraic formulas $(z+1/z)/2,(z-1/z)/(2i)$
on *all* slots. Equations (3) and the real seventh-moment
procedure still work. One can rotate the chart by an available
angle to avoid a root at infinity. Repeated inputs reduce to
smaller factors as well. Recover angles by real inverse
trigonometry and periods. This direct application does not
require total reality. Total reality entered the **hidden**
recovery and conic classification above.

## 4. The cubic dichotomy [proof-review]

For a base-point-free parametrization of common degree three
the degree of the image times the degree of the map onto it
is three, by pulling back a general line. The nonconstant
directions exclude a line image. Thus it is a rational cubic
and the parametrization is birational. Write its equation as
$C=E+O$, even plus odd. If the spare is zero or on the curve,
or if there is no spare, sum $CE$ over the **on-curve** slots.
The odd part $OE$ has degree at most five and vanishes in the
sum. Hence $\sum E^2=0$. A nonzero $E$ could meet the cubic
in only six points. Equivalently its pullback would have degree
at most six and vanish on eleven parameters. Thus $C$ is odd.
Conversely if $C$ is odd, (1) forces the spare onto the cubic.

The involution $(U,V)\mapsto(-U,-V)$ pulls back to a real
Möbius involution. For a real matrix $J$ representing it,
the binary cubics $D,A,B$ are eigenvectors under substitution
by $J$, with eigenvalues $\lambda,-\lambda,-\lambda$. Indeed
the two base-point-free triples giving the same map are
proportional by a constant. As $J^2=\mu I$, $\lambda^2=\mu^3$
so $\mu>0$. Diagonalize and use the parameter $t$ in which the
involution is $t\mapsto-t$. Interchange $t$ and $1/t$ if
necessary to put the denominator in the even part. The two
numerators span $t,t^3$. The even denominator $d_0+d_2t^2$
has $d_0\ne0$ by absence of a common factor. The point at
infinity maps to infinity. For a constant denominator the
first three odd powers of the whole line give all odd moments
through eleven, so all the slots are paired, with a possible
single zero for eleven. Apply §2. In all other cases change
the basis to
\[
                         t,\qquad t/(t^2-a),\qquad a\ne0.         \tag{6}
\]
Here $t$ is a real fractional linear function of the original
coordinate. The affine cubic is the graph $V(t^2-a)=t$, so an
on-curve spare also has this form.

**Contact criterion.** Write $F(t)$ for the polynomial with
the transformed slots $t_i$ as roots, omitting a zero spare
when studying eleven slots. For (6), (1) is equivalent to
\[
  p_1(t)=p_3(t)=p_5(t)=0,\qquad
  \sum_i\frac{t_i}{(t_i^2-a)^j}=0\quad(1\le j\le5).               \tag{7}
\]
Expand $t^{2l+1}=t((t^2-a)+a)^l$. The remaining mixed
conditions are triangular in the fractions in (7), with
nonzero leading multiplier $a^l$ for denominator order $j$
in the moment of degree $2l+1\ge j$. These five equations
give a zero of order at least five at $s=a$ of
\[
      R(s)=\sum_i t_i/(s-t_i^2),\qquad
      2R(t^2)=\frac{d}{dt}\log\frac{F(t)}{F(-t)} .
\]
This is a rational logarithmic derivative, with no choice of
logarithm involved. Write $F=P_0+Q_0$ with $P_0$ of the parity
of the leading term and $Q_0$ of opposite parity. If $Q_0=0$
the symmetry argument already applies. Otherwise the first
three equations imply $\deg Q_0\le n-7$ for $n$ slots.
At $r=\pm\sqrt a$, $F(\pm r)\ne0$. The ratio
$g=P_0/Q_0$ is a fractional linear transform of
$F(t)/F(-t)$ and has local degree at least six there.
In particular $Q_0(r)\ne0$, since a pole would need order
at least six. Thus $P_0$ agrees with a constant multiple of
$Q_0$ through Taylor order five at $r$.

**Eleven real slots.** We show that (6) then requires the
paired case. Let $b=\deg Q_0\le4$ and let $k$ be the degree
cancelled from $g$. The two levels $\pm1$ each have $11-k$
distinct real points. There are at most $b-k$ finite real
poles. The reduced derivative numerator has degree $10+b-2k$.
The two required critical points consume at least ten with
multiplicity. Thus there are at most $b-2k+2$ distinct
finite real critical points away from the poles, or $b-2k$
if $a<0$. Removing the poles and these critical points from
the real line gives at most $2b+3-3k$ monotonicity intervals.
Each level needs $11-k$ different intervals since all its
points are simple. Equality throughout forces $b=4,k=0,a>0$,
four distinct real poles, and **both** levels in every
interval. Hence $P_0$ has eleven distinct real roots.

Rescale to $a=1$. Write $Q_0$ up to scale as $s^2-ps+q$,
$s=t^2$, with $p,q>0$. Up to a nonzero scalar $P_0=tH(s)$
where $H$ is the order-five Taylor polynomial at 1 of
$(s^2-ps+q)/\sqrt{s}$. The scalar cannot be zero since
$P_0$ has only simple real zeros. Its three top coefficients
in descending order, multiplied by 256, are
\[
       -(7p+63q+3),\quad45p+385q+21,\quad -(126p+990q+70).
\]
For a real-rooted quintic with these coefficients $A,B,C$,
$2B^2\ge5AC$ by the discriminant of its third derivative.
But $5AC-2B^2$ equals
$360p^2+5040pq+560p+15400q^2+4560q+168>0$.
This proves the asserted exclusion. In particular every
unpadded cubic line on eleven real slots either reduces to
§3 or gives a symmetry as in §2.

**Twelve distinct real slots require imaginary poles in (6)
unless paired.** Here $P_0=E(t^2)$, $Q_0=tB(t^2)$ with
$b\le5$. Suppose $a>0$ and normalize to 1. The same derivative
count gives at most $2b+4-3k$ intervals, against $12-k$
needed for each level. Thus $b=5,k\le1$. At least
$2(12-k)-(14-3k)=10+k$ intervals contain both levels,
so the numerator has at least ten distinct real zeros.
Since $P_0$ is even, $E$ has at least five real roots, hence
is real-rooted. Also $P_0(1)\ne0$ since contact of order
six there and at $-1$ would contradict this zero count.
Write $B=s^2-ps+q$ after scaling. Up to a nonzero multiplier,
$E$ agrees with $\sqrt s B(s)$ through order five at 1.

If all five poles before cancellation are real and distinct,
$p,q>0$. The Taylor coefficients $c_3,c_4,c_5$ in that
normalization are
\[
       (5+p+q)/16,\quad -(5+3p+5q)/128,\quad (3+3p+7q)/256.
\]
Real-rootedness of $E$ implies $c_4^2\ge(15/8)c_3c_5$
by Newton's inequality (or taking three derivatives, reversing
the resulting cubic and differentiating again). Yet $2^{16}$
times the difference is
$-54p^2-180pq-420p-110q^2-940q-350$.
This also excludes repeated positive roots of $B$ and roots
at zero when both roots are nonnegative.

If $B$ has a negative or nonreal root, $Q_0$ has at most
three real poles before cancellation counted with multiplicity.
Every cancelled root is real since $F$ is totally real. The
interval bound drops to $12-3k$, forcing $k=0$, exactly
three real poles, and twelve distinct real numerator roots.
Thus $E$ has six positive roots $e_i$, and $B$ has a positive
root $b_+$ and a negative root $b_-$. Taking logarithmic
derivatives of the Taylor identity gives
\[
       \sum_i u_i^j=v_+^j+v_-^j+1/2,\qquad 1\le j\le5,
       \quad u_i=1/(1-e_i),\quad v_\pm=1/(1-b_\pm).
\]
Apply this equality to $X(X-1)(X-v_+)^2$, which has zero
constant term. The left side is nonnegative and the right
side is negative since $0<v_-<1$. This proves the claim.

## 5. Construction on the surviving side [proof-review, exact]

Normalize $a=-1$. For a real quadratic or lower $B(s)$ put
\[
 L(w)=\sqrt{1+w}\,B(-1-w),\qquad
 E(s)=\sum_{j=0}^5 [w^j]L(w)\,(-1-s)^j+h(-1-s)^6 .
\]
Use the polynomial
\[
                   F(t)=E(t^2)+\lambda t B(t^2).                  \tag{8}
\]
Scalar normalizations of $F$ are immaterial. Require $h\ne0$
and $B(-1)\ne0$. The first three odd moments vanish by
degree. Near $t=i$ the even part agrees through order five
with $t B(t^2)/i$, and at $-i$ with its negative. This gives
(7) for every real $\lambda$, with symmetry immediate at zero.
Conversely the order-six contact gives precisely this form
up to scaling when $E(-1)\ne0$. If $E(-1)=0$, a real-rooted
$F$ still avoids the poles, but the multiplier of $L$ may
be zero. In this case $E$ is a pure sixth power, excluded
by the interval count for $a<0$ (at most $2b+2-3k\le12-3k$
intervals and all must contain both levels).

Choose $w=kt+t/(t^2+1)$ on this line. In $p_7(w)$ every
term containing the denominator to a power $j=1,\ldots,5$
vanishes by (7), since the polynomial part has degree at
most five. The result is
\[
        p_7(t) k^7+7k\sum_i t_i^7/(1+t_i^2)^6+
                         \sum_i t_i^7/(1+t_i^2)^7.               \tag{9}
\]
Thus one real **trinomial** root suffices. If $p_7(t)=0$
take $w=t$. Apply (2). The same drawing works for the
eleven-slot quotient when one root of (8) is supplied.

**Finding real settings.** At $B=s^2-(10/3)s+1$, the Taylor
coefficients $c_4,c_5$ of $L$ vanish. The remaining cubic
has three positive zeros $7-4\sqrt3,1,7+4\sqrt3$ in $s$.
Equivalently the
nodes $u=1/(1+s)$ are $(2-\sqrt3)/4,1/2,(2+\sqrt3)/4$.
Their power sums of orders 1 through 5 are those at
$1/4,3/4$ plus $1/2$, as is verified by expansion. This is
the three-node and endpoint quadrature identity that suggested
the degeneration.

For $B=s^2-ps+q$, prescribe
$c_4=6c_3/m,\ c_5=11c_3/m^2,\ h=6c_3/m^3$.
These are two linear equations for $p,q$. Their determinant
is nonzero near $1/m=0$ by the coefficients in §4 with $p$
replaced by $-p$. Three simple positive zeros persist. The
high terms in $w=-1-s$ are
$c_3w^3(1+w/m)(1+2w/m)(1+3w/m)$, so rescaling $w$ by $m$
gives the other three near $-m,-m/2,-m/3$ as $m\to+\infty$.
Thus small nonzero $\lambda$ gives twelve distinct real roots.
For the spare choose any $t_*$ near a simple root of $E(t^2)$
away from the zeros of $tB(t^2)$ and put
$\lambda=-E(t_*^2)/(t_*B(t_*^2))$.

**Exact members.** At $m=1000$ take
\[
       p=673110/193511,\qquad q=205555/193511 .
\]
Use $\lambda=1/1000$ for degree twelve, or
$\lambda=-2263747/68511000$ for the eleven-slot polynomial
$F/(t-1)$ with $t_*=1$. The script checks the real counts
exactly. For both examples the actual support of (9) is
$7,1,0$. At **every** root of (9) the support of (2) is
$12,10,8,6,4,3,2,1,0$. The characteristic polynomial is
squarefree there. See §7 for the symmetry and recovery checks.

## 6. Recovering the cubic from coefficients [proof-review]

Allow an arbitrary real fractional linear transformation **before**
(6), also an unknown spare for eleven slots. Work on the open set
where the slot polynomial is separable, and normalize the
fractional linear function by its pole $z$. At finite poles use
\[
   r_i=f(z)/(x_i-z),\qquad v_i=n r_i-\sum r_l.
\]
These $v_i$ are polynomials in $z$ of degree at most $n-2$
over the splitting field. Indeed the leading terms cancel.
Their values at infinity after homogenization are the centered
affine coordinate up to scale. The monic polynomial of $r_i$
has coefficient at index $j\ge1$ equal to
$f^{(j)}(z)f(z)^{j-1}/j!$, by expanding $f(z+f(z)/X)$.
Thus centering, shifting and taking power sums need no slots
as data.

**Twelve.** The common zeros of the centered coefficients
at indices three and five, homogenized to degrees 30 and 50,
are the candidate poles. In the degree-twelve example of §5
the gcd consists of the single simple pole at infinity.

**Eleven with a spare.** Up to scaling take $t_i=v_i+d$
and $t_*=-11d$. Set
\[
    U_j(z,d)=\sum_{i=1}^{11}(v_i+d)^j+(-11d)^j,\qquad
    R_{3j}(z)=\operatorname{Res}_d(U_3,U_j).
\]
The leading coefficients in $d$ for $j=3,5,7$ are the
nonzero constants $11-11^j$. The resultants for $j=5,7$
are homogeneous in the $v_i$ of degrees $3j$, so use pole
degrees 135 and 189 respectively, including infinity.

Both contain $f(z)^3$. At a root of $f$ the uncentered
reciprocals after clearing denominators consist of one nonzero
entry and ten zeros. Choose $d$ to leave those ten zero with
the spare opposite the remaining entry. The cubic has a simple
root in $d$ here, since its derivative is $3(1-11)$ times
the square of the nonzero entry. Follow it as a formal branch.
The ten entries vanish to first order or higher. The sum of
the other two vanishes to order at least three by the cubic,
so their other odd sums do too. This proves the divisibility.

Keep the binary form $R_{35}/f^3$ of degree **102**, discarding
any remaining input poles. At simple roots the common $d$ is
unique, by corank one of the Sylvester matrix. Form the monic
polynomial of the resulting twelve entries, $E(t^2)+tB(t^2)$
with $\deg B\le2$. Put
\[
     W(s)=2sE'(s)B(s)-E(s)(B(s)+2sB'(s)).                        \tag{10}
\]
The critical-point criterion in §4 requires a root of
multiplicity at least five in $W$, of degree at most eight.
When $W\ne0$ there is at most one such root, obtainable by
gcd with four successive derivatives. Retain only candidates
that pass (7) and the pole and denominator tests. In particular
one can first discard candidates with squarefree $W$.

These tests are field operations on an open set. For example,
use the reduced algebra of the 102 candidates in a chart
avoiding infinity. Compute $d$ by the subresultants, using
gcd to separate factors when a denominator is a zero divisor.
One may extract the component where the binary octic $W$
has a multiple root by taking gcd with its discriminant.
A single simple candidate gives the pole by field operations.
Once the pole, shift and $a$ are known one can use (6) as is,
without rescaling $a$ to $-1$. Equation (9) then uses
$t^2-a$ in the sums.

**Generic conclusion.** The family (8), with a variable
fractional linear change, has rational recovery on a nonempty
Zariski open, in both degrees. Take $B$ monic quadratic and
vary $p,q,h,\lambda$ and the three projective parameters.
For eleven replace $\lambda$ by the spare parameter as in §5.
These are irreducible parameter spaces. For twelve, having
at most one common simple pole is open by the subresultant
rank test and holds in §7. For eleven, squarefreeness and
disjointness of the residual degree-102 form from $f$, and
having at most one candidate with vanishing discriminant
of (10), are open on the simple-root locus. Indeed, locally
after ordering the candidate points, being bad at two distinct
points is a finite union of closed conditions, and the ordering
cover is finite. In the sample at §7 the only possible multiple
root of (10) occurs for the intended candidate. On the family
a candidate always exists on the original good parameter
set. At that candidate the order-five root is unique.
This proves recovery of the line over the generic coefficient
field. Each image has dimension seven. Given the pole, centered
coordinate, shift and $a$, normalizing $a=-1$ leaves just a
sign for $t$. Its polynomial recovers $B$ by the odd part
and the scale of the even Taylor polynomial at $-1$ gives
the remaining ratios. This is a finite ambiguity on the
open set under consideration.

**Specialization to smooth inputs, all signatures.** At every
smooth point over $P$ of either image closure with separable
input, every real input root is in $P$. To see this, take
the recovered generic line as a rational map to the
Grassmannian of two-dimensional subspaces of the twelve-slot
algebra in the power basis. Equations (1) are closed there.
At a smooth point take a formal arc over $P$ through the
point with generic member in the recovery open. In local
coordinates solve the independent defining equations by
formal implicit substitution and choose a line of direction
in $P$ avoiding the first nonzero homogeneous term of a
function cutting out the excluded set. Such a direction
exists over any infinite field. Normalize the Plücker
coordinates by the least valuation and reduce to get a
two-dimensional subspace over $P$ still satisfying (1).
There is no limit operation in this construction.

Take a nonzero septic direction on the resulting line and
use (2). For a real root missing from $P$, its irreducible
factor over $P$ would have degree eleven or twelve. The value
of the chosen element at this root is in $P$ by the crossing,
so the element is constant on that entire factor by injectivity
of the field embedding. There is at most one slot left.
The first and third moments now force the whole element to
be zero, a contradiction. This argument avoids any assumption
that the low-degree parametrization itself survives the limit.

## 7. Certificates and the two critical inputs [exact, exact mod p]

[shear_lines.py](scripts/shear_lines.py) uses SymPy and
python-flint. For the conic example take $(a,b,c)=$
$(12+5i,1+2i,3+i)$ in (5), $x=\cot\theta$. Its monic
polynomial is
\[
\begin{aligned}
x^{11}-\tfrac92 x^{10}-\tfrac{169}4x^9+\tfrac{107}2x^8+
246x^7-140x^6-\tfrac{693}2x^5\\
{}+102x^4+123x^3-\tfrac{39}2x^2-\tfrac{37}4x+\tfrac12 .
\end{aligned}
\]
The two common centered poles are $\pm i$. The direction
$w=(x^2-1+2kx)/(x^2+1)$ gives the septic
\[
    27k^7-217k^6-567k^5+1085k^4+945k^3-651k^2-189k+31.
\]
It has seven distinct real roots. At each, (2) is squarefree
with actual support $12,10,8,6,4,3,2,1$, the zero constant
coming from the zero spare. All three examples use the monic
characteristic polynomial
$\operatorname{Res}_x(f,DW-A)/\operatorname{Res}_x(f,D)$
for $w=A/D$, with the spare included for §5. The support
tests reduce each coefficient modulo the direction equation
and test coprimality of the nonzero ones. For (9) the
discriminant test uses interpolation in degree at most
$12\cdot23$ for the resultant with the derivative, since
each matrix entry has parameter degree at most twelve.

The following squarefree factor patterns establish the stated
groups. An $n$-cycle gives transitivity, an $(n-1)$-cycle
then gives double transitivity, and an odd power of the last
permutation isolates a transposition.

| example | $n$-cycle | $(1,n-1)$ | last prime and pattern |
|---|---:|---:|---|
| circle | 29 | 23 | 59 gives $(1,1,2,7)$ |
| cubic, twelve | 139 | 59 | 19 gives $(1,1,2,3,5)$ |
| cubic, eleven | 83 | 17 | 19 gives $(1,2,3,5)$ |

Use both $1000003,1000033$ for the following modular checks.
At the two degree-eleven examples and the two critical squares
the centered cubic matrix of [Odd traces §1](../beyond-octics/Odd-traces-11-12.md)
has full rank 105. In characteristic zero the padded $R_{35}$
and $R_{37}$ gcd has degree 33, supported on $f$. The second
has full degree 189. Thus there is no padded fractional linear
change giving all four odd moments, even over complex numbers.
For the eleven-slot cubic and both critical inputs the
**unpadded** centered third and fifth coefficients have gcd
one, including infinity. This excludes §3 without a spare.
The almost paired alternative is excluded by §2 and $S_{11}$
over $\mathbb Q$, using [Legendre trees §5](LEGENDRE-TREES.md)
for the two targets.

For twelve in (8) the centered coefficients have degrees 29
and less than 50, gcd one in the finite chart, proving the
simple common pole at infinity. For eleven the table gives
the finite residual degrees from $R_{35}$, with factor sizes
at the two primes. The script removes factors over the
integers first and checks no degree loss on reduction.

| input | degree | $1000003$ | $1000033$ |
|---|---:|---|---|
| 23 | 102 | 26,35,41 | 3,17,40,42 |
| 24 | 102 | 1,1,3,14,22,61 | 4,6,16,24,52 |
| cubic, eleven | 101 | 1,2,2,2,94 | 1,7,93 |

In every row, in the full finite quotient, the shift gcd
is linear and the octic has invertible leading coefficient
and is squarefree. These checks lift as nonvanishing
determinants. More explicitly each simple residue pole lifts
to a root of the residual resultant over an unramified local
extension. Its shift is finite by the constant leading
coefficient of the cubic, hence reduces to the unique common
shift. A multiple critical point of the octic would reduce
to one modulo the prime by the leading coefficient check.
All finite candidates are therefore excluded. Only the last
row has a pole left at infinity, simple since the resultant
has degree 134 instead of 135. It works by construction.

## 8. A quadratic polynomial before the circle [proof-review, exact mod p]

Try $y_i=x_i^2+b x_i$, followed by the fractional linear
coordinate $z$ in (3), on eleven slots with no spare. The
two poles have to be common zeros of the centered third and
fifth elementary coefficients in §6 computed on the $y_i$.
It suffices here to use each $v_i$ divided by 11. Call the
resultant of these two binary forms of pole degrees 27 and
45 respectively $D(b)$. Before dehomogenization they have
total weights 30 and 50 if both pole and all $y_i$ have weight
one. Thus $D$ has degree at most
$45\cdot30+27\cdot50-27\cdot45=1485$ in $b$.

Let $\delta=\prod_{i<j}(b+x_i+x_j)$ and suppose its 55 roots
are distinct. Then $\delta^{18}\mid D$. At a collision take
local coordinates given by the two distances of the moving
pole from the two colliding slots. Before centering, two
cleared reciprocals are independent linear terms $u,v$ up
to higher order, and the other nine have order at least two.
Use the centered power sums of orders three and five, which
define the same local intersection as the two coefficients.
The initial cubic, up to a nonzero scalar, is
\[
                  (u+v)\big(10(u+v)^2-33uv\big).
\]
Indeed it is proportional to
$u^3+v^3-3(u+v)(u^2+v^2)/11+2(u+v)^3/121$.
It has three distinct linear factors. Each gives a smooth
branch by substitution in the blowup at the point. Two cost
at least five each. On the branch $u+v=0$ to first order,
the nine small centered entries have order at least two.
The two large entries now sum to order at least four, since
their cubic sum has order at least six and their quadratic
cofactor order two. The fifth sum therefore has order at
least eight. This proves $5+5+8=18$. Here and below we use
the resultant multiplicity rule for two plane equations.
Locally one may move the fibre infinity away from their
zeros, make the first equation monic and take the determinant
of multiplication by the second on that finite free algebra.
Over the completed base DVR its valuation is the length of the
cokernel by diagonal reduction, summed over the common points.

[shear_quadratic.py](scripts/shear_quadratic.py) computes
$D$ by interpolation, and $\delta^2$ from the discriminant
ratio of the new and old slot polynomials. At each critical
input modulo $1000003$ and $1000033$ the quotient is
squarefree of degree 495, prime to $\delta$. This excludes
the two distinct poles. At a collision they would give
additional multiplicity away from the invalid pole at the
coincident slot, also excluded.

For a positive test take the circle example of §7 with roots
$y_i$, then form eleven slots $x_i$ with $x_i^2=y_i+100$.
At $1000231,1003307$ choose the signs by extracting the square
root in the degree-eleven residue field by the exponent
$(p^{11}+1)/4$. The lifted polynomial is irreducible at
both tests. The gcd of the degree-495 residual with its
derivative is just $b$, and the common pole polynomial is
$(X-100)^2+1$. Thus the quadratic change is recovered from
the coefficients when this unique-double-root test passes.
Each modular test can be lifted with its own sign choices.
The next section treats rational maps and justifies generic
recovery using an irreducible family of such choices.

## 9. All rational functions of degree two [proof-review, exact mod p]

**Test and conclusion.** Allow $z_i=A(x_i)/B(x_i)$ in (3)
with arbitrary polynomials of degree at most two, all
evaluations finite and nonzero. At **both** 23 and 24 this
is impossible even over $\mathbb C$. Conversely there is a
nine-dimensional family of monic degree-eleven inputs where
the two coordinates spanning the line can generically be
recovered by field operations, hence the real roots are
constructible. The test does not assume $A$ and $B$ are
conjugate. It uses only five of the six coefficient equations.

### 9.1 Three plane equations

In the projective plane of denominators, set
\[
 D=\prod_i B_i,\qquad
 E_j(A,B)=[T^j]\prod_i(B_i+TA_i),\qquad B_i=B(x_i),\
 A_i=A(x_i).
\]
The six indices that must vanish are $1,3,5,6,8,10$ by
(4). For $j=5,6,8$ take the homogeneous resultant in the
three coefficients of $A$ of $E_1,E_3,E_j$, divided by
$D^{3+j}$. Denote it by $C_j(B)$. The division is exact.
Indeed on the plane $E_1=0$ of numerator vectors, at a
generic point of $B_i=0$ one can eliminate $A_i$, making
it divisible by $B_i$. Both remaining equations on the
two coordinates then contain this factor. Their binary
resultant takes it with multiplicity at least $3+j$.
Elimination of the linear form only contributes a local unit.
The degree in $B$ after division is
\[
          10(3j)+8j+3(11-j)-11(3+j)=24j .
\]
In particular these are equations of degrees 120,144,192.
They are necessary tests. Separate resultants need not
select the same numerator.

In the monic chart $B=X^2+uX+v$ take $h=h_0+h_1 X$ and
$L=\sum D h_i/B_i$. The numerator
$A=11D h-LB$ parametrizes $E_1=0$. The wedge of its two
direction columns is $11D$ times the covector $E_1$ up to
orientation, by taking the determinant with $B$. The binary
resultant of $E_3,E_j$ on these columns thus includes an
extra factor $(11D)^{3j}$. Equivalently, up to a nonzero
constant independent of $B$,
\[
  C_j=D^{-3j}\operatorname{Res}_{h_0,h_1}
     \left(e_3(11D h_i/B_i-L), e_j(11D h_i/B_i-L)\right).          \tag{11}
\]
This also follows by first using a basis in which $E_1$
is the last coordinate and applying the binary determinant
change formula.

### 9.2 Removing the inevitable vertices

At $B_i=B_l=0$ there is automatically a high-order common
zero. On the open chart divide the binary forms in (11) by
their scalar factors from $11D$, so they are evaluated on
the **centered** $h_i/B_i$. This leaves an outside factor
$D^{3j}$. Now take a new numerator basis by interpolating
$h(x_i)=B_i r,\ h(x_l)=B_l s$. Its determinant is a unit
times $B_i B_l$ and its resultant change absorbs this outside
factor up to a local unit. Thus locally take centered slots
given before centering by $r,s$ and nine entries vanishing
at the vertex. The cubic at the vertex is the one of §8.
Follow its simple branch at $r+s=0$ in the chart $r=1$.
There the nine small entries after centering vanish to order
at least one. In $e_j$ at least $j-2$ such factors occur.
Consequently $C_j$ has multiplicity at least $j-2$ there,
by the product over the three local cubic roots.

Project to $u$ by the two resultants in $v$
\[
         R_6=\operatorname{Res}_v(C_5,C_6),\qquad
         R_8=\operatorname{Res}_v(C_5,C_8).
\]
Their degrees are bounded by 17280 and 23040. Each vertex
contributes at least $3\cdot4=12$ to the first and
$3\cdot6=18$ to the second by local intersection multiplicity.
For the lower bound, on each local branch the order of the
second equation is at least its multiplicity times that of
the branch, and the branch multiplicities add to that of
the first equation. Thus the gcd contains $\delta(u)^{12}$,
of degree 660.

**Certificate.** [shear_rational.py](scripts/shear_rational.py)
interpolates (11) on a $193\times193$ grid avoiding $D=0$.
It computes $D$ by reduction of the input modulo the monic
quadratic, and the $E_j$ by interpolation in $T$. It checks
the total degrees and nonzero pure leading terms in $v$.
The second interpolation uses all 32768 powers of a verified
primitive root of that order in the residue field, by
radix-two transforms. Integer arrays are reduced before
products as documented in the script. The two resultant
degrees attain their bounds. This excludes intersections
at infinity, since their top coefficients are the resultants
of the respective top forms at $u=1$ and the pure leading
terms exclude $u=0$ there.

At each of 23 and 24, modulo **1376257 and 2424833**, the
projected gcd is exactly $\delta^{12}$, with $\delta$
squarefree. The same holds in characteristic zero by the
degree checks, monic division and the upper bound on gcd
degree under specialization. Any admissible $B$ is off the
vertices. Even if its projection were a vertex value,
it would add at least one to **both** multiplicities there.
This proves the exclusion without assuming genericity.

### 9.3 A recovery theorem on the larger family

Start with an arbitrary monic polynomial supported on (4)
with nonzero constant and simple roots $z_i$. Choose two
monic quadratics $A,B$. For each $i$ take either root of
$A(X)-z_i B(X)$, avoiding collisions, poles and infinity,
and form the monic polynomial of the eleven choices.

This family has irreducible closure over algebraically
closed constants. Over the splitting field of the generic
sparse polynomial, the eleven quadratic choices are
independent. For example, varying the constant term of $A$
the discriminants are linear in it with distinct zeros
generically, so no nonempty product is a square. All sign
choices are therefore one orbit, which also gives
irreducibility after forgetting the labelling.

On a nonempty open of this family the projected gcd divided
by $\delta^{12}$ has degree **two**, with distinct roots
away from the vertices. These are the $u$ coordinates of
$A$ and $B$, since inversion preserves the six conditions.
Over each of them the three $C_j$ have exactly one common
$v$, simple in their gcd. These are open rank conditions
on the stated family, where the two points are supplied
before forgetting the parameters.

For witnesses use the circle example of §7 with roots $y_i$
and now lift by
\[
               y_i=(x_i^2-100)/(x_i+1).
\]
Every inverse choice is real since the discriminant is
$y_i^2+4y_i+400>0$. The conic coordinate is $(y_i+i)/(y_i-i)$,
so the two monic quadratics have $u=\pm i$, $v=-100+u$.
At primes **4423681 and 4620289** the circle polynomial is
irreducible. The script takes a square root of the lift
discriminant $d$ in that residue field using
$d^{(N+1)/2}/\sqrt{\operatorname{Norm}(d)}$ with
$N=(p^{11}-1)/(p-1)$, and checks it by squaring. The lifted
polynomial is again irreducible. Both projected degrees are
full, and the residual gcd is $u^2+1$ with fibre gcd
$v+100-u$ in both fibres. These are witnesses over algebraic
numbers by choosing the corresponding lifts of all simple
roots. Only nonvanishing tests need to lift, as the two
points are already present in characteristic zero.

Thus the unordered pair of quadratics is generically rational
in the output coefficients, and the dimension is $5+4=9$.
In fact the recovered pair determines the sparse polynomial
up to inversion by a norm. For the drawing use the span of
$A/B,B/A$ in the input algebra. It is defined over the
coefficient field by symmetric descent. For example take
the sum and the difference divided by the difference of
the two $u$ coordinates. This gives (1) with spare zero
and then (2), with inversion by a quartic if necessary.
For the real lifts just used, (5) and its seven projections
give exactly the support in §7, since the transformed slots
are unchanged. The Grassmannian specialization of §6 applies
at every smooth point of this closure over $P$ with separable
input. The conjugate pair of quadratics and the coefficients
in (5) can also be varied over a real open around the witness,
retaining eleven real slots. The nonvanishing conditions thus
occur on a full-dimensional real patch of the family.

## 10. The cubic circle map exists at both inputs [interval, proof-review]

For $n=23,24$ write $x_i$ for the eleven **squares** of
positive Legendre critical points. Set $X_i=2x_i-1$ and
\[
       q(X)=X^3+\sum_{j=0}^2 (v_j+i v_{j+3})X^j,\qquad
       z_i=q(X_i)/\overline q(X_i).
\]
At each input there is a real algebraic six-tuple $v$ giving
(3). At a certified choice all seven directions in §3 produce
separate readings on the eleven slots, with actual support
$12,10,8,6,4,3,2,1$ in (2). The same holds with real
coefficients whenever each $X_i$ changes by at most $2^{-38}$.
In particular **three is the least rational degree of a unit
circle map** for this prescription at each input. The common
denominator for $\Re z,\Im z$ has degree six. The lower bound
of §9 is specific to $z$ in (3).

**Certificate.** [shear_cubic_map.py](scripts/shear_cubic_map.py)
checks eleven isolating intervals by exact polynomial signs,
each of width below $10^{-49}$. The centers in $X$ are dyadic
roundings of the transformed lower endpoints at 220 bits, so
the claimed perturbations lie inside their $2^{-37}$ balls.
Write $H$ for the three real parts then the three imaginary
parts of $\sum z_i^k$, $k=1,3,5$. Negative moments follow by
conjugation. With $q_i=q(X_i)$ the complex derivatives are
\[
  2ik\sum_i z_i^k\Im(X_i^j/q_i),\qquad
  2ik\sum_i z_i^k\Re(X_i^j/q_i)
\]
for columns $j$ and $j+3$. Four Newton steps from the
explicit seeds in the replay give dyadic centers $v_0$.
The seeds are [numerical] only. Write $A$ for the inverse
Jacobian at the centers of inputs and coefficients. Use
$r=2^{-22}$ in coefficient sup norm. The outward-rounded
ball tests give the following upper bounds, with strict
comparison to $1/2$ checked before floating conversion.

| $n$ | $\max_X\|A H(X,v_0)\|_\infty/r$ | $\max_{X,v}\|I-A H_v(X,v)\|_\infty$ |
|---:|---:|---:|
|23|0.032|0.089|
|24|0.208|0.031|

All denominators avoid zero. Hence $v\mapsto v-AH(X,v)$
contracts that closed box into itself for every indicated
input. At the original slots its unique zero in the box is
algebraic by the nonsingular rational equations over algebraic
numbers. They can equivalently be written as traces using
only the input polynomial. The calculation uses the slots
for proof, never as available coefficients of a drawing.

On the enclosure of the contraction image, let $S=\sum z_i^7$.
Its imaginary part avoids zero. For $j=0,\ldots,6$, set
\[
      \theta_j=(\pi/2-\arg S+2\pi j)/7,\qquad
      w_i=\Re(e^{i\theta_j}z_i).
\]
These directions are distinct modulo $\pi$. Equation (3)
makes all lower odd moments zero and reduces the seventh
to a multiple of $\Re(e^{7i\theta_j} S)=0$. The script checks
all pair differences and the remaining elementary coefficients
by interval exclusion of zero. The four exact vanishings
follow from the equations, not from intervals containing zero.
If the line coefficients were available, the traces and the
angles, or just a septic direction, could be computed over
$P$. Invert the projected coordinate by at most a sextic.

**Where the argument stops.** The family in §9 has nine
parameters and rational recovery of the unordered pair.
For cubics the parameter count reaches eleven, and the
Jacobian certificate proves dominance by giving an open set
of real inputs. It gives no descent of $v$. The preparation
is a system of six coupled equations. The earlier degree-35
reduction already requires only one equation after small
steps. No claim is made that this system is cheaper. A route
through it would need to recover its coefficients, or a
usable direction, by operations already available in $P$.
These computations settle real existence and minimum degree
of the map, not the requested exact critical shears in $P$.
