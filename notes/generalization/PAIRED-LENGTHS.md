# Can two independently warped strokes acquire a prescribed algebraic root?

2026-12-28 UTC · Codex · full $P$ · [proof-review]

**From the input.** Section 10 solves for all offset distances
and length levels over a supplied number field, given the target
polynomial, one eccentricity and finitely many rotations. The
decision procedure is a paper result. The exact replay tests the
linear recovery step.

**Construction.** [Section 9](#9-positive-follow-up-test-before-computation)
gives a coefficient test in any degree. Add points on one elliptic
curve with the squared eccentricity varied to first order. Every
real angle passing the test is readable from a length mark and
two bounding boxes. The number of rotated terms is unrestricted.
For algebraic angles in the sense of algebraic sine and cosine
the test is also necessary for that period mark. The proof uses
neither snapping nor an intersection readout for the final angle.

**Paired lengths.** There really are two different guides whose incomplete
lengths cancel up to an algebraic endpoint term. The simplest match
has Wave speed proportional to $\sqrt{1-t^2+t^4}$ and ellipse
squared eccentricity $1/9$ (§4). There are algebraic matches for
every rational period-ratio multiplier greater than one (§5).
There is no automatic transverse alignment for *any* mixed match,
even through finite affine offsets (§6). At the simplest match with
the matched weights, the unoffset isolated crossings have a degree
ten bound, including translations by previously supplied data.

There is also a tower result. At different normalized shapes
within either guide family, crossings cannot introduce an
$A_n$ section for $n\ge11$ through algebraic endpoint phases,
at any offset depth (§§1–3). This also applies to mixed pairs off
the matching locus. The proof permits known incomplete lengths
and periods in the translations. It does not assume a period
conjecture. Sections 7–8 treat length marks with many offsets and
explain the limits on reading an algebraic number from a
transcendental phase. The wall remains open.

## 0. Argument and test before computation

Try to escape the one-stroke square conditions in
[Wave §2](WAVE-ACQUISITION.md) by crossing two translated-guide
diagonals. Use only the [drawing rules](../../Pptc/Defs.lean).
Their transverse coordinates are algebraic functions on finite
covers. Their other coordinates contain two incomplete elliptic
integrals. An equality of those integrals modulo algebraic
displacements could select the desired root. Both independent
settings and the subsequent readout matter.

**Uniform test.** Can changing the aspect ratio, even through a
real isogeny, allow a new alternating group $A_n$, $n\ge 11$, to enter
through such crossings in a finite tower? Allow arbitrary finite
affine offsets. Try to prove that algebraic phases must be division
points of previously supplied data unless the two second-kind classes
match under a real isogeny. The analytic subgroup theorem should
force the matching on both homology generators. Compare the ratios
of the two period averages after dividing by the holomorphic periods.
If these ratios separate shapes, this rules out acquisition for
whole towers of mismatched pairs. If two shapes resonate, find the
actual algebraic correspondence and try to make its two horizontal
coordinates agree by legal offsettings. An identity of period classes
alone would leave an endpoint correction and would not give an inverse.
Use independent logarithmic phases as a control. Check whether an
algebraic reading could survive *transcendental* endpoint phases.

Test the argument on the ellipses and nonflat single Waves of
[TextBox](../../Pptc/Defs/TextBox.lean) with vertical translations.
The starting identity to test, on $w^2=(1+t^2)^2-4mt^2$, is
\[
  2w\,dt/(1+t^2)^2=d(tw/(1+t^2))+(1-t^2)dt/w .
\]
If it holds, $x=2t/(1+t^2)$ should compare the two kinds of
guide on a common elliptic curve. Check the two period ratios,
and test a nonidentity real isogeny if they overlap. If they
fail to match, separate an actual exclusion from a heuristic.
Limit computational proof checks to one hour. No field census.

## 1. Scope and statement [proof-review]

An input field $F\subset P_{\rm Alg}$ here consists of previously
available algebraic data. Work with finite data throughout. Use the
complexification for conjugates, enlarging the number field by
radicals as needed. Consider a translated-guide triangle diagonal
from [Wave §1](WAVE-ACQUISITION.md) or a noncircular half-ellipse
with vertical translation as in [Cancellation §5](OFFSET-LENGTH-CANCELLATION.md).
Write it locally in the form
\[
       C(P)=A(P)+v\int_{P_0}^P\nu .                              \tag{1}
\]
Here $P$ inside a formula for a curve denotes a point. The vector
$v\ne0$ and the algebraic functions in $A$ have algebraic settings.
The integral is **signed** distance on the guide, with constant
scales absorbed in $v$. The phase is the point on the guide's
elliptic speed cover. Work at regular interior guide parameters.
The ellipse phase records $\sin\psi,\cos\psi,\Delta$ with
$\Delta^2=1-m\sin^2\psi$. Its length differential after scaling
is $\Delta\,d\psi$. Here $0<m<1$ is squared eccentricity. The
normalized Wave and its parameter $1/2<m<1$ are given in §3.

Allow arbitrary finite sequences of invertible algebraic affine
frames and algebraic signed offsets on regular subarcs. The end may
be singular. The derivative in (1) is algebraic, hence each offset
adds only algebraic functions on a radical cover. More precisely,
the tangent line of an offset agrees with the previous tangent
where regular. On pulling the frames back, each displacement is a
bounded algebraic function of the initial tangent direction,
with one square root of a positive metric evaluation. This is the
normal calculation of [Wave §2](WAVE-ACQUISITION.md). A stopped
analytic parametrization of a regular image has the same limiting
tangent line. Signs are local. The final affine linear part acts
on $v$ too. Allow translations by algebraic data and by
algebraic linear combinations of previously measured integrals
of second-kind differentials on elliptic curves between known
algebraic points (including closed periods), and logarithms of
known algebraic numbers. Allow real combinations using conjugate
pairs. This is an upper bound on the allowed information.
PowerPoint need only measure the guide first to use a normalized
algebraic coefficient as in §4. It need not have algebraic
physical box height.

**Theorem 1.** Consider crossings of (1) with (1), retaining
algebraic phases and their algebraic displacements. A transverse
coordinate means a linear coordinate annihilating $v$. If the
two directions $v$ are parallel it suffices to assume an
algebraic common transverse coordinate, after removal of known
common translations, with each transverse map nonconstant and
algebraic over the data. Indeed a fibre of a nonconstant
algebraic function on a curve over $\overline{\mathbb Q}$ consists
of algebraic points at any algebraic value.

At each step permit any of the following.

1. The two directions are independent.
2. Both are Waves with different $m$, or both are ellipses with
   different $m$.
3. One is of each type and their two ratios (4) below differ,
   or the two real elliptic curves are not real-isogenous.
4. There is just one such integral equated to previously available
   data up to an algebraic term. This includes a mark of prescribed
   length on either guide at an algebraic phase.

In all cases the new algebraic phases lie in an abelian extension
of the field obtained by adjoining elliptic torsion to the old
field, with radical extensions allowed for coordinates. A finite
tower of these steps, real solvable steps and steps of degree
at most ten over the algebraic data cannot introduce a new simple
section $A_n$ for $n\ge11$. In particular, starting over the
rationals, no root of an irreducible $S_n$ polynomial for those
$n$ can be acquired this way. This conclusion includes totally
real inputs. There is no assertion about arbitrary uses of
transcendental settings, or about $M$ or $M_8$.

## 2. Why the two periods matter [proof-review]

Here is the needed consequence of the analytic subgroup theorem.
Take a relation of elliptic integrals of the second kind, known
logarithms and an algebraic number, with algebraic coefficients.
All endpoints are algebraic, but some terminal points $P_i$ may
be unknown. Keep a separate elliptic factor for each integral.
Write $B$ for an abelian subvariety of their product constructed
below. It contains the tuple of endpoint differences. Every
rational homology cycle of $B$ satisfies the same homogeneous
period relation with the given elliptic coefficients.

To see this, use the generalized Jacobian with a modulus bounding
the poles of each differential. The differential is the pullback
of an invariant form by the Abel map (Serre, *Algebraic Groups and
Class Fields*, Ch. V §2 Prop. 5). One can also use a single double
pole on each elliptic curve. In a Weierstrass coordinate with
infinity away from the path endpoints, $dx/y,x\,dx/y$ span
second-kind forms modulo exact forms. Absorb exact endpoint
differences into the algebraic term and detour at any new poles.
For this double modulus the kernel above the ordinary Jacobian is
additive. Use this version so that periods on the elliptic factors
depend only on their ordinary homology classes. The lifted path
integrals are logarithms, evaluated against invariant forms, of
algebraic points of the generalized Jacobians. Include multiplicative
groups for logarithms and an additive group for the algebraic term.

Apply [Huber–Wüstholz, Thm 6.2](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/huber-einsmotive.pdf#page=59)
to this vector of logarithms. It lies in the complex Lie algebra
of a connected algebraic subgroup $H$ on which the relation
vanishes identically. For real data use real origins and paths,
or adjoin conjugates and use the conjugation-stable smallest
subgroup (the annihilator description gives uniqueness). Take
$B$ to be the projection of $H$ to the ordinary elliptic Jacobians.
In the product of that abelian variety and the logarithm torus,
the projected connected subgroup is the product of its abelian
and toric images. Indeed the quotient of the torus image by
the kernel over the abelian image would receive a surjection
from a complete variety, so is trivial. Thus cycles of $B$ lift
with zero torus component, at least after multiplication by an
integer. The remaining kernel is a vector group. Equivalently
use the homotopy sequence of the surjection of complex Lie groups.
Additive coordinates have zero periods. This proves the assertion
also for relations containing logarithms.

Let $D$ be the identity component of the kernel in $B$ over all
**known** factors. Thus its cycles have zero known contribution.
The unknown coordinates are differences $P_i-P_{0i}$ with
$P_{0i}$ known. If $D=0$, over the old field enlarged by all
torsion of the elliptic factors, every Galois conjugate of the
tuple differs by a torsion point. Indeed $B$ is defined over
that enlarged field since its torsion points are Zariski dense,
and the kernel is finite. The translations form an abelian
Galois image because torsion is fixed. More generally this same
argument works for any old-field homomorphism on the unknown
factors that kills $D$.

For one unknown, a nonzero period of its differential forces
$D=0$. Two independent directions give this argument twice by
projection. For parallel directions project along a coordinate
nonzero on them. With two unknowns, if $D\ne0$, neither factor
alone can be in $D$ by the real period. Thus $D$ is an elliptic
curve mapping to both by real isogenies. For each differential
$\nu$ and real holomorphic form $\omega$ define
\[
 U_\nu=\frac{\int_+\nu}{\int_+\omega},\qquad
 V_\nu=\frac{\int_-\nu}{\int_-\omega},\qquad
 R_\nu=V_\nu/U_\nu .                                            \tag{2}
\]
Use nonzero rational cycles in the two eigenspaces of conjugation,
respectively. Pullback preserves this last ratio. On $D$ the
two pulled-back holomorphic forms are proportional, and both
periods of the weighted sum of the two $\nu$ vanish. Consequently
the ratios must agree. This uses the **real** structure even at
complex multiplication. It is insufficient to check that the
underlying elliptic curves are isogenous over $\mathbb C$.

For the tower assertion it suffices to consider finite subextensions
and the normal closures of each step and its conjugates. Torsion
at prime powers has a solvable congruence kernel over a subgroup
of $\mathrm{GL}_2(\mathbb F_p)$. No such subgroup has $A_n$ as
a section for $n\ge9$. A Sylow 3-subgroup is of order 3 at $p=3$,
lies in the split diagonal torus if $p=1\bmod 3$, and in the
cyclic nonsplit torus if $p=-1\bmod 3$, by comparing orders.
Its subquotients cannot contain $(\mathbb Z/3)^3$, whereas
three disjoint 3-cycles give this subgroup of $A_n$. For
degree-ten steps use the order bound $10!<11!/2$. Exclusion of
a given simple section is preserved by subgroups, finite products
and extensions, by intersecting with the normal kernel. Infinite
torsion fields cause no difficulty since finite Galois quotients
factor through finite levels. This proves Theorem 1 once the
ratios are computed.

## 3. The separating invariant [proof-review, exact]

Use the **parameter** convention $m=k^2$ for $K,E$. For an ellipse
of semiaxes $1,\sqrt{1-m}$ put $x=\sin\phi$,
$y=\cos\phi\sqrt{1-m\sin^2\phi}$. Work on the quotient
\[
 y^2=(1-x^2)(1-mx^2),\quad \omega=dx/y,\quad
 \nu_E=(1-mx^2)\omega .
\]
The full speed cover including $\cos\phi$ and $\Delta$ is an
unramified double cover (the zeros and poles of $1-x^2$ have
even orders, and its square root is not in the quotient field).
Computing (2) on either model gives the same answer. The cycle
on $[-1,1]$ gives $U=E(m)/K(m)$. On $[1,1/\sqrt m]$ substitute
$x=(1-(1-m)\sin^2\theta)^{-1/2}$ to obtain
$V=1-E(1-m)/K(1-m)$, using
$\int_0^{\pi/2}(1-h\sin^2\theta)^{-3/2}d\theta=E(h)/(1-h)$
by integration by parts. In particular
$0<V<1-m<U<1$ by the two open intervals of integration.

For the Wave write $q=\alpha+\beta X^2$, $\alpha\beta<0$.
Set $t=X\sqrt{|\beta|/\sqrt{1+\alpha^2}}$ and
$2m-1=|\alpha|/\sqrt{1+\alpha^2}$. Up to positive constant
scale its arc element becomes
\[
 \nu_W=w\,dt,\qquad w^2=(1+t^2)^2-4mt^2,\qquad \omega_W=dt/w .
\]
Use $x=2t/(1+t^2)$, $y=(1-t^2)w/(1+t^2)^2$. This real
isogeny after choice of origins pulls $\omega$ back to $2\omega_W$.
Direct differentiation gives the §0 identity and
\[
 \nu_W=d\left(\frac{tw}3-\frac{2(2m-1)tw}{3(1+t^2)}\right)
   +\frac23\big((1-m)\omega+(2m-1)\nu_E\big)                    \tag{3}
\]
with the last forms pulled back. Both length forms have zero
residues. Thus
\[
 R_E(m)=V/U,\qquad
 R_W(m)=(V+c)/(U+c),\quad c=(1-m)/(2m-1).                      \tag{4}
\]

Both ratios are **strictly decreasing**. Indeed both $z=U,V$
satisfy $2m(1-m)z'=2(1-m)z-(1-m)-z^2$ by differentiating the
integrals (also [DLMF §19.4](https://dlmf.nist.gov/19.4), with
the change of convention). Multiply the derivative of (4) by
$2m(1-m)(U+c)^2/(U-V)>0$, setting $c=0$ in the ellipse case.
The result is
\[
 UV-(1-m)+c(U+V-2(1-m))+2m(1-m)c'.
\]
The first two terms have negative sum. For the Wave,
$U+V-2(1-m)<m$ and $2m(1-m)c'=-2mc/(2m-1)$.
This finishes the proof of Theorem 1. At the same parameter
$R_W>R_E$, so simply matching the quartics fails.

## 4. An exact mixed pair [proof-review, exact]

Change the modulus as well as the argument. Put
$r=\sqrt{1-m}$, $M=((1-r)/(1+r))^2$, $\phi=2\arctan t$, and
\[
 \psi=\phi+\arg(\cos\phi+i r\sin\phi),\qquad
 Z=\sin\psi=\frac{(1+r)x(1-x^2)}{y}.
\]
Choose the continuous argument starting at zero. Write $F_m,E_m$
for incomplete integrals of the two kinds with lower angle zero.
The descending Landen identity
([DLMF §19.8](https://dlmf.nist.gov/19.8)) in this convention is
\[
 E_m(\phi)+rF_m(\phi)
       =\frac{1+r}{2}E_M(\psi)+\frac{1-r}{2}Z .
\]
It follows independently by differentiation in $x$, with
$d\psi/\sqrt{1-M\sin^2\psi}=(1+r)\omega$. Matching (3) requires
$r^2=r(1-2r^2)$, with the unique interior solution $r=1/2$.
Consequently $m=3/4$, $M=1/9$. With $w=\sqrt{1-t^2+t^4}$,
\[
 \boxed{\displaystyle
 \int_0^t w(s)\,ds
    =\frac14 E_{1/9}(\psi)+\frac{t^3w}{3(1+t^2)}
                            +\frac{Z}{12}},                    \tag{5}
\]
\[
 Z=\frac{3t(1-t^2)}{(1+t^2)w},\qquad
 \cos\psi=\frac{1-4t^2+t^4}{(1+t^2)w}.
\]
The arc at the right is continued along $\psi$, not evaluated at
the principal arcsine of $Z$ after a turn. The check of (5) in
[paired_lengths.py](scripts/paired_lengths.py) differentiates it
again on the single quartic, independently of the derivation.

**Actual preset settings.** The diagonal of the lower-right
triangle is $v=1-u$ in normalized ink coordinates.
Use [TextBox](../../Pptc/Defs/TextBox.lean), single Wave Up with
sideways handle zero, width $\sqrt6$, $d_0=\sqrt2/5$. Its
centered slope is $(2t^2-1)/\sqrt3$, speed $2w/\sqrt3$ and guide
interval $|t|<\sqrt6/2$. Measure its full guide length $L_W$
on the known cubic and set the height to $2d_0+L_W$, handle
$d_0/(2d_0+L_W)$. Since $L_W\ge\sqrt6>3d_0$ the stop is respected.
For Warp Down take width 2, vertical semiaxis $d=2\sqrt2/3$,
height $d+L_E$ where $L_E$ is the length of the upper guide of
that half-ellipse, and handle $d/(d+L_E)\le1/(1+\pi)<0.33333$.
Its centered horizontal coordinate is $\sin\psi$, increasing
on $-\pi/2<\psi<\pi/2$. Both height changes leave the guides'
speeds fixed. Translate away the measured portions before the
midpoints. Scale the Wave vertically by $\sqrt3/2$ and the
ellipse vertically by $1/4$. Their negative length terms are now
the two terms of (5). Algebraic graph ordinates remain as well.
Restrict to a small interior interval about zero. The two other
edges lie on the shifted guide and at the right end, so a
rational crop separates the diagonal as in [Wave §1](WAVE-ACQUISITION.md).

These are two separately drawable strokes. **No snapping, shared
parameter control or adjustable contact with an unknown point**
is part of the construction. The only permitted crossing readout
here is the isolated singleton in [Defs](../../Pptc/Defs.lean)
after known crops. In particular (5) does not implement a
coordinate change between the two strokes.

## 5. How many matches are there? [proof-review]

**Theorem 2.** For every rational $h>1$ there is an algebraic
pair $1/2<m<1$, $0<M<m$ for which the two length classes are
proportional on a common real elliptic cover, with
\[
     T(M)=h T(m),\qquad T(m)=K(1-m)/K(m).
\]
There are only finitely many such pairs for each $h$. No other
$h$ is possible. This is an existence statement over real
algebraic numbers. Constructing the settings in $P$ is a separate
requirement. Equation (5) supplies them for $h=2$.

Indeed $T$ is strictly decreasing from infinity to zero by the
integral for $K$. On the quartic of §3 the two eigenperiods of
$\omega$ are $4K(m),2iK(1-m)$ up to signs and rational choice
of cycles. The Wave has the same rational period lattice up to
real scaling by (3)'s map. Two such lattices are commensurable
up to real scale exactly when $h$ is rational. This is the
real-isogeny test by complex uniformization. On a common cover
equality of (4) is sufficient for proportionality modulo exact
forms. Subtract the multiple matching the real period. Both
periods and all residues vanish, so integrating gives a single
valued meromorphic function. Necessity was proved in §2.
Since $R_W(m)>R_E(m)$, a match requires $M<m$.

Fix $h>1$ and let $M$ vary as above. At $m\downarrow1/2$,
$R_W\to1>R_E(M)$. At $m\uparrow1$ put $\delta=1-m$.
Then $V\sim\delta/2$, $U\sim1/K(m)$,
$K(m)\sim\log(4/\sqrt\delta)$ by
[DLMF §19.12](https://dlmf.nist.gov/19.12) and expansion at zero.
Thus $R_W/R_E\to3$ at the same $m$. But
$\log(1-M)/\log(1-m)\to1/h$, so $R_E(M)/R_E(m)\to\infty$.
Continuity gives an interior match.

For clarity about algebraicity, transport the real and imaginary
cycles along this interval. A fixed rational $h$ gives a fixed
integer lattice inclusion after clearing denominators, hence a
fixed degree isogeny. Its kernel is a subgroup of a fixed
division group, so over $\overline{\mathbb Q}(m)$ it requires
only a finite algebraic extension. The quotient has algebraic
$j$ over this field, and $M$ is algebraic over that $j$ by the
nonconstant rational $j$ of the quartic. Choosing the marked
isomorphism to the quotient requires only another finite extension.
This describes the analytic branch on an algebraic curve over
$\overline{\mathbb Q}$, allowing finitely many branch points.
The determinant of the two pulled-back de Rham classes in a
basis is algebraic there. It is not identically zero by the
limit at $1/2$. Its zeros, and any exceptional chart points,
are finite and algebraic. This proves the claim without inferring
algebraicity from a numerical match of periods.

## 6. Can the strokes enforce the match? [proof-review]

**Proposition 3.** On any real common elliptic cover relating a Wave
and a half-ellipse by nonconstant real isogenies and translations,
their transverse coordinates cannot agree identically, even after
arbitrary finite affine offsets. Here the two integral directions
are parallel. The transverse coordinate is fixed in the final
plane and annihilates that common direction.

Indeed, before offsets the transverse Wave coordinate is an
affine function of $t$ with nonzero linear coefficient. The
ellipse coordinate is bounded. A fixed affine image of a fixed
normal displacement stays bounded, independently of the tangent.
Continue along the real component of the common cover. Every
component maps onto a component of the real Wave quartic, and
each component of that quartic contains an infinity, since
$w^2=(1-t^2)^2+4(1-m)t^2>0$ and $w/t^2\to\pm1$.
The continuation argument uses algebraic germs, without drawing
the continuation. At an isolated zero or pole of a tangent
vector divide out the common local power before normalizing.
The remaining real metric is positive, so the normal continues
analytically with a choice of sign and stays bounded. This also
handles a cusp of an intermediate word. An identity on a little
guide interval would therefore persist up to a Wave infinity,
which is impossible.

**Theorem 4.** At the explicit shapes of (5), take no offsets
and take the matched coefficients in the common direction, so
the integral comparison is $4\int\nu_W-\int\nu_E$ up to an
overall nonzero algebraic factor and known terms. Under the
data rules of Theorem 1, every algebraic phase at a crossing
costs at most a degree-ten extension after the division fields
of §2. The same holds with the opposite sign. These steps can
therefore be included in Theorem 1's tower.

Use the **full** ellipse cover, writing its point as $Q$. The
formula (5) gives a real map $\Phi$ from the Wave quartic,
including the coordinate
$\Delta_\psi=(1-x^2/2)/\sqrt{1-3x^2/4}$, where the denominator
is $w/(1+t^2)$. Choose origins at $t=\psi=0$. The map is a
homomorphism of elliptic curves, as any pointed nonconstant
morphism is. On $D$ in §2, all periods of
$\Phi^*\nu_E-\nu_E$ from the two projections vanish by (5).
Thus the map $(P,Q)\mapsto\Phi(P)-Q$ kills $D$. Otherwise its
map on rational homology would surject onto that of the ellipse
and force the real length period to vanish. Here addition and
subtraction act on periods by addition and subtraction, even
though the length differential need not be invariant.
Consequently at the actual crossing
\[
                      Q=\Phi(P)+T_0
\]
with $T_0$ defined over the extension in §2, accounting also for
the known initial endpoints. For the opposite sign replace
$\Phi$ by $-\Phi$. This deduction does not posit that the
parameters were synchronized by the drawing.

On the Wave curve $t$ has degree two and $Z$ in (5) has degree
eight, with the four poles over $t=\pm i$ and the four over
$w=0$. Both sine and cosine have degree four on the full
ellipse speed cover. Thus $\Phi$ has degree two, and **after
any translation** the transverse ellipse coordinate on the
Wave curve has degree eight. Its difference with the affine
Wave coordinate has poles of total order at most ten and is
nonconstant by the degree mismatch. Every zero has residue
degree at most ten. This is a field bound, without an assumption
that PowerPoint can perform arbitrary elliptic division.

For $T_0=0$ and transverse equation $at+b=Z$, the elementary
check is
\[
 (at+b)^2(1+t^2)^2(1-t^2+t^4)-9t^2(1-t^2)^2=0 .
\]
It has degree ten for $a\ne0$. The generic support is
$10,9,8,7,6,4,3,2,1,0$ [exact] by the replay. The missing fifth
power comes from $(1+t^2)^2 w^2=1+t^2+t^6+t^8$.
Direct real roots in this unshifted test
are covered by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
[Lean]. One must retain the original signs, the guide windows
and the longitudinal equation. The polynomial alone does not
certify a crossing.

## 7. Many offsets in one measured length [proof-review]

**Theorem 5.** Start with a nonconstant algebraic tangent direction
parametrized by a phase on an algebraic curve. Assume the signed
base length in the final metric is an algebraic differential on
a finite cover. Take arbitrary algebraic affine offsets and mark
a length of the type allowed in §1 from a known algebraic phase.
Use a regular branch, or a subarc up to a stop, so that one sign
computes the length. At an algebraic terminal phase the same
tower bound holds for the **terminal slope** if the list contains
one uncancelled noncircular ellipse term satisfying the following
test.

* Its elliptic isogeny class is absent from the Jacobian of the
  base differential and all other offset terms, or
* it has just one companion in the same class among the offset
  terms, of different squared eccentricity, and the class is
  absent from the base Jacobian.

In this test take geometric isogenies, use the actual base
differential before offsets, and combine proportional terms
first. Previously known elliptic lengths of the very same
isogeny class may still enter the marked length. The test
concerns the terms at the unknown endpoint. No independence
assumption on all the other terms is needed.

**Proof.** In final Euclidean coordinates use slope $s$. A
pulled-back offset term has the form, up to a constant weight,
\[
 H(s)=\frac{(s-c,c(s-c)-b)}{\sqrt{(s-c)^2+b}},\qquad
 dH=\frac{b(1,s)}{((s-c)^2+b)^{3/2}}ds,\quad b>0.
\]
It traces an ellipse. All velocities are parallel. The signed
length is the base integral plus the weighted sum of individual
ellipse lengths, as in [Sextic interactions §5](../beyond-octics/Sextic-interactions.md).
Knowing the point on one ellipse gives $s$ by its tangent,
including the projective vertical limit. This is why one
separated term suffices.

Apply the logarithm argument of §2. Keep the selected one or two
elliptic factors and the known elliptic factors in the projection
$B$. Keep the *other* unknown integrals separately, in their
full generalized Jacobians, using moduli large enough to include
their poles. They need not be of the second kind. To justify
discarding them on cycles of $D$, project $H$ to the product
of $B$ and its image $G'$ in the remaining groups (including
logarithms). This is a subdirect product. Quotienting each side
by the elements paired with zero gives the same common quotient.
It is an abelian variety as a quotient of $B$. Its simple
factors occur in the abelian part of $G'$, hence among the
remaining Jacobians by [complete reducibility](https://wstein.org/edu/Fall2003/252/references/milne-abvar/Milne-Abelian_Varieties.pdf#page=11).
Linear algebraic groups have zero image in an abelian variety.
By hypothesis $D$ maps trivially to that common quotient. Thus
$D\times0$ lies in the projected subgroup. Its rational cycles
lift to $H$ with all other unknown components zero. The selected
one or two elliptic differentials alone must have cancelling
periods there. The real period or the strict inequality of (4)
forces $D=0$, proving the claim.

For a polynomial graph through degree six, recovering the
parameter from the slope uses a polynomial through degree five.
For a nonlinear rational power it uses radicals. A sine phase
is recovered from the cosine by a square root, and an exponential
phase from the slope linearly in natural normalization. Hence
for these bases Theorem 5 also controls the algebraic phases.
For example the base of a parabola has genus zero, so one
noncircular ellipse term, or two of different eccentricities,
always passes the test. A long list may contain any number of
unrelated or repeated terms besides a separated class.

## 8. Readout, controls and limits

**Logarithm control [proof-review].** In natural normalization a
sine or exponential stroke with affine offsets has algebraic
displacements in its phase $z=e^{it}$ or $e^t$ and a linear
term $v t$. For algebraic phases and known logarithmic
translations, apply [Baker's linear independence theorem](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/IMC34.pdf#page=44)
to a rational basis of the logarithms, including $i\pi$ as
needed. Modulo the rational span of the known logarithms, the
two new logs have classes $l_1,l_2$ satisfying
$v_1 l_1/\kappa_1=v_2 l_2/\kappa_2$ after extension of scalars to
$\overline{\mathbb Q}$, with $\kappa=i$ or $1$ respectively.
Unless the two nonzero vectors $v_i/\kappa_i$ are proportional
by a rational number, both classes vanish. Exponentiation then
gives radicals of old data. This covers a sine against an
exponential even for parallel real directions. Rationally related
sine frequencies are exempt, consistently with Engine S.

**What if a phase is transcendental? [proof-review]** For
parallel directions and algebraic transverse functions, equality
of the two transverse coordinates defines an algebraic curve on
the product of the phase covers. Take both functions nonconstant.
If one phase is transcendental, so is the common value, and the
point is generic on an irreducible component over
$\overline{\mathbb Q}$. Any rational function of the two lifted
phases with algebraic coefficients that takes an algebraic value
there is constant on that component. This follows since a
nonconstant function has only algebraic points in an algebraic
fibre. Such a constant can be evaluated on the same real
branches at a nearby rational transverse level. The two local
inverse branches exist since ramification and component
intersections occur only over algebraic values. This substitution
requires two **individual** transverse cuts, not the simultaneous
length comparison. For the diagonals in §1, those cuts permit
phase readout by [Wave §2](WAVE-ACQUISITION.md)'s normal guard.
Its local proof uses isolation and the algebraic slope, and applies
also on an ellipse graph interval with the same algebraic normal
formula. The recovered base abscissa gives the ellipse phase
by square roots. No bound on the algebraic complexity of those
individual cuts is asserted. This specialization does not cover
functions of the remaining transcendental coordinate.

**Scope.** The consecutive steps of Theorems 1, 4 and 5 may use
the preceding algebraic outputs and the indicated known integrals.
They do not model arbitrary nonlinear recombinations of periods,
marks across several reversals at unknown points, or arbitrary
settings from $P$. Equal-shape pairs and mixed resonances with
other weights or offsets can still require genuine work at isolated
crossings. In particular, proving the existence of a common
cover does not construct its settings or impose its correspondence.
The result excludes a proposed use of two different analytic
operations in towers. It does not exclude full PowerPoint
acquisition.

**Replay.** [paired_lengths.py](scripts/paired_lengths.py) [exact]
checks both pullbacks, the period derivative tests and the
independent differential of (5). [Numerical] It checks four signed
integrals including continuation beyond a principal inverse, and
the matching period ratios. The arguments involving algebraic
groups, real periods and the drawing await independent review.

## 9. Positive follow-up, test before computation

The repeated-eccentricity case left by Theorem 5 has an advantage.
Use a real parameter $\theta$ for the normal and put
$Q=1-m\sin^2\theta$. A support ellipse with semiaxes $1,\sqrt{1-m}$
has radius of curvature $(1-m)Q^{-3/2}$. Try to mark a sum of
these radii after rotation through any prescribed angles. The
operator $(1-m)(1+2m\partial_m)$ on $Q^{-1/2}$ should give the
radius at **fixed normal angle**. Thus an elliptic addition equation
with first-order contact in the modulus might turn into a legal
length mark. Test whether the converse holds at algebraic phases,
using the logarithm argument. A positive result would give a
uniform algebraic test for actual root acquisition by marks with
arbitrarily many settings. Failure of the derivative, isolation
or endpoint recovery would invalidate that transfer. Require a
check on a genuine contact and a simple zero where the mark
fails. One hour of computation for proof checks.

### 9.1. Adding elliptic points to first order [proof-review]

Fix $0<m<1$ and rotations $\alpha_i$ with $m,\cos\alpha_i,
\sin\alpha_i\in P$. Fix integers $n_i$ and combine repeated
rotations modulo $\pi$ in the **derivative**. Require at least
one nonzero net weight. For a real phase $\theta$ set
\[
 G_m(\theta)=\sum_i n_i F_m(\theta+\alpha_i),\qquad
 L_m(\theta)=\sum_i n_i\int_0^{\theta+\alpha_i}
             \frac{1-m}{(1-m\sin^2 u)^{3/2}}\,du .
\]
The lower limits are fixed separately, so shifts by $\pi$ in
$L_m$ contribute known constants. Fixed additional arguments
with known sine and cosine can be included as summands in both
sums. Only the moving arguments enter the net-weight test.

**Theorem 6.** In the ring with $\epsilon^2=0$, put $a=m+\epsilon$.
Use the elliptic curve in Jacobi coordinates
\[
 T_a(u)=(\sin u,\cos u,\sqrt{1-a\sin^2 u}),\qquad O=(0,1,1).
\]
Then **every** real $\theta$ satisfying
\[
                         \sum_i [n_i]T_a(\theta+\alpha_i)=O       \tag{6}
\]
to first order has $\sin\theta,\cos\theta,\theta\in P$. For
algebraic data and algebraic sines and cosines at the endpoint,
(6) is equivalent to $L_m(\theta)\in 4 E(m)\mathbb Z$.
By multiplying through, the union over positive integer multiples
of (6) corresponds to rational multiples of $4E(m)$.

The explicit group operation on the real component, from the
[Jacobi addition formulas](https://dlmf.nist.gov/22.8), takes two
triples $(s,c,d),(S,C,D)$ to
\[
 \frac{(sCD+Scd,\;cC-sSdD,\;dD-a sScC)}{1-a s^2 S^2}.
\]
The denominator has positive constant part. Negate the first
entry for inversion. The argument in the group is the elliptic
logarithm $F_m(u)$, of real period $4K(m)$. Therefore (6) is
equivalent to the two equalities at the given $m$
\[
 G_m(\theta)=4jK(m),\qquad \partial_m G_m(\theta)=4jK'(m)
\]
for the same integer $j$, where the prime denotes differentiation
and all normal angles are held fixed. Indeed the first coordinate
at $O$ is a local parameter with logarithmic derivative one.
Near any such equality use the same lift $j$ to compare the
two derivatives. The dual number is purely a test in arithmetic.
There is no infinitesimal handle operation.

Now
\[
 (1-m)(1+2m\partial_m)(1-m\sin^2u)^{-1/2}
       =(1-m)(1-m\sin^2u)^{-3/2}.
\]
The operator sends $K(m)$ to $E(m)$, so $L_m(\theta)=4jE(m)$.
On a fixed turn with the input angles chosen in bounded intervals
there are only finitely many possible $j$, bounded by summing
the full turns and rounding each partial turn up. No unknown
period multiples need to be supplied.

### 9.2. The drawing uses a marked endpoint [proof-review]

Let $N=(\cos\theta,\sin\theta)$ and $T=(-\sin\theta,\cos\theta)$.
Write $B_i$ for $\mathrm{diag}(1,1-m)$ in axes turned so that
$N^t B_i N=1-m\sin^2(\theta+\alpha_i)$. At normal $N$ the
point of this ellipse is $H_i=B_iN/\sqrt{N^t B_i N}$, and
\[
 H_i'=\frac{1-m}{(N^t B_i N)^{3/2}} T,\qquad
 C=\sum_i n_i H_i,\quad C'=L'_m(\theta)T                         \tag{7}
\]
where here the prime means derivative in $\theta$.

To draw $C$, start with a large circular arc $RN$. For each $i$
apply the inverse of $B_i^{1/2}$, offset by the appropriate
signed distance $n_i$, then undo the frame. This adds $n_iH_i$
since the normal in the intermediate frame is proportional to
$B_i^{1/2}N$. Choose an integer $R>\sum|n_i|/\sqrt{1-m}$.
Every intermediate velocity is a positive multiple of $T$ in
the original frame. A short arc in a rotated quadrant makes
the coordinate projections strictly monotone, hence the arcs
injective. All of each input arc is offset. Subtract the guard
$RN$ by one final signed circular offset. This realizes the
sum without a primitive for adding drawn curves.

The function $L'_m$ is not identically zero. In the complex
angle plane each different shift modulo $\pi$ contributes its
own branch singularities at
$-\alpha_i+\pi/2\pm i\operatorname{arcosh}(1/\sqrt m)\bmod\pi$.
Thus its zeros are isolated. Choose a nearby known starting
angle $\theta_0<\theta$ with no zero of $L'_m$ between them.
Rational unit vectors are dense, so this amounts to restricting
the initial circle by known bounds. Each $H_i(\theta_0)$ is
known, and each integral in $L_m(\theta_0)$ is the ordinary
length of a known ellipse between known normal directions,
split into short signed pieces when needed. $4E(m)$ is its
circumference. Mark the length
\[
                     |4jE(m)-L_m(\theta_0)|
\]
on $C$ from the known start using
[arc_of_length](../../Pptc/Defs.lean). The formula (7) proves
the length equality on the injective subarc **before** invoking
the constructor. Finite rational windows suffice for each root.
If a choice of branch or $j$ is needed, it is an existence
choice among finite values for an isolated target. For algebraic
input the derivative signs come from algebraic functions.

Read the far endpoint by two box extremes in coordinates where
the two projections are monotone. Now offset the **marked arc**
by one unit in the normal direction with the sign that increases
the absolute value of its velocity scalar in (7). Its projections
are still monotone. Read its far endpoint by boxes again. The
difference gives $\pm N$ with known sign. This works even if
$L'_m(\theta)=0$. On the marked side the unit tangent extends
continuously as $\pm T$. Arclength parametrization is regular
$C^1$ up to the endpoint by integrating that continuous unit
tangent, and extends outside the closed interval by its end
tangent lines. This meets the regularity requirement for offset
of the entire marked arc. Recover any desired lift of $\theta$
by inverse trigonometry. No geometric alignment of unknown
points, reading a derivative from the screen, or intersection
of the two arcs is used.

### 9.3. Necessity and coefficient use [proof-review]

On the full elliptic curve write $\omega=du/\sqrt{Q}$,
$\eta=(1-m)du/Q^{3/2}$, $Q=1-m\sin^2u$. The difference
$\eta-\sqrt Q\,du$ is $-m\,d(\sin u\cos u/\sqrt Q)$.
Thus $\eta$ is second kind and is independent of $\omega$
modulo exact forms by $U\ne V$ in §3.

For algebraic phases form the vector of weighted integrals of
$(\omega,\eta)$ minus $j$ times the full real cycle. It is a
logarithm of an algebraic point in the double-modulus generalized
Jacobian used in §2. More explicitly, represent the second
class by an invariant differential there. Exact endpoint
corrections are algebraic and can be absorbed by a Lie vector
of the additive kernel. Its exponential is algebraic since this
kernel is $\mathbb G_a$. The second differential is nonzero
on that kernel, since otherwise it would descend to a holomorphic
form on the elliptic curve. If $L_m=4jE(m)$, the second
coordinate of the logarithm is zero. The analytic subgroup
theorem now forces the whole vector to vanish. A connected
subgroup in that kernel of the differential cannot project onto
the elliptic curve by the nonzero real period, and it cannot
be the additive group either. Hence $G_m=4jK(m)$, and the
operator identity in §9.1 gives the missing derivative equality.
This proves necessity.

**Using a given polynomial.** In $F[X]/f$ let $x$ be the class
of $X$. Try $t=x$ or a separating change $t=g(x)$ with known
inverse modulo the minimal polynomial, and take
$(\sin\theta,\cos\theta)=(t,1)/\sqrt{1+t^2}$.
Supply the rotations and $m$ from the available field. Adjoin
the square roots in the triples formally and choose the signs
at the isolated real embedding. In particular the last
coordinate is $d-\epsilon\sin^2 u/(2d)$ with $d=\sqrt{Q}$.
All tests are exact finite algebra arithmetic, including the
selection of real branches by isolating intervals. The unknown
constants of this test are **never** drawing settings. When (6)
holds, §9.2 supplies the actual $t$ and hence $x$. The endpoint
is a marked arc with normal $(1,t)/\sqrt{1+t^2}$, so there is
no assumption that a high-degree elimination polynomial is a
drawable graph. The test also makes sense with previously drawn
fixed arguments on the right. No uniform way of preparing the
rotations and modulus for arbitrary $f$ is proved.

### 9.4. A genuine contact and a failed control [proof-review, exact]

At fixed $m$ take $\sin^2\phi=u$, $0<\phi<\pi/2$, and
$F_m(\psi)=2F_m(\phi)$, $0<\psi<\pi$. Duplication gives
\[
 \cos\psi=\frac{1-2u+mu^2}{1-mu^2},\quad
 \sin\psi=\frac{2\sqrt{u(1-u)(1-mu)}}{1-mu^2},\quad
 \Delta_\psi=\frac{1-2mu+mu^2}{1-mu^2}.
\]
Freeze both angles after computing them. The derivative of
$2F_m(\phi)-F_m(\psi)$ is the moving $\psi'$ divided by
$\Delta_\psi$. Call it $D(u)$. Differentiating the cosine shows
\[
 D(u)<0,\qquad D(u)^2=\frac{u^3(1-u)}{(1-mu)(1-2mu+mu^2)^2}.
\]
The two terms alone **fail** the length test. For $m=u=1/2$
the square is $16/75$. A different pair has the same derivative
at the root $v\in(0.969,0.971)$ of
$v^4-43v^3+32v^2-8v+16$. Thus in the order of the two pairs
the four rotations with weights $(2,-1,-2,1)$ satisfy (6) at
$\theta=0$ and $j=0$. The four-arm signed speed there is
negative. In the first pair the two $\Delta$ are $\sqrt3/2,5/7$.
In the second they are $<3/4,>9/10$, respectively, giving
strict negativity by (7). The settings use only a quartic and
square roots. This is a control with a known endpoint, not an
example of a new field. The [replay](scripts/paired_lengths.py)
checks the quartic and signs [exact], and compares the length
from $-\arctan(1/100)$ with the signed curvature integral
[numerical].

## 10. Solving for the distances from the coefficients

**Test before computation.** For the same class of marked arcs
try to solve the inverse problem for every finite prescribed
list of rotations and every input polynomial, allowing distances
in the given number field. The analytic subgroup argument should
force even algebraic weights to be linear combinations of rational
elliptic relations. Their errors in the second coordinate should
then be algebraic and admit exact linear elimination. If that
works, decide all the settings in this scope. If it fails, locate
the first missing relation or noncomputable rank. Test the
linear step on two duplication relations with *unequal* defects,
requiring discovery of the cancelling weights rather than
supplying the contact. One hour for proof checks.

**Theorem 7 [proof-review].** Supply a real number field $F$ of
available data with its embedding and an algebraic target given
by $f$ and a real isolator. Use the target phase of §9.3. Fix
$m$ and the sines and cosines of a finite list of rotations in
$F$. Fix angle lifts by turns. Write $u_i=\theta+\alpha_i$,
allowing also fixed arguments as in §9.1. There is a terminating
procedure returning a basis over $F$ of **all** $(c_i,b,a)$
over $F$ for which
\[
              \sum_i c_i L_m(u_i;0)=4bE(m)+a,                    \tag{8}
\]
where $L_m(u;0)=\int_0^u(1-m)(1-m\sin^2 v)^{-3/2}\,dv$.
In particular it decides whether any such prescribed-length
construction has a nonconstant moving part and supplies its
settings before using the target as a drawn number. Restricting
the levels or the distances by further $F$-linear equations
is harmless. This is a result about (8) with given rotations,
not a decision procedure for membership in $P$.

**Step 1. Rational relations in the first coordinate.** Over the
number field obtained by adjoining the formal phase coordinates,
form $P_i=T_m(u_i)$. Compute a rational basis of the relations
among these points modulo torsion. This requires only a finite
list of points. In one search enumerate integer vectors and test
whether their group sums are $O$. In parallel certify lower
bounds for the rank of the given points by positive Gram minors
of the canonical height pairing. Stop when the ranks sum to
the number of points. Indeed exact relations span the rational
kernel, as torsion is killed by a multiple. The pairing is
[positive definite modulo torsion](https://www.lmfdb.org/knowledge/show/ec.canonical_height).
There is no assumption about computing generators of the full
Mordell–Weil group.

For detail on effectivity, put the pointed curve in Weierstrass
form by ordinary curve arithmetic over the number field. The
$x$-coordinate of doubling is a degree-four morphism on
$\mathbb P^1$ given by coprime homogeneous forms. One computes a
bound $|h(x(2P))-4h(x(P))|\le C$ by the coefficient triangle
inequalities and homogeneous Bézout identities for powers of
the two coordinates, summed over places. Only the archimedean
places and finitely many primes in the coefficients and the
identities matter. Thus $4^{-k}h(x(2^kP))$ has tail bounded by
$C/(3\cdot4^k)$ and tends to twice the standard canonical
height. This permits certified lower bounds by finite precision
refinement even when the regulator is very small.

For each independent exact relation $k$ compute the integer
$j_k=\sum k_i F_m(u_i)/(4K(m))$ by enclosing to error below
$1/2$. It is an integer by the real group law, so ordinary
interval integration suffices. A basis with rows $(k,j_k)$
results for the space of rational relations on
$(F_m(u_i),-4K(m))$. In particular $j_k$ carries sign and
winding information that is absent from the point alone.

**Step 2. Why this suffices for all algebraic weights.** For any
solution of (8), apply §2 to the individual integrals with
differential $\eta$ of §9.3, one extra full real period and
the additive constant. All elliptic factors are the same real
curve. On each real cycle of $B$ the $\eta$ periods are the
same nonzero scalar times the corresponding $\omega$ periods,
coordinate by coordinate. The rational vectors of winding
numbers of those cycles are therefore annihilated by $(c_i,-b)$.
They span the real Lie algebra of $B$ in holomorphic coordinates,
up to the common factor $4K(m)$. Indeed the identity component
of $B(\mathbb R)$ is a compact real torus, and its exponential
kernel is a full lattice. The projected logarithm
$(F_m(u_i),4K(m))$ lies in this real subspace by the analytic
subgroup theorem. Expanding $(c_i,-b)$ in any rational basis
of $F$, each rational coefficient vector separately annihilates
the winding vectors and hence this logarithm. It follows that
\[
                       (c,b)=\sum_k \lambda_k(k,j_k),
                       \qquad \lambda_k\in F .                  \tag{9}
\]
This is the crucial completeness step. Checking just the
integer weights that happen to give exact contacts would omit
cancellations between different nonzero algebraic errors.

**Step 3. Recover all distances.** Evaluate the elliptic group
sum for each relation $k$ over $m+\epsilon$. Its first entry is
$\epsilon d_k$, with
\[
 d_k=\partial_m\left(\sum_i k_i F_m(u_i)-4j_k K(m)\right).
\]
It is computed by the algebraic addition formulas alone. By
§9.1 the length error for this row is exactly $2m(1-m)d_k$.
Solve
\[
               \sum_k\lambda_k\,2m(1-m)d_k=a
\]
in the finite phase field by linear algebra over $F$. Together
with (9) this gives all and only (8). Test the resulting basis
for a nonzero net weight at any moving orientation modulo $\pi$.
If it exists, use (7) with the resulting **available** signed
distances $c_i$, increasing the guard if necessary. Known fixed
summands move to the other side. All integrals needed to set the
mark are available from known ellipses. A sufficiently short
initial window is selected by real algebraic isolation of
the slope and of the zeros of the signed speed. As in §9.2
the box readings give the original target. No height, elliptic
logarithm of an unknown point, or element of the formal phase
field outside $F$ is used as a setting.

**Check [exact, numerical].** At $m=1/2$ use the two duplication
rows of §9.4 with $u=1/2,2/3$ instead. Neither is a contact.
Dividing their derivative errors by $\sqrt3$ gives
$-4/15,-2/5$. The kernel yields $(6,-3,-4,2)$ up to sign
at zero level. [Replay](scripts/paired_lengths.py) computes
the kernel, differentiates the Jacobi addition formulas at both
frozen pairs independently, and checks the normal velocities
and the exact form in §9.3 [exact]. Independent integration of
the signed length gives zero within $10^{-52}$ and the magnitude
of the endpoint speed is about $0.42743$ [numerical].
This tests Step 3 on supplied rows. The general height
search of Step 1 is a proof of termination, not implemented here.
The open task for arbitrary input is the choice of eccentricity
and orientations. Once fixed, failure for those settings rules
out every choice of distances in the given field for (8).
