# Sextic graphs against the rest of the toolkit

2026-12-25 UTC · Codex · full $P$, beyond octics and curve operations

**Main findings.** The extra degree has three distinct uses.

* [§2](#2-the-egg-and-the-missing-quartic) gives a coefficient test
  for a sextic against an egg. It works on families of codimension
  one in degrees eleven and twelve, with examples missed by the
  earlier odd-trace tests. The unrestricted change of pole with a
  free twelfth entry runs into a large Galois group in [§3](#3-what-happens-if-we-free-both-parameters).
* [§4](#4-offsets-of-a-sextic) gives the degree of a generic tower
  and reads back the original parameter, including a degree-132
  example with 72 real roots. The old degree formula was for a
  parabola. [§5](#5-lengths-and-inverses) gives a family of invertible
  length equations that includes arbitrarily many offset terms.
* [§1](#1-interaction-map) separates the all-input results, already
  known, from these restricted families. The Lean bound is **ten**
  for all signatures. D11 for nine or eleven distinct real roots
  and unrestricted D12 remain open. No inference to $M$ or $M_8$.
  For polynomial roots with coefficients in $P_{\rm Alg}$ the
  results land in $P_{\rm Alg}$ by algebraicity.

## Questions and tests

Use [the constructors](../../Pptc/Defs.lean) literally. Test which real
roots can be read from a drawing when only the coefficients of the
input are given. Titles and claims below refer to this note and the
[checks](scripts/sextic_interactions.py). Statements beyond the linked
Lean theorems are [proof-review] unless marked otherwise.

1. Can a sextic and a genuine text-warp egg recover **hidden**
   presentations of degree twelve? Try a square approximation at a
   variable pole. Test descent by recovering the pole from the input,
   and check the actual warp range and the excluded point of the
   quartic. Require totally real inputs missed by the centered cubic
   test in [Odd traces](Odd-traces-11-12.md). Failure of the pole or
   range tests would leave only presentations supplied in advance.
2. Does allowing one additional root give a generic degree-eleven
   preparation by steps of degree at most ten? Count presentations,
   including the boundary of the pole equation where the input has
   a double root. Test the leading discriminants and the exceptional
   branches. A single orbit with a prime divisor above ten would rule
   out this particular generic preparation. A small orbit would give
   a candidate positive construction. Neither outcome decides D11.
3. For the class of affine and offset towers on a polynomial graph,
   test the blanket degree and parameter counts in
   [Front 5](../algebraic/ledger/FRONTS/engines-and-ppt-primitives.md)
   and whether the real norm roots can actually be read back.
   A lost sign, a multiple parametrization or a nonisolated contact
   would require a restriction. An exact formula would correct the
   inventory for all depths. This is an audit of the constructors,
   not a proposed source of simultaneous square witnesses.

## 1. Interaction map

Write $E,H\in P[X]$ of degree at most six. The new freedom is in the
coefficients. In the sextic normal form $X^6+A X^4+B X^3+C X^2$,
horizontal scaling acts with weights $2,3,4$. Two independent shape
parameters remain, for example $A^3/B^2,A^2/C$ where defined. A
rational template with affine changes fixes both to rational values.
Indeed any affine equivalence between such graphs has horizontal
coordinate linear in the old abscissa, by comparing degrees.
Quintics similarly gain one parameter. See the historical calculation
in [G2 §4](../algebraic/G2.md) and the current
[graph rule](../../Pptc/Defs.lean#L239) [Lean].

**Readout convention [Lean, proof-review].** Use
[affineMap_PConstructibleCurve](../../Pptc/Geometry/Transforms.lean)
to put one graph upright. This transfers any relative placement to
its partner. An isolated point, even at tangency, can be isolated by
a rational rectangle, then read with the two intersection constructors.
Only isolated solutions count. An identity on an arc gives no free
parameter. A graph value already in $P$ gives all its real preimages
by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean] for
a nonconstant graph. Singular affine maps just project to a line
or a point. They do not provide a second variable.

| Partner or operation | Accessible equation or output [proof-review except where marked] | What has to be checked |
|---|---|---|
| Line, rectangle edge, crop, compact box | $E(x)=a x+b$ or extrema of $a x+b E(x)$ | On an ordinary graph cut by a box, endpoints cost at most six and interior extrema at most five. A prescribed-length endpoint is different, see §5. |
| Another polynomial graph | Parallel vertical directions give degree at most six. Otherwise $H(E(x))=x$ after absorbing affine terms into the two polynomials. | Up to 36 real solutions. The displayed composition is a crossing equation. There is no rule to draw the composite graph. |
| Power | $x^n=E(x)$, $x^m E(x)=c$, $E(x)^q=c(x-a)^p$ with integer exponents after clearing powers | Use the right real branches, including reflections. Check the origin separately and discard poles. The power graph exists on the positive side, with zero included for positive exponent. |
| Ellipse, parabola, hyperbola | $H(x)^2=Q_2(x)$ by completing the square in the ordinate | Degree up to 12. A conic linear in the ordinate gives degree at most seven. All nonsingular real conics with real arcs are affine images of these three types, using both hyperbola branches separately. |
| Cubic Bézier | $E(U(t))=V(t)$, $U,V$ arbitrary cubics or lower | Degree up to 18, with 18 real roots possible using $T_6(T_3(t))=t$. A rational parameter window converts to Bernstein controls over $P$. Recover $t$ from a nonconstant coordinate by degree at most three. |
| Quadratic abscissa on a cubic Bézier | $E(t^2)=a t^3+b t$ | Completing the square in the abscissa and subtracting the even part gives exactly this form. In the graph coordinate it gives $E(x)^2=x(ax+b)^2$ on $x\ge0$. Check the sign and the extra zero of $ax+b$. |
| Straight-guide warped text | An egg gives $H(x)^2=(x-c)^2 Q_2(x)$ on a bounded interval, including a pinched case. A general relative tilt of a rational quartic has degree bound 24. | §2 checks the actual handle and domain. The bound 24 is from substitution in a quartic, with no assertion of 24 real roots. |
| Sine or exponential | $V(t)=E(U(t))$ with $(U,V)$ an invertible affine image of $(t,\sin t)$ or $(t,2^t)$ | Recovers $t$ by the inverse affine map. Includes $e^{aE(x)+b x+c}=d E(x)+e x+f$ and the sine analogue when the two coordinates are independent. |
| Other text presets | For an allowed glyph piece and actual guides, substitute $(U,V)=A((1-v)T(u)+v B(u))$ into $V=E(U)$ | Only the plane point is automatic. Arc-length parametrized guides can hide $u$. No rule sends a drawn sextic through a text warp. |
| Offset of either curve | Substitute its displaced coordinates into the partner equation | The shape of the radical numerator matters. §4 gives a full readout for graph towers and treats boxes at turning points. |
| Length, prescribed arc, then box | $S_q(t)=\int_0^t\sqrt{1+q(x)^2}\,dx$, $q=E'$, and inverse levels | Every quintic $q$ works. Affine offsets add independent terms, §5. A pointwise inverse supplies a number, not its graph. |

These rows use [Defs](../../Pptc/Defs.lean) and
[TextBox](../../Pptc/Defs/TextBox.lean). For a parametrized partner the
formula $V-E(U)$ also covers every shear. For the two-graph row,
write the second graph in coordinates $u=a x+b y+c$, $v=d x+e y+f$,
$v=G(u)$. If $b\ne0$, eliminate $y$ from $v$ and solve for $x$ as
a polynomial in $u$ since $d-ea/b\ne0$. The other equation is
$u=a x+b E(x)+c$. This proves the normal form. At an isolated
analytic crossing a rational crop suffices even if infinitely many
other solutions occur globally. The elementary exponential and sine
rows of [Sextic Abel §5](../generalization/SEXTIC-ABEL.md) are the
unsheared cases. Interchanging axes also gives $\exp(E(x))=x$ and
$\sin(E(x))=x$.

**Recovery when the composition is hidden.** For a monic input $f$
of degree $mn$, $2\le m,n\le6$, test $f=H(E)-aX$, $\deg E=m$,
$\deg H=n$. Make both polynomials monic and $E(0)=0$ by changing
the intermediate coordinate. The top $m-1$ subleading coefficients
of $f$ determine the remaining coefficients of $E$ successively,
with divisor $n$. Subtract $E^n$, then read and subtract successive
multiples of $E^{n-1},\ldots,E$ by their leading terms. A linear or
constant remainder gives the test and the drawing, with its constant
absorbed in $H$. For $a=0$ just invert twice. For a cubic inner
coordinate and a full cubic right side, only the remainder of
degree at most two is needed, since the cubic term can be absorbed
into $H$. This gives the Bézier row for $m=3,n=6$ without supplied
parameters. Small generic perturbations of $T_6(T_6(X))-X$ retain
36 simple real roots. Here $T_n(\cos t)=\cos(nt)$ and $T_{36}(X)-X$
has 36 distinct roots by counting the angles $35t,37t\in2\pi\mathbb Z$
in $[0,\pi]$ **in union**, counting $0$ once.

**Where the general root proofs stand.**

* [Lean] [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean),
  commit `6d9f7f9`, proves every real root through degree ten.
  Its [crossing](../../Pptc/Algebraic/Decic/QuinticEngine.lean)
  needs only a quintic. After padding to ten slots, the possible
  powers are $10,8,6,4,3,2,1,0$ when $p_1=p_3=p_5=0$.
* [proof-review, interval, exact] [Sextic reach](Sextic-reach.md)
  supplies $p_1,\ldots,p_4=0$ in degree eleven with at least two
  nonreal pairs. The support is $11,6,5,4,3,2,1,0$. This is also
  enough for density on smooth real plane curves of degree eleven
  over $P$ or $P_{\rm Alg}$. The sixth derivative of $X^{11}-E(X)$
  is strictly increasing, so there are at most seven distinct
  real roots. Four consecutive traces in degree twelve leave degree
  **seven**.
* [proof-review, exact] [Odd traces](Odd-traces-11-12.md) instead
  uses $p_1=p_3=p_5=p_7=0$ after padding to twelve slots. Support
  $12,10,8,6,4,3,2,1,0$ fits the cubic Bézier. Omitting $p_7$ can
  leave $X^5$. Neither a sextic graph nor an affine change upgrades
  that prescribed cubic ordinate to a general quintic one.

## 2. The egg and the missing quartic

**Theorem [proof-review].** There are two coefficient tests, each
working on real open parts of an irreducible hypersurface in the
respective monic coefficient space. Both include all-real inputs.

* In degree twelve recover a hidden fractional linear coordinate
  in which the monic input is a sextic square minus an egg quartic.
  Generically the pole is rational in the input coefficients.
* In degree eleven, keep the coordinate and recover a missing
  twelfth slot by a septic. Generically on this second family the
  missing slot is rational in the coefficients too.

Passing the tests gives **all** real roots. Neither requires the
transformed generator or a square witness in an unknown field.
This uses the graph coordinate, distinct from the rational parameter
on the egg in [D0, row F](../algebraic/D0.md). The conic precursor
is [B2 §1b](../algebraic/B2.md).

### 2.1 Which remainders really work?

For monic $F$ of degree 12 take the unique monic sextic $H$ matching
$H^2$ to $F$ in degrees $12,\ldots,6$ by triangular subtraction.
Set $R=H^2-F$, of degree at most five. The following table is for
the displayed graph coordinate. All tests on a remainder involve
only small real-root steps.

| Remainder | Partner | Qualification |
|---|---|---|
| $\deg R\le2$ | Conic $y^2=R(x)$ | Include a pair of lines, a single point, or no real point by inspection. |
| $L(x)^2(ax+b)$, $L$ linear, $a\ne0$ | Cubic Bézier $x=(t^2-b)/a,\ y=tL(x)$ | Check $L=0$ separately. |
| $\lambda(x-c)^2(x-l)(r-x)$, $\lambda>0$, $l<r$, $c\notin(l,r)$ | Egg, or piriform when $c=l,r$ | Check $c$ separately. A node **inside** the interval has no justification here. |
| $a(x-b)^5$ | Reflected and scaled power $5/2$ | Use both signs on the side with nonnegative radicand. |

Outside the drawn branches an extra root can occur when a removed
linear factor vanishes. It is already in $P$. For the egg, $F(c)=0$
would be a repeated root, so this issue disappears for separable
input. A smooth general cubic or quartic remainder has no drawing
from this table.

**Checking the text constructor directly [proof-review].** The egg
theorem in [BilinearWarp](../../Pptc/Shapes/BilinearWarp.lean)
has a rule hypothesis. Here is a witness for the actual
[TextBox](../../Pptc/Defs/TextBox.lean) instead. Take two black circles
at 72 pt, zero spacing and baseline offset, no equalization, positive
box steps and Triangle Up with default stored settings. Each glyph
has ink width $W=1484\cdot72/2048$ and the advance is
$A=\mathrm{snap}(1764\cdot72/2048)>W$. Their vertical ranges agree.
After ink normalization the first glyph occupies $0\le u\le b$,
$b=W/(A+W)<1/2$, and the other begins at $1-b$. Use unit drawn
box dimensions. Crop to the left half. For handle $\alpha\in[0,1]$
the height is $D=1-\alpha+2\alpha u$. In the vertical coordinate
centered by subtracting the affine midline, the outline is
$$
 y^2=D^2 u(b-u)/b^2.
$$
Indeed the normalized ellipse has $(v-1/2)^2=u(b-u)/b^2$.
For $c\le l$ put $x=l+(r-l)u/b$. Take
$u_c=b(c-l)/(r-l)$ and $\alpha=1/(1-2u_c)$, an allowed first
handle in $P$. Then $D=2\alpha(u-u_c)$, so vertical scaling
gives precisely the table for any $\lambda>0$ in $P$. Reflect
horizontally for $c\ge r$. Every part of this witness is covered
by the constructor, including the handle stop. No continuous
variation of font metrics or of a glyph is used.

### 2.2 Finding the pole or the extra slot

For a degree-twelve binary form $F$ and a prospective pole $z$
with $F(z)\ne0$, use $x=1/(X-z)$, or $x=X$ at infinity. In the
finite chart expand
$$
 A(T)=F(z+T)/F(z),\quad
 h_0=1,\qquad
 h_j=\tfrac12\big([T^j]A-\sum_{i=1}^{j-1}h_i h_{j-i}\big).
$$
Write $B=\sum_{i=0}^6 h_iT^i$. The output graph is $H(x)=x^6 B(1/x)$.
The transformed input is $x^{12} A(1/x)$. An egg requires exactly
the following algebraic conditions **plus** the real shape check
in §2.1.
$$
 h_7=0,\qquad
 \Delta_4\left(\sum_{i=8}^{12} [T^i](B^2-A)\,T^{i-8}\right)=0.
 \tag{1}
$$
Here $\Delta_4$ is the binary quartic discriminant. The residual
polynomial inside it is the reversal of $R$. In particular one
must allow a root at infinity in this discriminant. Use the
reversed input at infinity, normalizing by its leading coefficient.

For a fixed degree-twelve input, clear denominators in (1), take
the gcd in $z$, and check infinity separately. For example set
$b_j=F(z)^j h_j$ and $a_j=[T^j]F(z+T)$. The first equation becomes
$b_7=0$, the five quartic coefficients become
$$
 F(z)^{12-i}\left(\sum_{k=i-6}^6 b_k b_{i-k}-a_i F(z)^{i-1}\right),
 \quad 8\le i\le12.
$$
The first polynomial has degree at most 70. To see the bound,
under $z\mapsto1/z$ put $\widetilde F(y)=y^{12}F(1/y)$. The local
normalized square root is multiplied by $(1+T/z)^6$ and its
argument increment is $-T/(z(z+T))$. Terms through order six
stay polynomials of degree at most six in $T$. The seventh
coefficient picks up $-z^{-14}$, hence
$b_7(F,z)=-z^{70} b_7(\widetilde F,1/z)$.
At a simple zero of $F$, $b_7$ equals
$\binom{1/2}{7}F'(z)^7\ne0$. For separable input there are no
false poles there. A nonzero gcd of degree at most ten can be
searched in $P$ by AllDecics. Any known real pole or real root
of a smaller factor works too. Check the resulting remainder.
Inverting the fractional linear map is arithmetic.

For monic degree eleven $f$ with the pole fixed at infinity, take
$$
 A(T)=T^{11} f(1/T)(1+uT).
$$
This pads by $X+u$. Now $h_7$ is a polynomial of degree seven
in $u$ with leading coefficient $\binom{1/2}{7}$. It has a real
root and **all** real candidates are in $P$. Test the discriminant
and the real shape for each, draw the successful crossing and discard
the spare. This is a complete test for the indicated fixed-coordinate
egg representation. The other rows in §2.1 with $\deg R\le4$ can
be tested in the same pass. A general quintic remainder evades it.

**Dimension and recovery [proof-review].** Work first over the
complex numbers. With a fixed pole, a monic sextic and a quartic
with a double root give an irreducible family of dimension $6+4=10$.
They are recovered by square completion. For a moving pole
the dimension is 11, since there are only finitely many poles
by the first equation for simple inputs. Equivalently parametrize
the projective form by $H_6^2-L^8 M^2 Q_2$ with linear forms
$L,M$ and a binary quadratic $Q_2$. For fixed pole with a marked
spare $s$, use $H(s)^2=(s-c)^2Q_2(s)$, which solves for the constant
of $Q_2$ on $s\ne c$. This irreducible incidence has dimension ten.
Removing the spare is finite-to-one by the septic. Its image closure
is a hypersurface in degree eleven. Both parametrizations have real
open subsets of the indicated dimension by the strict shape conditions
and simple real examples below. In particular an isolated real point
is not the source of the dimension assertion.

On these two parameter spaces divide the two test polynomials by
the known common linear factor corresponding to the pole or pad.
On the chart with $b_7$ of degree 70, or with septic of degree
seven, absence of another common factor is open by polynomial
division and the resultant. The examples verify this open condition
by reduction at a good prime. Thus the two gcds are generically
linear on the respective families and give rational recovery.
For degree twelve also check that infinity is not a candidate,
as ensured by degree 70. We make no assertion that all real points
of the algebraic closures pass the inequalities.

### 2.3 Two exact controls and separation from odd traces

Set
$$
 H_b(X)=12\prod_{i=-3}^{2}(X-i)+X+b,\qquad
 F_b(X)=H_b(X)^2-(X+5)^2(16-X^2).
$$
Use the monic normalizations of
$(X-1)^{12}F_{19}(1/(X-1))$ and $F_{20}(X)/X$.
[The script](scripts/sextic_interactions.py) verifies the following
[exact, exact mod p].

| Input | Simple real roots | Test gcd modulo 10007 | Actual crossing support | Centered cubic rank modulo 1000003 |
|---|---:|---|---|---:|
| Transformed $F_{19}$ | 12 | $z-1$ | every power from 12 to 0 | 105 |
| $F_{20}/X$ | 11 | $u$ | every power from 12 to 1 | 105 |

The known factors exist in characteristic zero and the first-test
degrees survive reduction. Thus the gcd certificates give exact
recovery, including the pole $1$ in the first example. In the second
the drawn degree-twelve polynomial has one spare zero. Squarefree
factor degrees at primes $(37,13,11)$ for $F_{19}$ are
$(12),(1,11),(2,5,5)$, and at $(97,191,11)$ for $F_{20}/X$ they
are $(11),(1,10),(1,1,2,7)$. Each group is transitive and doubly
transitive and contains a transposition by powering. They are
$S_{12}$ and $S_{11}$. Rational inversion preserves the first group.
The full rank in [Odd traces §1](Odd-traces-11-12.md) excludes
centered cubic changes even over the complex numbers.

**Even a padded fractional linear odd-trace change fails on the
second input.** For a finite pole $z$ off the roots $x_i$ of the
integral input $f=F_{20}/X$, any such change up to scale is
$w_i+d$ with $w_i=f(z)/(z-x_i)$. The spare must be
$-\sum(w_i+d)$. The elementary symmetric coefficients of $w$ are
$e_j=f(z)^{j-1}[T^j]f(z+T)$ for $j\ge1$. Use Newton sums to
form $G_j=\sum(w_i+d)^j-(\sum(w_i+d))^j$. Take the two resultants
in $d$ of $G_3$ against $G_5,G_7$. Their degrees in $z$ are at
most 150 and 210 by homogeneity in the $w_i$ of degrees 15 and
21, since each $w_i$ has degree ten in $z$. Exact integer
interpolation gives degrees 135 and 189. Their gcd has degree 33
and all its roots are roots of $f$, excluded poles. At infinity
use $w_i=144x_i$ and both resultants are nonzero. This proves
separation from [Odd traces §4](Odd-traces-11-12.md) as a method
of preparing this input. It does not exclude other changes or say
that the numbers themselves were previously inaccessible.
