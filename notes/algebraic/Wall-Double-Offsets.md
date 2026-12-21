# Two offset curves and the trace norm

2026-12-20 · Codex (GPT-6) · Front 4 · Full $P$ only · [proof-review]

**The positive target in [Square Sections §9](Wall-Square-Sections.md)
is attained.** For $3\le k\le e=m2^m<k2^k$ there are totally
positive rational polynomials of degree $N=k2^k e$ with group
$S_N$ for which the unique relation with the specified poles
requires the product of **all $k+1$ radicals**. Both offset
drawings are recoverable from the polynomial and fixed shifts.
The [exact control](scripts/WALL_double_offsets_out.json) has
512 real crossings. Neither $M$ nor $M_8$ is used as an offset field.

**The general input.** There are two different failures. For
the ordinary trace norm, the leading coefficient at just one
pole excludes *every* plane partner of the matching degree in
the separated configuration (§4). Moving the certificate to a
plane coordinate removes that defect. It produces an actual
plane partner for every input, with all the required real
intersections. But no arc of this partner can come from the
offset constructions of §5. Moreover **every birational plane
model** of either square-witness curve fails for rational-base
offsets while any root is missing (§6), even without a retained
alternating group. Obtaining individual auxiliary numbers in
$P$ and real closedness remain open.

## 0. Relevance gate and proof design

[Square Sections §9](Wall-Square-Sections.md) asks for a drawing
with unbounded products in a *unique* relation and, for an arbitrary
totally real input, a way to draw the norm in (8). Fix the generator
$x$, the extra square $s^2=x$, the shifts $w_i^2=x+b_i$ and the
reduced divisor $E$ above the $-b_i$ before testing either claim.

**First test.** Use two guarded offset arcs with $k$ and $m$ terms.
Their degrees should be $n=k2^k$ and $e=m2^m$. A general affine
placement should give $ne$ distinct abscissae, symmetric monodromy
and an open set on which all $ne$ crossings are real. Pulling back
the second equation should force a product using all $k+1$ signs
in $L(eE)$ when $e\ge k$. If any of the degree, separation, reality,
reconstruction or support steps fails, this misses the positive
target. The proof starts from two transverse systems of parallel
lines in the limit of the two placements. A rank and sign check
will test the passage from that limit to actual drawings.

**Second test.** Match $ke=2^D$ to the trace norm of any supplied
degree-$D$ polynomial. Can the same pole space and signs give
the same section by a choice of weights and a plane partner?
At a pole the leading coefficient of a polynomial in the two
coordinates sees only the direction there. The trace norm sees
the other signs as well. Translate the hidden roots to the left
of every pole and compare absolute values at the leftmost pole.
An incompatibility would exclude an entire method even with
freely chosen real weights and arbitrary partners of the required
degree. A match would leave the lower coefficients to construct.
Neither a support count alone nor one more symmetric field answers
this test.

**Third test, after the pole comparison.** Replace the test
$v(T)^2=x-T$ by $v(T)^2=Y-T$ with $Y$ the drawn ordinate.
This forces the trace norm into the plane polynomial ring.
The partner now has abscissa $\sum d_j\sqrt{Y-\alpha_j}$.
Try to draw its arcs by an arbitrary chain of offsets. On this
curve all points at infinity have vertical limiting tangents.
On an offset, conjugating over the original parameter can
introduce poles at nonreal tangent directions. If these poles
cannot cancel, any such drawing must already have the genus
in the base curve. A successful construction would instead
supply the ordinate shift. Test the two assertions on the
whole class of trace curves, independently of degrees or heights
of the drawing constants.

## 1. The two plane curves [proof-review]

Write $B_k$ for the smooth projective model of
$$
 s^2=x,\qquad w_i^2=x+b_i,\qquad
 b_i=6^{4(i-1)}\quad(1\le i\le k).
$$
Only distinct positive rational shifts are required for the
algebra. Put $P_b=\prod_i(x+b_i)$. Write $I$ for the reduced
divisor above infinity and $E$ for the sum of the reduced
divisors over the $-b_i$. Each reduced fibre here has degree
$2^k$ by the distinct simple branch values and the common
ramification index two at infinity. Use nonzero rational weights.
$$
 (X,Y)=\sum_i\frac{a_i}{w_i}(-s/b_i,1),\qquad n=k2^k.       \tag{1}
$$
The second curve is given by the same recipe with $m$ terms
in its own variables, coordinates $(U,V)$ and degree $e=m2^m$.
Place the two by equating $(U,V)$ to an invertible affine
function of $(X,Y)$. Write $F(X,Y)=0$ for the placed second
curve and $F_j$ for its homogeneous part of degree $j$.

**Degree and inverse.** In (1) each coordinate has poles
bounded by $E$, with $Y$ having precisely those simple poles.
There are no base points in $[1:X:Y]$ as sections of $E$.
Differentiating with respect to $s$ gives $dY=s\,dX$ and
$dX/ds=-\sum a_i/w_i^3\ne0$ by the independent signs. Thus
the tangent slope recovers $s$ rationally on the plane curve.
Over $\mathbb C(s)$ the $w_i$ have independent square classes
in the sense that the $s^2+b_i$ are independent modulo squares.
No nonidentity sign change fixes $Y$. Hence $(X,Y)$ generates
the whole function field. The image has degree $\deg E=n$.
This argument works with arbitrary nonzero weights, including
one term. At a smooth affine point with nonvertical tangent,
the slope gives $x$ by squaring.

**Drawing.** For either curve use [Square Sections §2](Wall-Square-Sections.md)
or [Ampleness §1](Wall-Offset-Ampleness.md). On a compact
slope interval take a large circle guard, add the individual
signed displacements by scaling, offsetting and undoing the
scaling, then subtract the guard. A guard radius exceeding
$(1+\max s^2)^{3/2}\sum |a_i|/b_i^{3/2}$ keeps the first
coordinate of every guarded partial arc strictly increasing.
Use both signs of the slope and all signs of the weights.
The two arcs are drawn separately and intersected after the
affine placement. On sufficiently small rational slope windows
around an isolated transverse crossing their intersection is a
singleton. The inverse above uses field operations on the measured
coordinates and the first implicit equation, obtained by elimination
from (1). Alternatively, the last guard circle in Ampleness
recovers the slope. The endpoint here is an actual curve
intersection under [Defs](../../Pptc/Defs.lean) and the
[inventory §1](ledger/FRONTS/engines-and-ppt-primitives.md).
There is no assumption of a primitive for adding two curves
or for taking roots of a dense characteristic polynomial.

## 2. Real intersections and unbounded products [proof-review]

**Theorem 1.** Let $k\ge3$, $k\le e=m2^m<n$. For the fixed
shifts above there are infinitely many rational choices giving
$N=ne$ distinct positive values of $x$ at real crossings, with
group $S_N$ and splitting fields successively disjoint from any
given number field. All these numbers belong to $P$.
In the field of one root, all $k+1$ indicated squares exist.
The unique relation in $L(eE)$ requires the sign character
$s w_1\cdots w_k$. This holds for arbitrarily large $k$,
for instance $k=2m$ with $m\ge2$.

### The intersection argument

For two irreducible affine plane curves of degrees $n,e$, their
product in affine four-space has irreducible projective closure
in $\mathbb P^4$ of degree $ne$. Indeed the two homogenizations
in the common homogenizing coordinate cut it out. Their joint
zero set at infinity has dimension one (joins between the two
finite sets of directions). Thus the complete intersection has
no surface component there and is generically reduced on the
affine part. Cut by two general hyperplanes. By
[Bertini irreducibility](https://stacks.math.columbia.edu/tag/0G4C)
the first cut is an integral curve, taking the reduced structure,
of degree $ne$ since the general cut is generically transverse.
Varying the second gives $S_{ne}$ by
[Kadets, Prop. 1.1](https://arxiv.org/pdf/1809.07293#page=1).
Equivalently do this over the algebraic closure of the field of
the first hyperplane coefficients. Both two-by-two coefficient
blocks are generically invertible, giving exactly the allowed
affine placements. One can keep the two ordered equations as
parameters throughout.

The cut avoids infinity, singularities and the exceptional loci
of the birational inverses. Distinct points with common first
$x$ vary in dimension at most three in the square of the product,
since $x$ is nonconstant on the first curve. Containing a given
distinct pair costs two independent conditions on *each*
hyperplane. Thus all $x$ are distinct in a general cut. The
same reasoning applies to any specified nonconstant function
on the second curve. All coordinates of a crossing and its
unique lifts therefore belong to the root field of its $x$.

### The real open set

First impose the two equations $Y=1$ and $V=1$. For the first
use $a_i=6^{k+i-1}$. At $x=b_i$ the $i$th summand has magnitude
$6^{k-i+1}/\sqrt2$ and all other terms together have magnitude
at most $(2/5)6^{k-i+1}$, by summing the two geometric tails.
Thus $Y-1$ has the sign of that summand. At a sufficiently
large endpoint it is negative on every sheet. Among the $2^k$
choices for the $w_i$, exactly half switch sign across each of
the $k$ intervals between successive knots including the last
endpoint. Both signs of $s$ work. This gives $n$ distinct points
on the normalization. They exhaust the pole degree and are simple.
The same holds on the other curve with its own weights.

The product gives $ne$ transverse solutions on the two
normalizations. They persist under small real perturbations
of both equations, where we impose invertibility and the other
open conditions. This argument counts points on the normalization
even if the limiting equations give coincidences in the plane.
General nearby equations avoid all coincidences. The same proof
works with any two totally real simple line cuts in the required
real regions. Since geometric and arithmetic groups are both
$S_N$, the generic splitting field is regular. As in
[Square Sections §3](Wall-Square-Sections.md), specialize together
with the normal closure of any fixed finite extension, using
Hilbert irreducibility and [Serre, Thm. 3.5.3](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=45)
with weak approximation to stay in the box. Repeat including the
previous splitting fields.

### The unique character calculation

The input polynomial, up to a constant, is
$$
 g(x)=\operatorname{Norm}_{B_k/\mathbb P^1_x}
           \left(P_b^{e/2} F(X,Y)\right).                    \tag{2}
$$
Indeed the factor is regular at every finite point and has pole
order at most $ke$ at each point of $I$. The general placement
avoids the images of $I$ and the directions over $E$ on the
partner, so there are no extra branch zeros and the norm has
degree $ke\,2^k=N$. Alternatively the upper bound and the $N$
distinct zeros already prove equality.

Evaluation at the lifted root in $K=\mathbb Q[x]/g$ has kernel
of dimension at most one on $L(eE)$, since $N$ distinct zeros
exhaust the pole bound. Multiplication by $P_b^{e/2}$ identifies
this space with $L(ke I)$ with basis
$$
 x^j s^\nu w_S,\quad 2j+\nu+|S|\le ke,\qquad
 \nu=0,1,\quad j\ge0,\quad w_S=\prod_{i\in S}w_i .           \tag{3}
$$
This follows by sign projection and the smooth affine coordinate
ring, as in [Square Sections §1](Wall-Square-Sections.md).
The numerator in (2) supplies the kernel vector.

For clarity, the affine translates and linear substitutions of
any polynomial of degree $e$ span all polynomials of degree
at most $e$ in two variables. Pass to rank-one substitutions
by Zariski closure of a vector space. Restrict to a direction
with nonzero leading coefficient and vary the scale and
translation on that line to span powers of any linear form
through degree $e$ by interpolation. These powers span each
binary homogeneous piece. In particular test $XY^{k-1}$.
Its coefficient at $s w_1\cdots w_k$ after clearing is
$$
 -(k-1)!\left(\prod_i a_i\right)
          \left(\sum_i 1/b_i\right)P_b^{e/2-1}\ne0 .
$$
Only the terms using every $w_i$ once contribute. Thus the
coefficient is nonzero for a general placement, a condition
we impose in the real box. Changing any of the chosen signs
cannot remove it. For $e<k$ even using all $e$ factors cannot
supply all $k$ distinct $w_i$. This proves the sharp threshold
for this particular character. $\square$

## 3. Reading both drawings from the coefficients [proof-review]

**Theorem 2.** In Theorem 1, on a nonempty Zariski open of the
placements, the coefficients of $g$ with the fixed first shift rule
and sizes suffice. One recovers the first weights up to scale
and signs, the second plane equation in that scale, and an
offset construction of the latter. No second shift list or
placement matrix is needed. The first two recoveries work for
an arbitrary plane partner of degree $e<n$ satisfying the
nonvanishing and rank conditions below.

Start with irreducible $g$ and factor $g(T^2-b_i)$ and $g(T^2)$
over $\mathbb Q$. For each required square a factor of degree
$N$, written $A(T^2)+T C(T^2)$, gives its square root
$-A(x+b_i)/C(x+b_i)$ with $b_i=0$ for $s$. Indeed the square
root generates $K$, and $C$ cannot vanish there by degree and
irreducibility. Verify the identities and compute the kernel on
(3). For the inputs of Theorem 1 the kernel is one-dimensional.
Use either sign for each square root. Changing a $w_i$ changes
the corresponding weight sign and changing $s$ reflects $X$.

### First weights from two coefficients at a pole

Divide the kernel numerator by $P_b^{e/2}$ to get $T$.
Use the local parameter $w_i$ at $x=-b_i$, with
$s=\sigma+O(w_i^2)$, $\sigma^2=-b_i$. Write
$u_j=1/b_j$, $v_j=(-\sigma u_j,1)$.
At this pole the remaining $w_j$ have residues
$\omega_j=\pm\sqrt{b_j-b_i}$. The first two coefficients of
$w_i^e T$, if $T=F(X,Y)$, have the form
$$
 A=a_i^e F_e(v_i),\quad
 B=a_i^{e-1}\left(F_{e-1}(v_i)+
           \sum_{j\ne i}\frac{a_j}{\omega_j}
                          \nabla F_e(v_i)\cdot v_j\right).
                                                               \tag{4}
$$
The constant $A$ is independent of the other signs.
In $B/A$ read the coefficient $R_j(\sigma)$ of
$1/\omega_j$ by sign projection, and set $R_i=e$.
The common factor from $P_b/w_i^2$ has no linear term.
By Euler's formula
$$
 R_j(\sigma)=\frac{a_j}{a_i}
   \big(e+h_\sigma(u_i-u_j)\big),\qquad
 h_\sigma=\sigma\,\partial_X F_e(v_i)/F_e(v_i).               \tag{5}
$$
Solve for $r_j$ by requiring $(R_j(\sigma)r_j)_j$ to lie
in the span of the vectors $\mathbf1,u$ at both signs of
$\sigma$. The rows are over $\mathbb Q$ on separating the
constant and $\sigma$ coefficients. If $h_+\ne h_-$,
both $(a_j r_j)_j$ and $(u_j a_j r_j)_j$ are in that span.
The three vectors $\mathbf1,u,u^2$ are independent for $k\ge3$,
so all $a_jr_j$ are equal. This recovers the weights.
The two tests $A\ne0$ and $h_+\ne h_-$ hold generically even
for one fixed $i$. In the rank-one limit
$F_e=(X+Y)^e$ up to scalar, they hold by direct substitution.
As in §2, the limit witnesses nonvanishing on an open set
of invertible placements.

With this normalization, solve linearly for the polynomial
$F$ of degree at most $e$ pulling back to $T$. The first
plane curve has degree $n>e$, so restriction is injective.
Check the equality as functions by reduction in the square
algebra. This also gives uniqueness over $\mathbb C$ for
the specified lifted divisor when the weights are unknown.

### The second offset from tangent lines

Compute the equation of tangent lines $Y=tX+h$ to the second
curve. For example eliminate $X,Y$ from $F=F_X+tF_Y=0$,
$h=Y-tX$ over $\mathbb Q(t)$, inverting $F_Y$ to discard
singularities, and take the monic squarefree equation in $h$.
For a translated affine image of the second offset this is
$$
 J(t,h)=\prod_{\epsilon\in\{\pm1\}^m}
       \left(h-h_0(t)-\sum_j\epsilon_j\sqrt{Q_j(t)}\right),    \tag{6}
$$
where $h_0$ is affine linear and the $Q_j$ are pairwise
nonproportional rational positive definite quadratics.
Indeed before the placement, $V-tU$ is
$\sum c_j\sqrt{t^2+b'_j}/b'_j$. More intrinsically, for
$l=(-t,1)^t$ the contribution is the signed square root
of the positive definite quadratic form in $l$ with matrix
$c_j^2\operatorname{diag}(1/b'_j,1)$.
Under an invertible linear map substitute its transpose on
$l$ and add the translation's pairing with $l$. All signs
occur and give distinct elements over $\mathbb C(t)$ by
the separate pairs of simple zeros. Conversely the generic
tangent comes from the normalization, so (6) has no other
roots.

The mean of the roots gives $h_0$. Taking the formal logarithm
of the centered exponential moment series gives
$$
 \log\left(2^{-m}\sum_{J(t,h)=0}
        \exp(z(h-h_0))\right)
   =\sum_j\log\cosh(z\sqrt{Q_j}).
$$
These are just polynomial operations up to order $2m$.
Every coefficient of $z^{2r}$ in $\log\cosh z$ is nonzero:
its derivative $\tanh z$ has alternating nonzero odd
coefficients by $y'=1-y^2$, $y(0)=0$. Thus Newton sums of the
roots of $J$ give $\sum Q_j^r$ for $1\le r\le m$. Newton
identities and factorization in $\mathbb Q(t)$ give the
individual $Q_j$. Check (6) exactly. This uses rational
factorization because each quadratic is individually rational
in our construction.

If $Q_j=l^t M_j l$, the actual contact point is the translation
plus the sum of the signed $M_j l/\sqrt{Q_j}$, as follows
also from $X=-dh/dt$, $Y=h+tX$. Factor each positive definite
$M_j=A_j A_j^t$ using field operations and positive square
roots. On a guarded arc, apply $A_j^{-1}$, offset by the
appropriate signed unit distance, and undo the change. This
adds exactly that term by [Ampleness §1](Wall-Offset-Ampleness.md).
The guard can dominate every derivative on a compact slope
interval by the same argument as in §1. All required tangents
are finite and smooth in general position. These steps draw
the recovered curve and complete the reconstruction. $\square$

## 4. Applying the test to the supplied polynomial [proof-review]

For any separable totally real $f$ of degree $D$, translate its
roots $\alpha_j$ strictly to the left of $-b_k$, with the $b_i$
in increasing order. This is the allowed translation in
[Square Sections §4](Wall-Square-Sections.md). Use the extra
square version of its hyperplane, writing
$$
 L=c+A_0s+\sum_i A_iw_i,\qquad
 H=\prod_{\tau\in\{\pm1\}^D}
   \left(L+\sum_j\tau_j d(\alpha_j)\sqrt{x-\alpha_j}\right).
                                                               \tag{7}
$$
For $ke=2^D$, $e$ even, $H/P_b^{e/2}$ lies in $L(eE)$.
Its general section has $N=2^{k+D}=ne$ distinct abscissae.
The hyperplane proof in Square Sections §§4 and 8 applies
unchanged: at infinity on the full cover there are $2^{k+D}$
simple poles, and the linear system contains all the radical
coordinates after base change. Near $w_1=\sqrt{x_0+b_1}$
all points are real for $x_0>0$. For $ke\ge k+1$ the term
$c^{ke-k-1} A_0\prod_i A_i$ witnesses the full character.
For instance take $m=2^r$, $k=2m$, $D=m+2r+1$ with $r\ge1$.
Then Theorem 1 and (7) have the same pole space, degree
and full character. At $D=9$ this is $k=8,e=64,N=131072$.
Changing the number of visible terms alone was already allowed
in Square Sections §9.

**Theorem 3 (ordinary norm).** Suppose $k\ge3$ and at least
two of $A_1,\ldots,A_{k-1}$ are nonzero. For *any* real
hyperplane data in (7), no polynomial in (1) of degree at most
$e$ pulls back to $H/P_b^{e/2}$ up to nonzero scalar, for
any weights in (1), even allowing complex partner coefficients.
In particular, when there are $N$ distinct positive zeros with
the specified lifts, no proper crossing with such a partner
contains them all.

**Proof.** At $w_k=0$ fix $s=i\sqrt{b_k}$, where $i^2=-1$.
The leading term (4) must be independent of the signs of the
other $w_j$. After multiplying by the same nonzero constant
at all these poles, that term for (7) is
$$
 \prod_\tau (c+r_\tau+i z),\quad
 r_\tau=\sum_j\tau_j d(\alpha_j)\sqrt{-b_k-\alpha_j}\in\mathbb R,
 \quad z=A_0\sqrt{b_k}+\sum_{j<k}\epsilon_j A_j\sqrt{b_k-b_j}.
$$
Its squared absolute value $\prod_\tau((c+r_\tau)^2+z^2)$
is strictly increasing in $z^2\ge0$. But $z^2$ has a nonzero
pair character for any two nonzero summands with free signs.
It cannot be constant. The last assertion follows from
uniqueness in $L(eE)$. $\square$

The nonzero-weight hypothesis holds automatically for a simple
full-degree norm in $x$: omitting any visible radical repeats
its two sign factors. Changing any individual square-root sign
does not alter the test. In the irreducible rational case with
rational weights, even a single root on a rational partner of
the indicated degree would give all the conjugate lifts, up to
these fixed sign changes. This last argument requires that the
preparation field retain the orbit. The theorem does not cover
interlaced hidden branch values, a higher-degree partner,
another generator, or acquisition using further fields.

## 5. A certificate in a plane coordinate [proof-review]

Instead of (7) use a second curve with coordinates $(U,V)$
given by
$$
   C:\quad J_f(U,V)=
   \prod_{\tau\in\{\pm1\}^D}
      \left(U-\sum_j \tau_j d(\alpha_j)\sqrt{V-\alpha_j}\right)=0,
   \qquad d(\alpha_j)\ne0 .                                  \tag{8}
$$
Here $f$ is monic separable totally real over $\mathbb Q$,
$D\ge3$, and $d\in\mathbb Q[T]$. One may take $d=1$.
The norm is computable by symmetric polynomials, or as a
determinant in the algebra of the $D$ coefficients of $v$
in $v(T)^2=V-T\bmod f$, using $U-\operatorname{Tr}(dv)$.
It requires no target root as a constant.

**Proposition 4 (placement).** Take $e=2^D$, $k=D$, $n=k2^k$.
With the first curve (1) one can produce totally positive
$S_{ne}$ inputs as in Theorem 1, with (8) as the placed
second polynomial. At every lifted root one has
$$
                v(T)^2=V-T\bmod f,\qquad v\in K[T].           \tag{9}
$$
The $ne$ values of $V$ are distinct and can all be put in
any prescribed open interval above the roots of $f$.
Here $V$ is a rational affine function of the **two** coordinates
in (1). Theorem 2 recovers the weights and the placed plane
equation on the general members. This assertion does not
supply a drawing of (8).

**Proof.** Over $\mathbb C(V)$ the square roots of $V-\alpha_j$
are independent by their simple zeros, and no sign change
fixes the sum. Thus (8) is geometrically irreducible and the
curve has the entire multiquadratic function field. Its total
degree is $e$, since the coefficient of $U^{e-i}$ has degree
at most $i/2$ in $V$. Its leading form is $U^e$.
The line $V=V_0$ for general $V_0$ in the interval therefore
has $e$ distinct simple real intersections. Apply the product
and placement arguments of §2 with this line. The full-character
and recovery arguments only need a nonzero leading form,
and $k\le e<n$. At general crossings $V$ determines all the
signed square roots **together with** $U$. Equivalently,
over $K$ impose (9) and $\operatorname{Tr}(dv)=U$ on the
finite algebra used for the determinant. The geometric fibre
is reduced with a single point, hence linear algebra gives
$v$ over $K$. This avoids a choice of ordering of the
$\alpha_j$. $\square$

Obtaining $D$ such distinct ordinates together with (9) in
$P$ would solve $f$. In particular obtaining $D$ of the $x$
suffices, since the other coordinates are in the root field.
In $P[T]/f$, solve for a nonzero dependence among $1$ and
the $D$ units $1/v_l$. Evaluate at each target root.
The resulting signed sum of reciprocals of
$\sqrt{V_l-T}$ plus a constant cannot vanish identically by
the distinct branch points. [Reciprocal Sections, Thm. 1](Wall-Reciprocal-Sections.md)
draws each isolated real solution. No acquisition of the
auxiliary inputs has been assumed in Proposition 4.

### Why the second curve cannot be drawn this way

**Theorem 5 (directions at infinity).** Consider a finite chain
of real invertible affine maps and ordinary signed offsets of
regular arcs, allowing restriction to subarcs. Start with a
rationally parametrized plane curve. If a nonconstant output
arc lies on an irreducible algebraic plane curve all of whose
geometric points at infinity are real, that curve has genus
zero. The statement concerns the positions at infinity, without
any smoothness assumption there. It allows arbitrary real
drawing constants.

**Proof.** Work on an open regular analytic piece. For a rational
base such a piece suffices: offsets and affine operations on
the piece are analytic away from isolated failures of regularity,
and one can shrink to avoid them. Tracing in the opposite
direction only changes signs. A line stays a line, so assume
nonconstant tangent slope. An offset preserves the tangent
direction wherever the output is regular: the derivative of
the unit normal is parallel to the tangent. Combine all affine
linear parts on the base, keeping translations in it. In this
final frame write $R(u)$ for the rational base and $t=t(u)$
for its tangent slope. With $l=(-t,1)^t$ the output has the form
$$
       Z=R(u)+\sum_j \lambda_j
                    \frac{M_j l}{\sqrt{l^tM_jl}},\qquad
         M_j=A_j A_j^t>0 .                                  \tag{10}
$$
Indeed if $A_j$ is the subsequent linear transformation,
the old normal is parallel to $A_j^t l$ and normalization
before applying $A_j$ gives (10). This uses the tangent of the
*output* as well. Work off the finitely many vertical tangencies
of the base. Proportional matrices can be combined, dropping
zero sums. The quadratics $q_j=l^t M_j l$ now have disjoint
pairs of simple nonreal zeros.

Pass to the field $\mathbb C(u)(\sqrt{q_j(t(u))}:j)$.
This is Galois over $\mathbb C(u)$ even when some of the
square classes become dependent. If any element of the group
changes a surviving sign, subtract $Z$ from its conjugate.
At any place over a zero of the corresponding $q_j$ that
term has a pole in at least one coordinate since $M_j l\ne0$.
All other terms of the **difference** are regular there.
Such places exist because $t$ is nonconstant. The base cancels
even if it has a pole there.

Both $Z$ and its conjugate lie on the same curve and have
tangent slope $t$. Neither can have a pole over that nonreal
value of $t$. Indeed, at any pole on a parametrized branch
write the coordinate pair as $z^{-r}(A,B)+O(z^{1-r})$ in
a local parameter, $(A,B)\ne(0,0)$, $r>0$. Differentiating
shows that the limiting tangent direction is $[A:B]$, exactly
the point $[A:B:0]$ of the curve at infinity. This direction
is real by hypothesis. This contradicts the pole in the
difference. Thus $Z$ is fixed over $\mathbb C(u)$ and gives
a rational parametrization, possibly multiple, forcing genus
zero. $\square$

The argument covers arbitrary length from the rational algebraic
bases, including power curves in rational exponents and rational
pieces of the allowed warps. A singular affine map collapses to
at most a line, which cannot help. On a regular piece starting
from sine or exponential, an algebraic output with nonconstant
tangent would make the base algebraic over $\mathbb C(t)$ by
subtracting (10): the algebraic output has function field
finite over its nonconstant slope. This would give a polynomial
relation between the argument and its sine or exponential on
an interval. Analytic continuation and exponential growth
on the imaginary or positive real axis respectively preclude
it (compare the highest power to the lower ones).
This reasoning concerns arcs, not the arithmetic obtainable
from their intersections, lengths or endpoints.

**Corollary 6.** No arc of (8), in any invertible real affine
placement, is obtainable by the chains of Theorem 5. Further,
fix the first drawing and the $ne$ plane points of Proposition 4.
No other irreducible algebraic partner of degree **less than
$n$** drawn by such a chain contains all of them. If the first
weights are also allowed to vary with the same $x$, shifts
and signed lifts, this exclusion holds through degree $e$ on
the recovery open set.

Indeed (8) has just the real point $[0:1:0]$ at infinity.
Its projection to $V$ ramifies at the $D$ branch values and
infinity, with index two at all points over each. Riemann–Hurwitz
gives genus $1+(D-3)2^{D-2}>0$. Apply Theorem 5. A different
irreducible partner of degree $l<n$ meets (8) in at most
$le<ne$ points by Bézout. For variable first weights use
uniqueness in (3) and (4)–(5), followed by injectivity of
restriction through degree $e$. Omitting a first weight
would already lose pole degree. The only freedoms are common
scale and reflections, which preserve the obstruction.

With the first drawing fixed, the same Bézout argument excludes
a single such crossing over a preparation field if its orbit
there has more than $le$ distinct plane points and the partner
equation is defined over that field. Here the plane coordinates
generate the root field by the tangent readout. This is a
restriction on direct acquisition while the orbit is large.
It does not exclude towers that shrink the orbit first.

## 6. Can a different plane model work? [proof-review]

The test at infinity is not birationally invariant. Test whether
the *image field* of a rational-base offset still admits an elementary
abelian quotient to a rational curve over the available constants.
Merely embedding in a multiquadratic extension would not imply this.
The mechanism is to recover the new radicals by averaging the tangent
intercept, then compare the required group with the automorphisms
of the two square-witness curves. Failure of either step would
leave a birational re-embedding open.

**Theorem 7 (offset image field).** Let $K_0\subset\mathbb R$
be closed under positive square roots. For a chain as in Theorem 5
over $K_0$ starting with a curve rationally parametrized over $K_0$,
the function field of the nonconstant output curve itself is a
multiquadratic Galois extension of a rational function field over
$K_0$, possibly of degree one. The deck transformations are
individually defined over $K_0$.

**Proof.** A line is immediate. In (10) set $F=K_0(t)$, $L=K_0(u)$
and $W=F(\sqrt{q_1},\ldots,\sqrt{q_b})$. Use roots in the germs
along the arc, with signs absorbed into the $\lambda_j$. Combine
proportional forms. The $q_j$ are independent modulo squares
over $F$ by the disjoint simple zero pairs. They need not stay
independent over $L$. The image field $K=K_0(Z_x,Z_y)$ contains
$t=dZ_y/dZ_x$ by implicit differentiation. Thus it contains
$$
 h=Z_y-tZ_x=h_R+\sum_j\lambda_j\sqrt{q_j},\qquad h_R\in L .
$$
Inside a finite Galois closure of $LW/F$ let $p$ average over
the subgroup fixing $W$. This subgroup is normal since $W/F$
is Galois, so $p$ commutes with the whole group. For every
intermediate field $A$, $p(A)\subseteq A\cap W$: the subgroup
fixing $A$ still fixes the average. In particular
$$
 p(h)\in K\cap W,\quad
 p(h)=p(h_R)+\sum_j\lambda_j\sqrt{q_j},\quad p(h_R)\in L\cap W .
$$
Every intermediate field of $W/F$ is spanned over $F$ by the
sign monomials it contains, by taking invariants in the monomial
basis. If $\sqrt{q_j}\notin L$, the $j$th singleton has zero
coefficient in $p(h_R)$ and nonzero coefficient in $p(h)$.
Consequently **each** such radical belongs to $K$.

Subtract the corresponding vector terms from $Z$ in (10),
leaving $Z_0\in (L\cap K)^2$. Then
$$
 K=K_0(t,Z_{0,x},Z_{0,y})
              \big(\sqrt{q_j}:\sqrt{q_j}\notin L\big).
$$
The first field on the right is rational by Lüroth since it
contains nonconstant $t$ and lies in $K_0(u)$. The rest is a
compositum of quadratic extensions over it. In particular the
proof never requires recovering the base parameter. $\square$

**Theorem 8 (all birational models).** Suppose a separable
totally real $f$ has an irreducible factor of degree at least
nine over $K_0$. Neither the normalization of (8) nor the
projective witness curve
$C_f=\{[v]:v^2\in\langle1,T\rangle\bmod f\}$ of
[Ampleness §3](Wall-Offset-Ampleness.md) has **any**
$K_0$-birational plane model drawn by the chains of Theorem 7.
The same holds for twists preserving the geometric sign cover
and branch action. No alternating-group hypothesis is required.

**Proof.** Treat the two curves together. Over algebraically
closed constants the first has branch set the roots and infinity,
the second just the roots (divide the square coordinates by one
of them, giving ratios of linear forms). Write $b$ for the
branch set size. Both are elementary abelian covers of the
line of rank $b-1$, with inertia involutions indexed by the
branch points subject only to the product-one relation.
The deck group is $E=\mathbb F_2^b/\langle\mathbf1\rangle$.
These are generalized Fermat curves of type $(2,b-1)$.
By [Hidalgo, Kontogeorgis, Leyton-Álvarez and Paramantzoglou,
Theorem 3 and Corollary 5](https://arxiv.org/pdf/1409.3063#page=5)
the generalized Fermat group of this type is unique over
$\mathbb C$ when $b-2>2$. Hence all automorphisms normalize
$E$ and act on the quotient line with kernel $E$. Galois acts
on $E$ by the permutation action on inertia labels.

Let $H$ be an elementary abelian 2-group of automorphisms
individually defined over $K_0$. Its image in
$\mathrm{PGL}_2(\mathbb C)$ has order at most four: diagonalize
a nonidentity involution to $z\mapsto-z$. Its centralizer consists
of $az$ and $a/z$, with at most two scaling elements of
exponent dividing two.

Suppose the branch action has $r$ orbits, one of size $l\ge9$.
There are $2^{r-1}$ classes represented by invariant vectors.
A fixed class represented by $v$ satisfies
$\gamma v-v=\chi(\gamma)\mathbf1$ for a character $\chi$ of
the finite permutation group. This character vanishes on a
point stabilizer of the orbit of size $l$. All such characters
together number at most $l$: their common kernel contains that
stabilizer and the quotient by this kernel is elementary
abelian of order at most $l$. The kernel of the map from fixed
classes to characters consists precisely of the classes with
invariant representatives. Hence
$$
                  |H|\le4|E^{\rm Gal}|\le 2^{r+1}l .          \tag{11}
$$

Every map to the line has degree at least $2^{b-3}$. If invariant
under all inertia flips it factors through the sign quotient.
Otherwise compare it with its translate by a flip that changes
it. The maps agree at the $2^{b-2}$ fixed points over that
branch value. The coincidence divisor has degree twice the map
degree, by pulling back the diagonal on $\mathbb P^1\times
\mathbb P^1$. But $b-r\ge l-1$ and $2^{l-5}>l$ for $l\ge9$,
so (11) is strictly less than $2^{b-3}$. Thus $H$ cannot have
rational quotient, contrary to Theorem 7. $\square$

**Consequence for a missing root.** Take $K_0=P$ or even
$P_{\rm all}$ with arbitrary available real constants. Monic
factors of the rational input have algebraic coefficients, so
these two fields give the same factorization. If some root is
missing, some factor has degree at least nine by the octic
results [Lean], [Pptc/Octic/Main.lean](../../Pptc/Octic/Main.lean)
and [Pptc/TotallyReal/Main.lean](../../Pptc/TotallyReal/Main.lean).
Thus a change of plane model cannot supply an offset drawing
even after arbitrary preparation retaining a missing root.

Conversely, once all roots are available, the affine square
cover has a drawable model: take $s^2=V-\max\alpha_j$ and use
(1) on the remaining positive differences. For $C_f$ divide by
the coordinate at $\alpha_1=\min\alpha_j$ and take
$z=-1/(V-\alpha_1)$. The ratios squared are
$1+(\alpha_j-\alpha_1)z$ for $j\ne1$. Divide by the positive
leading coefficients and take the smallest resulting shift as
the origin, again giving (1).

This exclusion concerns **birational** models. It leaves higher
covers, isolated points and other sections of the form surface
open. Compare the direct-map obstruction in
[Offset Towers §7](Wall-Offset-Towers.md), which assumes a
retained alternating group. Here the image field calculation
and the orbit bound apply even after that group has dropped.

## 7. Coefficient-only control and proof checks [exact]

Run [WALL_double_offsets.py](scripts/WALL_double_offsets.py)
with Python 3.12, python-flint and SymPy. The
[record](scripts/WALL_double_offsets_out.json) gives the compact
input recipe and a digest of the primitive polynomial, the
recovered data, and the signed arcs. The largest integer
coefficient has 15,580 bits. The script produces the 513
coefficients in memory and passes only that polynomial to
the verification routine.

**Control definition.** Use the shifts $b_i=4^{4(i-1)}$ on
both sides for $k=4,m=2$. The weights are
$(256,1024,4096,16384)$ and $(16,64)$. Place the second curve by
$$
 U=64(Y-1),\qquad V=1+(X+Y-1)/2048 .
$$
For two terms the intercept equation before placement is
$(h^2-q_1-q_2)^2-4q_1q_2$ with
$q_j=c_j^2(1+t^2/b_j)$. Substitute $h=V-tU$ and take the
discriminant in $t$. The contact point produces a multiple
root since $dh/dt=-U$ along a sheet. The unique degree-eight
factor must be the second curve by §1. Use it in (2).

**Group and recovery.** The three squarefree factor patterns are
$$
 16183:(512),\qquad379:(1,511),\qquad941:(2,205,305).
$$
They give transitivity, double transitivity, and a transposition
by an odd power, proving $S_{512}$. At the first prime the
substitutions of degree 1024 give the five square roots in the
residue field. The evaluation matrix (3) has rank 495 in 496
columns. Removing all 14 columns containing the full product
leaves rank 482 in 482 columns. These ranks are exact lower
bounds also in characteristic zero: the characteristic-zero
roots exist by uniqueness of the lift in the simple norm,
reduce integrally at the inert prime, and their reductions
agree with the modular ones up to sign. The upper bound 495
comes from the displayed equation. In particular the full
character is forced even allowing arbitrary polynomial
multiples of the other characters in this space.

For this replay fix $|a_1|=256$ and the placement convention
$U=L(Y-1)$, $V=1+(X+Y-1)/d$. The kernel at the first pole
recovers the other signed weight ratios from (5). Evaluation
in 45 monomials gives a unique plane equation of degree at
most eight. Normalize $X^8$ to coefficient one. After the
possible reflection of $X$ its leading form is
$$
 \prod_{j=1}^2\left((X+Y)^2+b_j(Ld)^2Y^2\right)^2.
$$
Indeed each direction occurs twice at infinity by (1).
The $X^7$ coefficient is $8(d-1)$ by centering and central
symmetry. These read out $d,L^2$. Back in $(U,V)$, at a
direction $t^2=-b_j$ the two limiting intercepts are
$\pm c_{3-j}\sqrt{1-b_j/b_{3-j}}$ by (1). Thus the quadratic
coefficient polynomial $[U^6]F_{\rm orig}(U,tU+h)$ gives
$c_{3-j}^2$. To see the power six, the double direction
annuls powers eight and seven. The leading form has multiplicity
exactly two there, so the coefficient of $h^2$ at power six
is nonzero. Take short modular representatives as proposals,
then **rebuild the entire primitive norm over the integers**.
Equality proves the readout independently of the lift sizes.

As a second check, interpolate the four simple tangent
intercepts as a monic equation from discriminants at
$t=0,1,2,3,4$. The mean and the centered quadratic and constant
coefficients return $1+2048t$ and the unordered pair
$$
 c_j^2\left(2048^2t^2+(1+t)^2/(64^2 b_j)\right).
$$
The script compares with the exact forms from the recovered
placement. This tests the two-term inverse, not general
elimination in arbitrarily high degree.

**Real windows.** Take every pair of arcs in the record with
both slope signs on each side. Each parameter is the square
of its own slope. The knots are the shifts and the endpoint
$(4\sum a_i)^2$ using the weights on that side. Integer square-root
bounds verify opposite signs on the two faces for $Y-1$ with
margin $65/256$ and on the other two faces for $V-1$ with
margin $615489/2097152$. The first margin bounds $|U|/64$,
and the second bounds $|X+Y-1|/2048$, using
$|X|\le\sum |a_i|/b_i$ and $|Y|\le\sum |a_i|/\sqrt{b_i}$.
The inequalities on the faces are strict. Apply the
[Poincaré–Miranda theorem](https://www.mat.uc.pt/~sumtopo/slides/M_Dybowski.pdf#page=3)
to $Y-1-U/64$ and $V-1-(X+Y-1)/2048$ on each rectangle.
This gives $64\cdot8=512$ interior solutions in distinct pairs
of parameter windows.

These cannot repeat an $x$. Two different first lifts would
repeat a factor at that $x$ in the norm. Two different second
lifts at one first point would make the second plane point
singular by birationality of its normalization, again giving
a multiple zero. Both contradict squarefreeness. The ordinate
$Y$ generates the input field: it cannot be rational since
its pole degree is just 64, and a point stabilizer in
$S_{512}$ is maximal. Thus no two of these crossings share
a measured point. Express $x$ in its $Y$ power basis or use
the final guard circle of §1. These are certificates for the
algebra and isolation of drawings, with no execution of the
strokes in PowerPoint and no Lean formalization.

**Trace tests.** At $x=-25$ with shifts $9,16,25$ choose
$c=3$, unit visible weights and hidden radical magnitudes
$1,2,4$. The squared imaginary parts in §4 are $4,16,36,144$,
with four distinct squared moduli. For (8) with three hidden
terms of unit weight, let $p,q,r$ be the elementary symmetric
functions of their squares. The script verifies the sign product
$J_f=((U^2-p)^2-4q)^2-64rU^2$ and the identity
$$
 (Uz+e_3)^2-z(z+e_2)^2
 =-(z^3-pz^2+qz-r)+J_f/(64U^2),
 \quad e_2=(U^2-p)/2,\quad e_3=(e_2^2-q)/(2U).
$$
Taking $z=V-T$ gives (9) away from the denominators.

## 8. What remains

The size of a sign product is no longer the missing ingredient.
There is a concrete further test for a **higher cover** of
$C_f$. By Theorem 7 any proposed rational-base offset source
has a rational quotient by individually available sign changes.
Given a map from such a source to $C_f$, remove every deck
transformation that fixes the map. The resulting intermediate
source is still multiquadratic over the same line. If all
remaining transformations preserve the target subfield, they
would induce a group with rational quotient there (its invariant
field sits in the rational line field), contrary to (11).
Thus a surviving map must have a translate giving a **different
subfield** of the same index. Investigate such pairs of maps
from the explicit fields in Theorem 7, subject also to the
cover-degree bounds of [Offset Towers](Wall-Offset-Towers.md)
when $A_D$ remains. This concerns maps to the witness curve.
One can also seek individual arithmetic shifts or a curve on
the full form surface as in [Reciprocal Extensions §5](Wall-Reciprocal-Extensions.md).
