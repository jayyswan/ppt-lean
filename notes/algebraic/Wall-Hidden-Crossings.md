# Two matched classes and recovery of hidden crossings

2027-01-01 UTC · Codex (GPT-6) · Front 5 · Full $P$

**Summary.** Two pairs alone force degree at most eight. Two
larger classes do give a prescribed circle crossing (§3.3), with
the target still quintic over all the settings. Each block has
enough witnesses by itself, which limits the gain. A different
drawing gives all eleven earlier targets (§4). The two-pole
lemma (§5) recovers hidden settings from the coefficients of a
factor, including totally real $S_\ell$ examples in unbounded
prime degree (§6.1). See §7 for the scope and verification.
All paper claims are [proof-review].

## 1. Decision test

Can two matched classes make the actual ellipse in
[Matched Pair](Wall-Partner-Matched-Pair.md) pass through a prescribed
root? A successful test needs all the sign equations and an isolated
real readout. Start by imposing the mixed equation **before** the
radius, allowing other terms in the drawing. If the smallest two
blocks already force a degree covered by the toolkit, drop that
construction as a source of new roots. Test whether the obstruction
persists in a tower and specify which larger blocks escape it.

The alternative is to recover a drawable change of variable directly
from the supplied polynomial. Test this first on the *same* input as
[Matched Pair §5](Wall-Partner-Matched-Pair.md), checking every sign
and window. Then test the uniform claim that high degree and bounded
sparsity force the two poles of a hidden power or sine drawing to be
available by quadratic operations even when the supplied polynomial
has lost some factors. A second pair of poles would invalidate the
descent argument. Failure to recover the settings from coefficients
alone, or failure of the real readout, would invalidate the proposed
construction. Allow one hour of exact checks of the proofs. The
examples test the steps, with no claim of a first solution in a degree.

## 2. The mixed equation before the radius [proof-review]

Use a real setting field $K\subseteq P$, distinct $b_i>0$, nonzero
signed $h_i$, and $A,B>0$ in $K$. The centered ellipse has equation
$A x^2+B y^2=C$ with $C\in K$. At the intended slope take $X=t^2>0$,
$E=K(X)$ and $R_i=\sqrt{X+b_i}$. In the metric
$\operatorname{diag}(AX,B)$ the vectors are $h_i(1,-b_i)/R_i$.
Group them by $\lambda_i=[X+b_i]\in E^\times/E^{\times2}$, written
additively. If there are just two classes their vector sums must be
orthogonal. In fact, for **every** represented nonzero difference
$\xi$ the equation is
$$
 \sum_{\lambda_i+\lambda_j=\xi,\ i<j}
 h_i h_j(AX+B b_i b_j)/(R_iR_j)=0.                    \tag{1}
$$
The products belonging to distinct classes are in distinct character
spaces of the multiquadratic extension of $E$. This argument uses the
actual signs, including all correlations.

**Proposition.** Join the pairs in (1), discarding vertices of
degree zero. With $v$ vertices and $r$ connected components, one
edge is impossible and otherwise
$$
                   [K(X):K]\le v\,2^{v-r-2}.             \tag{2}
$$
This counts the signs of the shifts instead of independent signs for
all edges in [Matched Pair (6)](Wall-Partner-Matched-Pair.md).

*Proof.* Each component is complete bipartite between two labels
differing by $\xi$. For a variable $x$ put $Y_i=\sqrt{x+b_i}$.
The independent changes of sign on the $v$ vertices give $2^{v-r}$
edge sign patterns since the kernel consists of a common sign on
each component. Simultaneous negation of all edges is available by
flipping one side in each component. Keep the $M=2^{v-r-1}$ patterns
$\sigma$ positive on one fixed edge. Multiply the $M$ expressions
$$
  \sum_{ij\ {\rm edge}}\sigma_{ij}h_i h_j(Ax+B b_i b_j)
                              \prod_{\ell\ne i,j}Y_\ell .
$$
A vertex flip permutes the expressions up to a common sign. It
comes from the full product of the $Y_i$ and the possible change of
normalization at the fixed edge. For at least two edges $M$ is
even. The product is therefore a polynomial in $x$ over $K$ of
degree at most $vM/2$, counting $Y_i$ with degree $1/2$. It is
nonzero since distinct subsets of the $Y_i$ are independent over
$K(x)$ by the distinct simple zeros of $x+b_i$. At $X$ the all-plus
factor vanishes. A lone edge is impossible by positivity of
$AX+B b_i b_j$. This proves (2).

**Consequence for the proposed drawing.** Two pairs alone give
$v=4,r=1$ and degree at most **eight**, even before imposing the
radius. This holds with arbitrarily many extra terms if none supplies
a second component for that particular difference. More generally
if all classes have size at most two and some represented difference
comes from a unique unordered pair of classes, the bound is at most
eight. At each such step $X$ is already supplied by
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
($\texttt{root_Pconstructible_deg10_coeffs}$ [Lean]), then $t$,
all radicals and the point by square roots and arithmetic. Thus each
step of a tower of those cuts can be replaced over its actual setting
field. This says nothing against a tower of decic operations itself.

A $2+3$ block already gives bound 20. Repeated representations of
differences can also escape the obstruction. In particular, appending
unrelated shifts to the two pairs does not help, but arranging a
parallelogram of four labels may. The quadratic arithmetic of making
the pairs match in the first place is a separate requirement. No
general obstruction to several matched classes is claimed.

## 3. Making both classes work [proof-review]

There is a positive test between the four-term obstruction and
the pivot below. It tests whether class orthogonality, the correct
radius, the real signs and a readable point can be imposed together
**without putting the root in the setting field**. It does not test
whether quintics are in $P$, which is known.

**Theorem.** For an irreducible quintic over $\mathbb Q$ with at
least two real roots, prescribe any one of them, $\alpha$. There
are two classes of ten shifts each giving a transverse intersection
with the unit circle from which $\alpha$ is read by arithmetic.
The settings are in a real number field $K\subseteq P$ with
$[K:\mathbb Q]$ a power of two. In particular $[K(\alpha):K]=5$.
A power-of-two **degree** does not assert a tower of square roots.
This construction uses auxiliary octic equations.

By rational isolation and a rational affine change take $0<X<1$
at the target with some other real conjugate negative. This is
possible using either orientation. In the quintic algebra prescribe
$$
             g=\frac{1-X^2}{1+X^2},\qquad
             h=\frac{2X}{1+X^2}.
$$
For $t=\sqrt X$ the first block will give $(g,0)$ and the second
$(0,h)$. Both are nonzero, $g^2+h^2=1$, and $X=h/(1+g)$.
The two squared lengths vary with $X$. Neither block has squared
length in $K$ since a level equation has degree at most four.
All these operations on the formal generator take place modulo
the given quintic.

### 3.1. Producing the shifts

Here is a general device in degree $n\ge3$. Over a real number
field $k$ take a separable degree-$n$ generator $a$ and the curve
$$
                 [v^2]=[1+u a],\qquad [v]\in\mathbb P^{n-1}.
$$
This is the projective square curve used in
[Local Sections §10](Wall-Local-Sections.md). In split coordinates
it is the inverse image of a line by coordinatewise squaring.
The line meets the coordinate hyperplanes at distinct points.
The cover of the line is geometrically integral since the $n-1$
ratios to the first coordinate have private simple zeros.
It is smooth, including at the branch points where just one
coordinate vanishes and its square is a local parameter downstairs.
Equivalently the defining $n-2$ diagonal quadrics have full Jacobian
rank there. Its hyperplane degree is $2^{n-2}$ by complete
intersection, also seen by intersecting with a coordinate hyperplane.

On the real branch near $u=0,[v]=[1]$ choose any small positive
open interval. A hyperplane over $k$ cuts a point there of degree
**exactly** $2^{n-2}$ over $k$. Indeed the hyperplane incidence
variety is a projective bundle over the curve, hence integral, and
its map to the dual space is generically finite of that degree.
A real transverse hyperplane through an interior point gives
a nonempty real open set retaining a real point on the branch.
Delete the discriminant and use
[Hilbert irreducibility with weak approximation, Serre §§3.3–3.5](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
on the dual space over the **number field** $k$ to keep the fibre
irreducible. The bad set is thin by applying specialization to the
Galois closure. This use of approximation can be repeated over
successive number fields. For computation enumerate hyperplanes
and test the finite section by exact elimination, irreducibility
and real isolation. Recover the point via a separating linear
coordinate and linear algebra in its field.

In degree five the section has degree eight. Thus its real point
is available by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
[Lean]. Normalizing $v^2=\lambda(1+ua)$ near the mark makes
$\lambda>0$. Adjoin its real square root if needed. This gives
$\sqrt{1+ua}$ in the base-changed input algebra with the positive
choice at the prescribed slot. Take

* $a=1/X$, $b=u$ small, so $\sqrt{X+b}=t\sqrt{1+b/X}$,
* $a=X$, $b=1/u$ large, so $\sqrt{X+b}=\sqrt b\sqrt{1+X/b}$,
  adjoining $\sqrt b$ as needed.

At every stage the total setting degree remains a power of two.
The compositum with the input has degree five over the settings
by coprimality. $X$ cannot become a square there, since the
negative real conjugate persists over the real settings. These
are exactly two different classes, $[X]$ and $[1]$, even after
the last adjunction. The construction uses no ordered list of
the roots of the quintic. Near the mark one may orient $v$ by
normalizing its constant coefficient to one and testing positivity
on isolating intervals.

### 3.2. Real weights and the readout

After dividing the first coordinate by $t$, multiply the first
block by $t$ and leave the second unchanged. The columns for
the two systems over $K$ in the input algebra squared are now
$$
   \frac{(1,-b)}{\sqrt{1+b/X}},\qquad
   \frac{(1,-b)}{\sqrt{X+b}},
$$
respectively. Their desired sums are $(g,0)$ and $(0,h)$ **in
these coordinates too**. Each system is ten scalar equations.
As $b$ varies on either allowed interval the columns span the
whole space. Indeed after splitting, any linear functional
vanishing identically gives
$$
                \sum_i (c_i+d_i b)/\sqrt{X_i+b}=0
$$
with constant nonzero row scalings absorbed. Flipping individual
radicals over $\mathbb C(b)$ kills all coefficients separately.
The argument applies to the analytic branch on any subinterval.
Choose ten columns per block with invertible matrices and with
the two target expansions having no zero weights. For each
Cramer numerator, extend the nonzero target to a basis using
nine columns. Thus every required determinant is a nonzero
analytic function of the choices, and finitely many such open
dense conditions hold together.

One can also require nonzero derivative at the target. Append
to the first system the derivative of the original abscissa,
multiplied by $t$, namely $tb/(X+b)^{3/2}$ at the prescribed
slot. This function is independent of the ten rows by its
order at $b=-X$. The derivative for the solution of the first
system cannot be constant on the invertible choices. Otherwise
the augmented columns would give a fixed value on the target
for every basis. Fix a basis with nonzero target coefficients,
replace one column at a time and use Cramer's rule. On the open
set where the replacement has nonzero coefficient in that
direction the extra row would coincide with its linear
interpolant on the basis, a contradiction. Fix the second block
and avoid the one value cancelling its derivative. All choices
can be made by the dense sections of §3.1, or by enumeration
of finite lists with exact tests. No point of the input field
is a drawing parameter here except through its $K$-coordinates.

Use the guarded signed offset construction of
[Offset Audit §1](Wall-Offset-Audit.md) on a rational slope
window. The derivative of the sum is a nonzero multiple of
$(1,t)$ and $g+th>0$. The circle intersection is transverse.
Shrink the window to separate it, as certified by real algebraic
isolation, and read the two coordinates using
[Defs](../../Pptc/Defs.lean#L112). Invert the affine change after
forming $h/(1+g)$. In particular the unknown $t$ is never used
to position a crop boundary.

**Where it stops.** The actual signs work. The cost is the
hyperplane section of degree $2^{n-2}$. Already at six this
particular prescription costs 16, outside the general degree
bound. Even in degree five one block alone would supply enough
square witnesses for a linear readout. Thus manufacturing the
second class this way has not reduced the arithmetic cost.

### 3.3. A specified drawing without a Hilbert search

Here is an independent way to realize the two blocks, with explicit
rational data for all the auxiliary sections. It tests the whole
construction including the field of the settings. This time the
auxiliary degrees are at most **five**, and we keep the target
out of their compositum by a local argument. The global setting
degree need no longer be a power of two.

Prescribe the root $0<X<1$ of
$$
     F(X)=X(X^2-16)(X^2-64)-2=X^5-80X^3+1024X-2.
$$
It is Eisenstein at 2, with five real roots by the five windows
of radius one about $-8,-4,0,4,8$. For both $a=1/X$ and $a=X$
take eleven sections of the curve in §3.1. Use the basis
$1,a,\ldots,a^4$ and the hyperplanes
$$
  v_4+(5/8)w_j v_3=0,\qquad
  w_j=8^j(2/5)^{100},\qquad 0\le j\le 10.
$$
These are the moving hyperplanes of
[Partners §8.3](Wall-Rational-Kernels-Partners.md) with their
parameters chosen to be small at two places. Take the residual
point with $w_j/2<u<2w_j$ on the branch with all signs positive,
breaking any tie by least $u$. The respective shifts are $u$ and
$1/u$ as in §3.1. Here are the existence and field checks.

In the algebra write $v=(1+ua)^{1/2}$ by its series at zero.
The order of the hyperplane at the mark is exactly three for
$w=w_j\ne0$, since $v_3=u^3/16+O(u^4)$ and
$v_4=-5u^4/128+O(u^5)$. The section has length eight. After
removing the mark with its multiplicity the residual section
therefore has length five over $\mathbb Q$. It can be computed
by imposing the three quadratic coefficient equations for
$v^2$, the hyperplane, and removing the mark. Take the support
if necessary. As in §3.1, a separating linear coordinate and
linear algebra suffice. In particular, it is possible to choose
a real residual point by the general degree-five operation.

Multiplying the hyperplane by $-128/(5u^3)$ gives $u-w+E$.
The real column-sum norm of multiplication by $a$ is at most
$M=2048$ in either basis. For $a=1/X$ use
$a^5-512a^4+40a^2-1/2=0$. Each absolute binomial coefficient
is at most one, so on $0<u\le2w$,
$$
     |E|\le 26(M^5u^2+wM^4u)/(1-Mu)<w/4.
$$
Thus the indicated real branch meets the hyperplane in the
claimed interval. The intervals are disjoint. All five slots
have the positive square root there by the same convergence
bound. To select the branch by algebraic tests one can normalize
$v_0=1$, require every real evaluation positive, and use rational
isolation. This tests signs without supplying any unknown slot
as a setting.

Over $\mathbb Q_2$ the matrix norm for the maximum norm is
at most 2. The coefficients $\binom{1/2}{m}$ have 2-adic norm
at most $4^m$ by the central binomial formula. Thus each
coefficient of order $m$ of $v$ has norm at most $8^m$.
The two multipliers after removing $u^3$ are $-128/5$ and
$-16w$. On the closed ball $|u|_2\le |w|_2\le 2^{-100}$,
$u\mapsto w-E$ maps the ball to itself and has Lipschitz
constant at most $8^5|w|_2<1$. This follows termwise from
$|u^k-z^k|_2\le |w|_2^{k-1}|u-z|_2$. The fixed point is
nonzero and gives a $\mathbb Q_2$-point of the residual section.

Consequently **each** residual section has at most four other
geometric points on which the local Galois group can act. Over
$\mathbb Q_2$ the splitting field of their joint support has
degree dividing a power of $24$. The extra normalizations,
axis scalings and circle guard require at most square roots and
field operations. Thus in a common 2-adic embedding the local
setting field has degree prime to five. The Eisenstein target
retains degree five over that field by coprimality and hence
over the global settings. This last argument would fail if we
only knew that the individual real settings were different from
the target. A negative real conjugate persists, as required for
the two classes.

**Weights for these particular shifts.** In each block form
the $10\times11$ matrix of §3.2. For the large shifts rescale
the columns by $\sqrt{u}$, which gives
$(u,-1)/\sqrt{1+uX}$. Up to fixed row operations, in split
coordinates both matrices evaluate the functions
$$
      H_i(u)=\sqrt{1+u a_i},\qquad
      \partial_{a_i}H_i(u),\qquad 1\le i\le5 ,
$$
at the eleven distinct $u$ values in that block. For the small
shifts append the abscissa derivative row of §3.2. In the
target slot this function is $a u/(1+ua)^{3/2}$, equal to
$2a\partial_a H+4a^2\partial_a^2 H$.

Every ten original columns are independent, and the augmented
eleven are independent as well. To see this, group rows by
slot in order of parameter derivative, including the second
derivative within its slot. The Wronskian of any initial segment
is nonzero throughout the interval of these $u$ values. For
distinct parameters the $k$th $u$ derivative of $H_i$ is a
nonzero row factor depending on $k$ times
$H_i(u)\cdot(a_i/(1+u a_i))^k$.
The determinant is a Vandermonde times nonzero
factors. Coalescing the repeated parameters after dividing by
their mutual differences gives the parameter derivatives up to
factorials. The divided factors limit to $(1+u a_i)^{-2}\ne0$.
This proves the Wronskian claim. Successive division by the
first function and differentiation now prove the evaluation
claim by Rolle's theorem. Indeed for $j$ functions the shorter
Wronskian after this step is the former Wronskian divided by
the first function to power $j$, by the product rule. Thus a
nonzero combination of $j$ rows cannot have $j$ distinct zeros.

For each system set the last weight free and solve the first
ten by inversion. Use the original columns for the actual
weights. Every weight is a nonconstant affine function of the
free value by the ten-column minors. Choose the second block's
free value as the first integer in $0,\ldots,11$ giving no
zero weight. Choose the first block's as the first integer in
$0,\ldots,12$ also avoiding a zero total derivative. There is
at most one extra exclusion by augmented independence. The
derivative test can be performed in the formal algebra with
$t^2=X$, since $X$ is nonsquare. These instructions determine
the signed drawing by finite algebraic operations with no
unknown root as a parameter. Read the point as in §3.2.

This construction satisfies the constraints at all five conjugates.
The reason for retaining the degree-five test is the **joint local
control of all settings** and the actual sign test. It gives no
new general degree bound.

## 4. The earlier prescribed input, by a different crossing [proof-review]

For the exact test in [Matched Pair §5](Wall-Partner-Matched-Pair.md)
the previous signs all failed. The polynomial was fixed before
this pivot. Its center, read from its next-to-leading coefficient,
is 24. Write
$$
 f(T)=\prod_{j=1}^{11}(T-4j)-2,\qquad
 G(s)=\prod_{j=1}^5(s-16j^2).
$$
Then $f(24+u)=uG(u^2)-2$. Cross the actual graphs
$$
              y=G(s),\qquad y=2\epsilon s^{-1/2},
                    \qquad T=24+2/y .                       \tag{3}
$$
The input intervals $(4j-1,4j+1)$ have opposite endpoint signs
and each contains exactly one root. Take $\epsilon=-1$ through
$j=6$, and $+1$ thereafter. For $j=6$ shorten the interval to
$(23,24-10^{-12})$, which still has opposite signs. Subtract 24
and square the resulting endpoints, ordering them increasingly.
These are rational crop bounds with $s>0$. On each window the
branch is reversible via $u=\epsilon\sqrt{s}$. Even if the two
squared windows on opposite sides coincide, their signs separate
the answers. The centered degrees are $0,1,3,5,7,9,11$, and
$sG(s)^2-4$ has every degree from 0 through 11. Only a quintic
and a rational power are drawn. These are the existing graph
primitives in [Defs](../../Pptc/Defs.lean#L239). No new general
degree-eleven result follows.

## 5. Recovering missing coordinates from a large factor [proof-review]

Can a drawing be built even when neither its coordinate change
nor its entire equation is supplied? The following gives a
positive answer for two specific families of crossings. It
allows the putative parameters to start out **anywhere in
$\mathbb C$**. It also allows extraneous intersections.

**Two-pole lemma.** Let $f$ be a binary form of degree $n$ over
a real field $K\subseteq P$, and fix $b\ge0$, $D=n+b$. Suppose
in some independent complex linear coordinates $U,V$ one has
$$
             f h=\sum_{j\in S} c_j U^j V^{D-j},\qquad
       0,D\in S,\quad |S|\le s,\quad c_j\ne0,\quad \deg h=b.
                                                               \tag{4}
$$
If
$$
               n>2s b+(2s-1)(2s-2),                         \tag{5}
$$
the unordered pair of points $U=0,V=0$ is unique even allowing
different supports and cofactors of the indicated sizes. Its
binary quadratic is defined up to scale over $K$.

*Proof.* Compare two presentations with different pairs, multiplying
the first sum by $h'$ and the second by $h$. There is a linear
dependence of at most $2s$ terms of degree $n+2b$. Choose a term
on the first side whose pure monomial avoids the common point if
there is one. The endpoints in (4) guarantee such a term. Choose
a minimal dependent subset containing it, by minimally expressing
it in the other terms. Both sides separately are independent, so
the subset has a term on the other side. Its pure monomial and
the chosen one are coprime. Thus the gcd of the subset divides
$hh'$ and has degree at most $2b$.

After dividing by this gcd there are $r\le2s$ forms of common
degree $\ell\ge n$ with no common zero. Each has at most $b$
zeros counted with multiplicity outside the $q\le4$ marked
points (the two pairs). Move infinity off these points and take
the Wronskian of any $r-1$ of the dehomogenized forms. The choices
differ by nonzero scalars by minimal dependence. Its degree is at
most $(r-1)(\ell-r+2)$. Indeed pass to a basis with distinct
degrees, then count derivative orders. Its leading determinant is
a nonzero Vandermonde in those degrees in characteristic zero.
At each marked point omit a form nonvanishing there. The order of
the Wronskian is at least the sum of **all** the orders there
minus $(r-1)(r-2)/2$. Summing gives
$$
 r(\ell-b)\ \le\ (r-1)(\ell-r+2)+q(r-1)(r-2)/2,
 \qquad \ell\le rb+(r-1)(r-2).
$$
This contradicts (5). The argument includes a two-term dependence.
Finally every automorphism of $\mathbb C$ over $K$ must preserve
the pair. Normalizing one nonzero coefficient of $UV$ to one gives
coefficients in $K$ (the fixed field is $K$ in characteristic
zero, by extending embeddings using transcendence bases).

**Effective recovery.** For rational input enumerate projective
quadratics over $\mathbb Q$ with distinct roots and split each
over at most a quadratic extension. For each orientation and
allowed support, compute the kernel of the monomial columns
modulo $f$. One can work homogeneously by appending the columns
$f X^i Z^{b-i}$, $0\le i\le b$. Test that neither endpoint
coefficient vanishes identically on the kernel and avoid those
two hyperplanes. Zero interior coefficients simply shrink the
support. This search terminates on the promised inputs by the
lemma. Only exact linear algebra and quadratic settings are
needed. To decide absence too, in parallel check infeasibility
over $\mathbb C$ for all supports by polynomial elimination in
the coefficients of $U,V,c,h$ with an inverse variable for
$c_0 c_D\det(U,V)$. For an exact split or conjugate type test,
first recover any pair if it exists, then check its real type
and the required supports. Uniqueness makes that last check
decisive. Equivalently eliminate to the normalized coefficients
of $UV$, whose projection is empty or a singleton. For general
$K$ the assertion is field membership, with an algorithm when
the coefficient field supports the indicated exact operations.

### 5.1. Split poles

Suppose the pair is real and the support lies in
$\{a,a+r,\ldots,a+6r\}\cup\{c\}$, $r>0$ integral, $c$ outside
the progression. Take real linear forms and solve the real
linear system above. No root of $f$ is a pole. For $z=U/V$
divide by $V^D z^a$ to get $G(z^r)+d z^{c-a}=0$, $\deg G\le6$.
For $\epsilon=\pm1$ use $s=|z|^r>0$ and cross
$$
             y=G(\epsilon^r s),\qquad
             y=-d\epsilon^{c-a}s^{(c-a)/r}.
$$
Read $z=\epsilon s^{1/r}$ and undo the linear fractional
transformation. A missing exceptional term gives a horizontal
line. A power with a nonrational coefficient uses vertical
scaling of the unit power.

### 5.2. Conjugate poles and totally real inputs

Suppose the pair is nonreal, $D=2p$, and
$$
               S\subseteq\{0,p-q,p,p+q,2p\},\quad 0<q<p.
$$
Here (5) asks for $n>10b+72$. Write
$U=T-a-i d$, $V=T-a+i d$, $a,d\in P$, $d>0$. Conjugation
reverses this support. Real and imaginary parts of a solution
give real multiples of $f$ in the same span, at least one with
nonzero endpoints. Use the real linear system with conjugate
paired coefficients $c_{2p-j}=\overline{c_j}$. Complex numbers
here are just pairs of real coefficients. Dividing by $(UV)^p$
and writing $U/V=e^{i\theta}$ gives
$$
      c_p+2\Re(c_{2p}e^{ip\theta})+
                    2\Re(c_{p+q}e^{iq\theta})=0,\qquad
      T=a-d\cot(\theta/2).                                  \tag{6}
$$
Move the last harmonic and constant to the right. Each side is
one scaled and translated sine or a line. Amplitude and phase
use square roots and inverse trigonometric functions. Take
$0<\theta<2\pi$ for finite $T$. This is
[Front 5, Engine S and §1.2](ledger/FRONTS/engines-and-ppt-primitives.md),
using [the sine constructor](../../Pptc/Defs.lean#L270).

For either readout, isolate the prescribed finite root among
the distinct real roots of the recovered product and avoid poles.
For algebraic settings, refine ordinary algebraic isolating
intervals, checking the factor by gcd. Map the endpoints into
the graph parameter via the monotone inverse on that branch.
In (6) this uses an inverse trig function in $P$. This also
works at a common root of $h$ and $f$, since a singleton
intersection suffices. The cofactor adds no unsolved root to
the drawing parameters. The resulting statement is about $P$,
and about $P_{\rm Alg}$ for algebraic outputs.

## 6. A family with a missing factor in unbounded prime degree [proof-review]

For every prime $\ell>82$, take $p=(\ell+1)/2$, $q=p-1$,
$U=x-i\sqrt2$, $V=x+i\sqrt2$. Set
$$
 F(x)=\Re(U^{\ell+1}+U^\ell V)
           +\ell\,\Im(U^{\ell+1})/\sqrt2,\qquad f_0=F/x.
$$
This has integer coefficients. The real part is $2x\Re U^\ell$
and the imaginary part vanishes at zero. Modulo $\ell$ the
binomial coefficients give $F=2x^{\ell+1}$. The constant term
of $f_0$ is $\ell(\ell+1)\Im((-i\sqrt2)^\ell)/\sqrt2$,
divisible by $\ell$ exactly once. Thus $f_0$ is Eisenstein
at $\ell$. The normalized equation is
$$
       \cos p\theta+\cos q\theta+(\ell/\sqrt2)\sin p\theta=0 .
$$
The successive $2p$ sine extrema have alternating signs, also
across the end of the period. Hence all $2p$ roots are distinct
and real on the circle. Infinity is not one of them. Deleting
$x=0$ leaves $\ell$ real roots in one irreducible factor.
A rational projective substitution preserves irreducibility and
real projective roots. Thus this family tests (5) at $b=1$,
with coprime frequencies and no promise of a supplied chart.
It is a special family even though the degrees are unbounded.

**Exact test plan.** Take $\ell=83$, hide the equation by
$x=(2T-1)/(T-2)$ and pass only the coefficients of the
transformed degree-83 factor to the search. Use trial quadratics
and the real linear system in §5, trying every inner frequency.
Check the reconstructed cofactor, actual harmonic support and
inverse map. A failure to return the planted unordered pair or
a failure of divisibility would break the test. Also check (3)
on all eleven specified intervals and (2) by exact expansion
for a four-cycle. These are tests of the arguments in §§2,4–6.

**End-to-end check for §3.3.** Use an hour at most to enclose
the actual 22 shifts, solve both signed systems and evaluate the
unscaled crossing and its derivative. A missed coordinate, zero
weight or failed transversality would call for checking the
section choice, sign and normalization in the proof. Interval
overlap alone cannot prove equality. The exact identities and
the degree argument remain paper proofs.

### 6.1. Forcing the full symmetric group [proof-review]

To test whether the unbounded-degree recipe is relying on
special solvable groups, keep $U,V,p,q$ and take a prime
$r>2\ell$. Put $B=\ell(r+\ell-1)$ and $C=\ell(\ell+1)$.
Use instead
$$
 F_r=r\Re(U^{\ell+1}+U^\ell V)
       +\Im(B U^{\ell+1}+C U^\ell V)/\sqrt2,\qquad f_r=F_r/x .
$$
For each prime $\ell>82$ this gives infinitely many totally
real $S_\ell$ fields with mutually linearly disjoint splitting
fields, all read by §5.2 after any rational projective change.
Here is the proof.

The imaginary terms vanish at zero. The leading coefficient
of $f_r$ is $2r$, and $F_r\equiv2r x^{\ell+1}\pmod\ell$.
The constant coefficient of $f_r$ is
$$
 ((\ell+1)B-(\ell-1)C)\Im((-i\sqrt2)^\ell)/\sqrt2
       =\ell r(\ell+1)(-1)^{(\ell+1)/2}2^{(\ell-1)/2}.
$$
It has valuation exactly one at each of $\ell,r$. Thus
Eisenstein applies at $\ell$. All roots are real by the same
extrema argument, since $(B-C)/\sqrt2>2r$.

Reduce the **binary** form $F_r$ at $r$. In $z=U/V$ it is
proportional to
$$
     H=z^\ell(z+k)-(1+kz),\qquad k=(\ell+1)/(\ell-1).
$$
The point $z=-1$ has multiplicity exactly three, by direct
differentiation. There are no other multiple roots. Indeed
$z=0,-k,\infty$ are not roots, and modulo $H$ one has
$$
 z(z+k)H'\equiv
 (\ell(z+k)+z)(1+kz)-kz(z+k)=\ell k(z+1)^2 .
$$
Hence the reduction of $f_r$ has just one double point at
$x=0$, and all its remaining projective roots are simple.
Over a finite unramified extension of $\mathbb Q_r$ splitting
the residue points, Hensel lifting gives all the simple roots,
using the reciprocal chart at infinity. The remaining quadratic
at zero has unit leading coefficient and constant of valuation
one, since the other homogeneous linear factors are units at
zero. It is ramified by Eisenstein. Thus inertia contains a
transposition (compare the
[inertia argument in Conrad](https://kconrad.math.uconn.edu/blurbs/gradnumthy/galoisselmerpoly.pdf#page=2)).
A transitive group of prime degree contains an $\ell$-cycle by
Cauchy's theorem. Its translates of the transposition form a
connected graph, so the group is $S_\ell$. If $r$ is chosen
unramified in the compositum of the preceding splitting fields,
the intersection with that compositum is Galois and unramified
at $r$. The kernel on this intersection contains the transposition,
hence every transposition. The intersection is trivial. Repeat.

**Test of the proof.** For $\ell=83,r=167$ check the coefficient
valuations, the exceptional multiplicity and squarefreeness of
the remaining polynomial modulo $r$, including the point at
infinity. Run the same hidden recovery on this stronger family
to check that imposing inertia has preserved the drawing.
A failure would invalidate the corresponding step above.

## 7. Results and scope

* [Signed replay](scripts/WALL_two_class_circle.py) [interval].
  The choices in §3.3 take last weight 1 in each block. In
  increasing $j$ both sign lists are `-+-+-+-+-++`.
  For the series enclosure retain through order 55 and include
  both geometric tails before intersecting successive enclosures
  of $u=w-E$. The five real slots used for verification come
  from integer bisection. Outward dyadic arithmetic at 4096 bits
  certifies every weight sign and a positive derivative of the
  squared norm. The two residual intervals contain zero and
  lie inside $[-2^{-1852},2^{-1852}]$. Equality is by §3.
* The same verification gives a literal slope crop. Take
  $J$ by bisecting for the root of $F(t^2)$ in $(0,1)$
  to 1056 bits, so the interval is
  $[J,J+1]/2^{1056}$. For the unguarded sum $(x,y)$ both
  $x'$ and $x+ty$ are positive throughout it. With $R=2^{932}$
  the bound $(1+t^2)^{3/2}\sum_b |h_b| b/(t^2+b)^{3/2}<R$
  holds throughout. Crop the lower semicircle of radius $R$
  between the two abscissas $Rt/\sqrt{1+t^2}$ computed at
  these rational endpoints. All guarded partial sums have
  positive horizontal velocity. Remove the guard at the last
  step. Monotonicity of the squared norm certifies uniqueness
  on the resulting arc. This is an exact construction in the
  model, with no claim of usable slide precision.
* [Polynomial replay](scripts/WALL_hidden_crossings.py) [exact].
  The four-cycle product used in the test has degrees 0 through
  8. All eleven windows in §4 pass. In §6 all 84 coefficients
  of the transformed input are nonzero. From those alone the
  test recovers $a=1,d^2=1/2$, $p=42,q=41$ with support
  $0,1,83,84$ and extra factor proportional to $2T-1$.
  It verifies the full coefficient identity, samples the inverse
  formula by exact arithmetic and separates all 83 simple real
  roots from the extra root by disjoint sign brackets. For
  example the root in $(65/63,131/125)$ is read by (6) with
  the two transformed endpoints as crop boundaries.
  The same checks pass for §6.1 at $(\ell,r)=(83,167)$.
  The reduction has a double zero, a simple root at infinity
  and a squarefree remaining factor prime to $x$ [exact].
  To draw the specific crossing take the four printed weights
  $A_1,B_1,A_2,B_2$ in order. The two graphs are
  $y=A_1\cos(42\theta)+(B_1/\sqrt2)\sin(42\theta)$ and
  $y=-A_2\cos(41\theta)-(B_2/\sqrt2)\sin(41\theta)$.
  The answer is $1-\cot(\theta/2)/\sqrt2$.

**Decision [proof-review].** The attempt with two pairs is
**closed in the scope of §2**. The larger two-class drawing works
in §3. It still pays for enough independent shifts in each block.
Pause this particular interpolation as a route to the general
equality. A useful improvement would have to exploit the two
blocks **before** each one already spans all the data for its
own readout. The true mixed equations for such shorter blocks
are open beyond (2).

The pivot recovers a hidden crossing even with extra roots.
It cannot alone exhaust inputs in the range (5). For fixed $n$
and fixed $s$, (5) leaves finitely many $b$ and supports.
For each, the projective products (4) have dimension at most
$s+1$ (two poles and at most $s-1$ relative coefficients).
A nonzero product has finitely many projective factors of degree
$n$. Thus for $n>s+1$ these inputs lie in a proper algebraic
subset of the projective coefficient space. This count covers
only the indicated linear fractional changes and bounded excess.
It says nothing about changing the input generator by arbitrary
field operations or about several successive drawings. The result
does not settle $P_{\rm Alg}=\mathbb R_{\rm alg}$.
