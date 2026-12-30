# A polynomial change of generator into an offset equation

2026-12-29 UTC · Codex · full $P$ · Fronts 4–5

## 0. Uniform test before computing

Given a monic separable polynomial $f$ of degree $n$ with roots
$x_i$, try a **direct** change of generator
\[
             y_i=h(x_i),\qquad \deg h\le d .
\]
The ordered $y_i$ must belong to a fixed affine-invariant family
$Y$ of dimension $r$ from [Projective offsets](Wall-Projective-Offsets.md).
Require a real affine coordinate, positive settings, and a way
back to the original root in the quotient algebra. Compare the
inverse sine construction of [Rational generators §3](Wall-Rational-Generators.md).

Test the last nondominant degree $d=n-r$. Does the input alone
recover $h$ up to affine postcomposition on a locus of codimension
**one** in the full coefficient space? At a smooth input the
conormal polynomial should contain $h'$ as a factor. A second
presentation must share all but at most $r-2$ critical points.
Try varying the common factor with the output configuration
fixed. If the two outputs vary in too few directions, that
will force uniqueness. A rank drop or an extra generic
presentation would defeat rational reconstruction.

For arbitrary input try adding one coefficient to $h$. Determine
whether this really suffices for a simple real solution after
an available preliminary change. Separate the field of that
coefficient from the other settings. A proof that leaves the
coefficient unavailable must identify the exact remaining equation.
An unbounded arbitrary field search is not a construction.

Within one hour of compute, check the tangent ranks, the
common-factor variation, and retrieval of the derivative and
the original generator on a dense input with the change withheld.
Use exact algebra including an incorrect candidate and verify
the actual endpoint support. A successful control tests the
proof chain only. Do not sweep fields or degrees.

**Second test.** In the arbitrary-input case replace the
polynomial by $A(X)/B(X)$ with rational $B$ chosen first.
The top interpolation constraint now ranges over every row
annihilating constants, after extending scalars. Use a fixed
rational line of offset weights. Seek a simple real solution
in just the line parameter, with one matching and no need to
solve a second equation to identify the matched slots. Test
the descent to coefficients via a finite-field replay starting
only with a dense input and the pencil. For the polynomial
hypersurface use the same pencil up to affine change, with
$r=3$ and $d=n-3$. In the replay use one good factor of the
previous degree-192 control admitting an invertible Dickson
polynomial of degree $d$. Verify the top two interpolation
conditions, derive the conormal, and test incorrect matches.
These are checks of the uniform argument. No irreducibility
inference about rational input will be made from the replay.

## 1. What can be done before the drawing [proof-review]

The three results have different quantifiers.

* **One equation on the input.** In every degree $n\ge118$,
  the full offset factor families of [Projective offsets
  §6](Wall-Projective-Offsets.md) expand from dimension $3k-1$
  to dimension **$n-1$** by a polynomial change of generator.
  The change is rationally recoverable from a general member
  of this hypersurface. There need be no prior information about
  the change, the tangent space or the missing complementary
  factor. The degree-$k$ centre step and real tests of that
  construction still apply. The hypersurface has real open
  parts with all roots real. This is a relative generic result.
  It does not show that rational points are dense there.
* **One equation for a setting, for every input.** For any monic
  separable $f$ of degree $n\ge 11$ over a real field $F$ with
  at least one real root, there is a coefficient-only reduction
  to a single variable $T$ on a rational pencil of offsets.
  The centres, heights, and all affine functions of $T$ giving
  the weights can be fixed over $\mathbb Q$ before seeing the
  coefficients of $f$, for a given $n$. One can use
  $k=1+\lceil\log_2 n\rceil$ metrics. A **single pole** with
  denominator $X-u$, $u\in\mathbb Q$, selected after seeing $f$
  gives a univariate equation over $F$ with a **simple real
  solution**. At that
  solution the change of generator and its inverse are rational
  over $F(T)$, with no new centre equation. The same weight works
  for all real roots. The equation for $T$ can be very large.
  There is no proof that such a $T$ always lies in $P$.
* **A known forward transformation.** For the full product and
  a prescribed nonconstant rational function of the slopes,
  §7 recovers one missing squared weight generically. In a
  rational replay the two highest coefficients below the
  leading term suffice to recover the weight, after which
  every coefficient and all 192 signed readings are checked.

The second result uses a fixed pencil and a moving linear
functional. Compare [Sextic offset inverse §7](../beyond-octics/Sextic-offset-inverse.md),
which varies a list of shapes and solves for their unordered
field. Here the auxiliary parameter is itself a drawing setting.
No use is made of a primitive element for that earlier auxiliary
field. §5 identifies a class of choices for which **two**
linear conditions recover the setting directly.

## 2. Why the change of generator is unique [proof-review]

This part applies beyond offsets. Work first over algebraically
closed constants of characteristic zero. Let $Y$ be a family
of ordered distinct $n$-tuples, locally closed, irreducible
and stable under common affine changes with nonzero slope.
Write $r=\dim Y\ge2$. It is enough that the possible ordered
families are a finite union of such varieties of dimension $r$.
For permutation-invariant assertions include all their translates
under the symmetric group. For the argument take
\[
                     n\ge4r-3,\qquad d=n-r .
\]
Consider all tuples $x$ satisfying
\[
               (h(x_i))_{1\le i\le n}=y\in Y,\qquad \deg h=d.      \tag{1}
\]

**Theorem A.** The image in $x$ is dense in a hypersurface.
On a dense open of each image component, all changes (1) of
degree at most $d$ agree up to affine postcomposition. With
monic $h$ and $h(0)=0$ they agree exactly. Increasing the degree
by one makes the map dominant and generically finite after
this normalization.

### 2.1 Rank and irreducibility

Fix $y$ and choose a general degree-$d$ polynomial $h$. Each
$x_i$ is independently one of the $d$ simple preimages of $y_i$.
The incidence over the good open in $(y,h)$ is irreducible.
Indeed the subfamily $h=X^d+c$ has independent cyclic actions
on the choices as $c$ loops about the distinct $y_i$. This
transitive action inside the finite étale cover suffices, just
as for [Rational generators §2](Wall-Rational-Generators.md).
One may work over the complex numbers and then descend. On
the full incidence with $h$ of exact degree, the preimage
equations made monic are finite free over the base, so no
extra component is confined to bad preimages.

Write $V=T_yY$, $E_j=\langle 1,x,\ldots,x^j\rangle$ using
slotwise operations. Both $1,y$ belong to $V$. The tangent
image in the $x$-slots is
\[
               U=(E_d+V)/h'(x),                                 \tag{2}
\]
where division is componentwise. In fact one can vary the
coefficients of $h$ and the point $y$ independently, then solve
the differentiated equations. The dimension is generically
$r+d-1$. For the lower bound take a basis of $V$ and append
$x,\ldots,x^{d-1}$. Reserve $r$ rows giving a nonsingular
minor of $V$. In each of $d-1$ further rows the differences
between the $d$ possible evaluation rows span the last $d-1$
coordinates by Vandermonde. By multilinearity some actual
choice of rows gives a nonzero determinant. Irreducibility
makes this generic. The upper bound follows from $1,y$ in
the overlap. This works unchanged for $d+1$ in place of $d$,
when the rank is $n$.

The affine postcomposition action uses two parameters, freely
on distinct tuples. Fixing leading coefficient one and constant
zero therefore makes the projection generically finite in
both cases. Lower degrees at most $d-1$ have image dimension
at most $n-2$. Proper exceptional loci such as critical
preimages and singular points of $Y$ also have smaller images
after normalization. Thus two presentations at a general
point can both be taken in the good open. They see the same
hyperplane $U$, by smoothness there.

### 2.2 The derivative forced by the input normal

Put $f(X)=\prod_i(X-x_i)$. Every covector on the slots can
be written uniquely as
\[
                v\longmapsto\sum_i C(x_i)v_i/f'(x_i),
                   \quad\deg C<n.
\]
Choose a nonzero normal to $U$. Orthogonality to $E_d/h'(x)$
in (2) gives
\[
                  C=h'S,\qquad \deg S\le n-d-2=r-2.              \tag{3}
\]
Indeed the orthogonal space to $E_d$ for the weighted pairing
has this degree bound by polynomial interpolation and dimension.
The product in (3) has degree at most $n-3$, so the congruence
modulo $f$ is an identity. In particular (3) holds without any
assumption on the distinctness of the critical points.

Let $g$ be another presentation, $z_i=g(x_i)$. Since $g'$ also
divides $C$, write
\[
            h'=D V_0,\qquad g'=D W_0,\qquad
             \deg V_0=\deg W_0=e\le r-2 ,
\]
with the two remaining factors coprime. Normalize $g$ to
have the same leading coefficient as $h$ and zero constant.
Use monic $V_0,W_0$, so $D$ carries the leading coefficient.

### 2.3 Moving the common factor

Suppose $e>0$. Work on a component parametrizing both
presentations over generic $(y,h,x)$. With the above normalization
the second choice is algebraic over the first by generic finiteness.
In characteristic zero infinitesimal variations of the first
lift at the generic point. Equivalently use derivations on the
function field and their unique extensions to finite separable
fields. Hold $y$ fixed, and vary all $d+1$ coefficients of
the **unnormalized** $h$. Holding its constant and the coefficients
of the two monic factors $V_0,W_0$ fixed to first order costs
at most $1+2e$ conditions. This leaves at least $d-2e$
independent variations $L=\dot D$. Independence follows since
$\dot h(0)=0$ and $\dot h'=L V_0$.

Write $I$ for polynomial antidifferentiation with zero constant.
The change in the second output satisfies
\[
          V_0(x)\dot z=
          \big[V_0 I(L W_0)-W_0 I(L V_0)\big]\!(x).              \tag{4}
\]
This follows from $\dot x=-\dot h(x)/h'(x)$. The polynomial
on the right has degree at most $d+e\le n-2$. If its evaluations
vanish, it is identically zero. Differentiating
$I(LW_0)=(W_0/V_0) I(LV_0)$ then gives
$(W_0/V_0)' I(LV_0)=0$. The ratio is nonconstant, forcing
$L=0$. Thus the variations inject into the tangent space of
the second target family, which has dimension $r$. But
\[
                   d-2e\ge n-3r+4>r .
\]
This contradiction gives $e=0$ and proves the theorem.

### 2.4 Descent and computation

Pass to monic inputs by quotienting the ordering of their simple
roots. The finite permutation quotient preserves dimension.
For data defined over $F$, the unique normalized $h$ is fixed
by Galois since the test includes every ordering. It is over $F$.
One coefficient-only procedure computes the characteristic
polynomial of $h(X)$ modulo $f$ and asks for membership in the
unordered target locus. Use the good open, or eliminate from
the presentation including a variable for the inverse of the
product of excluded factors. With the two normalizations on $h$,
the generic answer is one point. Elimination and squarefree
parts give linear polynomials for the coefficients. Equivalently
compute the hypersurface ideal once and use its gradient, (3)
and verification of possible factors. The gradient formula is
explained in §3. There is no running-time claim.

## 3. The offset hypersurface [proof-review]

For the first application choose the smallest $k\ge6$ with
$N=k2^{k-1}\ge n$. For $n\ge118$ this gives
$7\binom k2+2k+1\le n$ by [Projective offsets §6](Wall-Projective-Offsets.md).
Let $Y$ be the ordered factor locus from that result, restricted
to its good open. Its dimension is $r=3k-1$ and $n\ge4r-3$.
It is stable under $y\mapsto u y+v$ since this sends the centres
to $u p_i+v$ and the squared heights to $u^2 b_i$, leaving the
normalized squared weights alone. Reordering has no effect
on the test. Theorem A therefore recovers a polynomial $h$
of degree $n-3k+1$ on a hypersurface of monic inputs.

For instance in degree 192 the original coefficient locus
has dimension 17. With degree-175 changes the new locus has
dimension 191. The 172-slot control of §6 uses a smaller target
family, a pencil with its affine changes, and hence a different
degree for $h$.

Here are explicit steps for an input in $F[X]$, $F\subseteq P$.

1. In $K=F[X]/f$ form the characteristic polynomial of multiplication
   by $h(X)$ for an unknown normalized $h$. Test divisibility of
   the offset product by this characteristic polynomial on the
   good open. Eliminate as in §2.4. Alternatively, if $\Phi$ is
   a reduced implicit hypersurface equation in the monic coefficients
   $f_j$, put
   \[
        C_0(t)=-\sum_{j=0}^{n-1}\Phi_{f_j}
                 [X^j]\frac{f(X)-f(t)}{X-t}\pmod {f(t)} .
   \]
   **Convention.** This formula gives the ordinary slot derivatives
   of $\Phi$ at $t=x_i$, because moving slot $i$ changes $f$
   by $-f(X)/(X-x_i)$. Multiply this polynomial by $f'(t)$
   modulo $f(t)$ to get the weighted $C$ of (3). Factor the
   latter polynomial over the data field where such arithmetic
   is effective. Test degree-$(d-1)$ divisors by integration and
   normalization. Every proposed $h$ must pass the original test.
2. Write $g$ for the characteristic polynomial at the recovered
   $h$. Require distinct images. Compute $b$ of degree $<n$ with
   $b(h(X))=X\bmod f$ by change of basis. Recover the centres
   and the two interpolants of [Projective offsets §4](Wall-Projective-Offsets.md)
   from $g$. Require real available centres and positive heights
   and squared weights. The centre step is automatic through
   $k=10$ by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
   [Lean]. Above ten it must be accounted for separately.
3. The signed offsets and the two isolated intersections in
   [Projective offsets §2](Wall-Projective-Offsets.md) give
   every real root of $g$. Apply $b$ to read the corresponding
   input root. The characteristic polynomial need have no
   missing terms. This is a divisibility certificate for the
   offset drawing, with no high-degree polynomial graph assumed.

All choices made by algebraic elimination are coefficient
operations. At arbitrary real constants the assertion is one
of field membership. Effective search claims in this note
use number fields or explicitly effective ordered fields.
At an exceptional input any independently certified $h$ and
settings still work. For real nonemptiness take a general
totally real offset product as in [Projective offsets §5](Wall-Projective-Offsets.md).
Choose a real degree-$d$ polynomial close to the identity on
a compact interval containing its roots. Simple real preimages
persist and this real open meets the generic locus. No assertion
of rationality follows from this last argument.

## 4. One rational pencil for every input of a given degree [proof-review]

Now set $k=1+\lceil\log_2 n\rceil$ for $n\ge11$.
Here $k\ge5$ and $N=k2^{k-1}\ge k n$. Fix the following
notation for [the homogeneous product](Wall-Projective-Offsets.md).
\[
    Q_j=(Y-p_j)^2+b_j,\qquad
    H=\sum_{j=1}^k a_j\frac{Y-p_j}{\sqrt{Q_j}},\qquad
    a_j=u_j+T v_j .
\]
Use the cleared half product $F_T(Y)$, monic on the good open
after normalization. All $p_j,b_j,u_j,v_j$ will be rational,
with $b_j>0$. The parameter is an ordinary real line coordinate.
We need three properties of the pencil.

1. There is an open real interval $I$ of parameters with at least
   $n$ real roots and at least $\lfloor n/2\rfloor$ nonreal
   conjugate pairs, all roots simple.
2. The curve of choices of $n$ distinct ordered slots above $T$
   is geometrically irreducible. Its map to configurations up
   to affine change,
   \[
                  (T,y_1,\ldots,y_n)\longmapsto
                    [y\bmod\langle{\bf1}\rangle]\in\mathbb P^{n-2},
                                                                  \tag{5}
   \]
   is birational onto its image. In particular its derivative
   is nonzero on a dense open.
3. At a general fixed $T$ no two injections give the same
   projective point in (5).

### 4.1 A simultaneous real and complex supply

Start with $a_1=1$ and the remaining weights very small.
At zero remaining weights the cleared polynomial is proportional to
\[
            (Y-p_1)^{2^{k-1}}\prod_{j>1}Q_j^{2^{k-2}} .
\]
Near $p_1$ the $2^{k-1}$ signed equations each have one simple
real root by the implicit function theorem. For distinct centres
general small weights separate them already to first order.
The other roots remain near the nonreal zeros of the $Q_j$.
The generic simplicity result of [Projective offsets §5](Wall-Projective-Offsets.md)
uses only the hyperplane section argument there, valid for
$k\ge5$ as well. Thus a real open of parameters gives property 1.
The rational lines below can be chosen through this open.

### 4.2 Separating the marked slots

Fix general metrics in this open and first vary all projective
weights in $\mathbb P^m$, $m=k-1$. The geometric group is $S_N$
by [Projective offsets §5](Wall-Projective-Offsets.md) using
[Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=1).
The ordered injection cover of the good weight open is therefore
geometrically irreducible.

At the same weights two different ordered injections cannot
be generically affinely equivalent. Otherwise all triples in the
two lists have equal affine ratios. Each cross-multiplied equality
involves at most six distinct slots, with degree at most two in
each. By $S_N$ it holds on all replacements respecting equality
of indices. Vary one of those indices over the unused slots,
then the next, to deduce a polynomial identity in independent
variables. This uses $N>8$. The ratio
$(y_3-y_1)/(y_2-y_1)$ depends on all three variables and its six
permutations are distinct rational functions. Hence each triple
agrees term by term, proving property 3.

We claim that (5) with the whole weight space in place of the
line has generically finite fibres. For the full $N$ slots the
infinitesimal weight changes modulo common scale, together with
the two affine changes of output, have rank $k+1$. To see this,
write $r_j=Y-p_j$ and use the killing signs in
$z_j=Q_j^{-3/2}$. Multiplication of the rows by the nonzero
derivative $H'$ reduces a dependence to
\[
        \sum_j [c_j r_j Q_j+(\alpha+\beta Y)a_j b_j]z_j=0 .
                                                                  \tag{6}
\]
The only relations with cubic multipliers are constant multiples
of $H$. Here is the short version of the linear argument in
[Projective offsets §3](Wall-Projective-Offsets.md), including
the case $k=5$. On the full radical cover divide (6) by $H$.
Both lifts of each zero cancel. The quotient is bounded at
infinity and even for simultaneous reversal. Its projection to
a sign character on $s\ge4$ indices has no pole at a branch of
index $i$. With local parameter $\sqrt{Q_i}$ the worst order
starts at $-2$ and requires at least $s-1$ other signs from
the expansion of $1/H$. Terms omitting $i$ are already regular.
Thus these projections are globally regular and zero. For the
remaining size-two characters, multiplication by $H$ into
size three is injective by the inclusion matrix argument there
since $k>4$. The quotient is therefore rational in $Y$ and
constant by coprimality of the cubics. Comparing cubic and
linear terms gives $c_j$ proportional to $a_j$ and
$\alpha=\beta=0$. This proves the rank claim. By the symmetric
action, every set of at least $k+1$ rows retains this rank
generically. Removing the two affine directions proves the claim.

Shrink the injection cover to the open where the fibres are
finite. The pairs of configurations mapping to the same point
of (5) have dimension at most $m$. Those over two **different**
weights determine lines joining those weights. Since the space
of lines has dimension $2m-2>m$, a general line avoids them.
Pairs over equal weights have already been handled. Loci
discarded by shrinking cannot contain the generic point above
a general line, since the original projection to weights is finite.

Finally, section the full ordered-root cover by general hyperplanes
in the weight space down to a line. Geometric irreducibility
persists by [Poonen–Slavov, Theorem 1.5](https://arxiv.org/pdf/2001.08672#page=2).
At each step this is a finite étale map onto an open of the
current projective space, with zero-dimensional nonempty
fibres and source of dimension at least two before cutting.
Consequently the group over the line remains $S_N$ on the roots,
and the injection cover, a quotient of the full ordering, remains
geometrically irreducible. This gives property 2 in characteristic
zero. All open choices
can be made over the rationals while meeting the real open
from §4.1. We can shrink $I$ away from the finite exceptional
set. For the simple real solution below, it suffices to have
the local derivative and property 3. Irreducibility and
birationality give the stronger arithmetic assertion of §5.3.

**Additional check for the single pole.** On the same modular
input take a different good weight, so no matching there passes
the polynomial test. Test whether a ratio of the two top
interpolation coefficients singles out exactly one embedding
and has nonzero derivative. A multiple match, a critical value,
or a bad inverse disables that reading. This is a check of
§5.1 below in the same compute box.

## 5. The one-pole transformation of an arbitrary input [proof-review]

**Theorem B.** Take the rational pencil of §4. Let $x_i$ be
the distinct roots of the prescribed monic $f$ of degree $n$.
Over the ordered input, for each injection $\sigma$ from the
input slots into the $N$ roots of $F_T$ put
\[
     M_j(\sigma,T)=
          \sum_{i=1}^n\frac{x_i^j y_{\sigma(i)}(T)}{f'(x_i)} ,
                    \qquad j=0,1 .
\]
There is an open real interval of values $u$, with finitely
many exceptions allowed, such that a simple real root $T$ of
\[
      R_f(T,u)=\prod_{\sigma}\big(M_1(\sigma,T)-u M_0(\sigma,T)\big)
                                                                    \tag{7}
\]
on the good open of §4 supplies
\[
       y=\frac{A(x)}{x-u}\pmod f,\qquad \deg A\le n-2,\qquad
       \chi_y\mid F_T,\qquad x=b(y)\pmod f .                       \tag{8}
\]
Here $u$ can be rational, $A,b$ are over $F(T)$ and $\chi_y$ is
separable of degree $n$. The expression (7) is in $F(T)[u]$ by
separate symmetry in both root sets. Clear the denominators,
remove factors independent of $u$ and exclude their zeros and
the bad fibres. This gives a univariate polynomial after choosing
$u$ without any need to compute an input root. The notation
$F_T$ denotes the offset product, as distinct from the field
$F(T)$.

### 5.1 Why moving one pole suffices

Fix the given $x_i$ as constants, even if they have special
relations. The $S_N$ action over the geometric parameter line
fixes them. The function $M_0$ is not identically zero on
any branch. Indeed exchanging one selected slot and an unused
one would subtract two distinct roots multiplied by a nonzero
constant. For the same reason
\[
                     U_\sigma(T)=M_1/M_0
\]
cannot be constant. A constant $c$ would require every
$(x_i-c)/f'(x_i)$ to vanish.

Furthermore the functions $U_\sigma$ are pairwise distinct.
The equality of two of them after cross multiplication involves
at most $2n$ slots and degree at most two in each slot. The
replacement argument of §4.2 applies since $N\ge5n$. So it
would be an identity in independent variables. Each pair of
linear forms defining a ratio is coprime by distinctness of
the $x_i$. Equal ratios make the two pairs proportional,
requiring the same support. At each slot the coefficient ratio
is its assigned $x_i$, which determines the injection. This
also explains why one row with repeated coefficients alone
could fail to distinguish the matching.

Choose any subinterval of $I$ on which the pencil roots can
be labelled analytically. Match real input slots with distinct
real roots and each conjugate pair with a distinct conjugate
pair. Then $U_\sigma(T)$ is real on that interval wherever
defined. It is nonconstant. Avoid the finitely many zeros of
$M_0$, coincidences of different ratios, critical points and
bad fibres. On a smaller interval the ratio has a real inverse
with nonzero derivative. Its range contains an interval of
rational choices for $u$, in the sense that one may take any
rational number in that interval avoiding $f(u)=0$ and finitely
many exclusions. Exactly one factor of (7) vanishes at the
resulting $T$, and that factor has nonzero derivative there.
The proof supplies real existence for **the original input**.
There is no preliminary approximation of its roots by a new
generator.

### 5.2 From the scalar to the drawing

For a fixed matching, interpolate $A$ at the points $x_i$
with values $(x_i-u)y_{\sigma(i)}$. Its coefficient of $X^{n-1}$
is exactly $M_1-uM_0$. This proves the degree assertion.
Uniqueness of the matching at the selected $T$ implies descent
of $A$ to $F(T)$. There is also an explicit extraction avoiding
any matching search. For $0\le j<n$ perturb each factor of
(7) by $Z$ times the coefficient $A_{\sigma,j}$ of its
interpolant of degree $<n$. Denote the resulting product by
$R_j(T,u,Z)$. Form $R_*(T,u,Z)$ with $Z$ alone added to every
factor. Use the original products before clearing denominators.
By separate symmetry these are computable over the data. At
the selected point
\[
           A_j=
             \frac{\partial_Z R_j(T,u,0)}{\partial_Z R_*(T,u,0)} .
                                                                    \tag{9}
\]
The denominator is the product of all nonvanishing factors.
Thus the matched generator is recovered by rational operations.
A practical alternative for a proposed algebraic $T$ is to
factor $F_T$ over the presented input field and test its linear
factors by (8). For a reducible $f$ work in its separate factors
and require the full characteristic polynomial to be squarefree.

Compute the inverse $b$ by linear algebra as in §3. For
$F\subseteq P$ and an available real $T$ as above, all settings
are available. At a real root of $\chi_y$ exactly one opposite
pair of sign tuples kills the first coordinate of the homogeneous
offset. Use the lower circle with guard $G$, pullbacks with rows
$(1,0),(p_j,\sqrt{b_j})$, signed offsets $-\epsilon_j a_j$,
then the signed offset $+G$, the vertical axis and the guard
circle as in [Projective offsets §2](Wall-Projective-Offsets.md)
and [the constructors](../../Pptc/Defs.lean). Evaluate $b$ on
the recovered slopes. All of this works for all real input
slots simultaneously in the sense of using the same settings,
with separate signs and crops for each reading. Nonreal input
slots cannot yield a real slope because $b$ has real coefficients.

The real existence argument need not be implemented using unknown
slots. For effective algebraic coefficients, enumerate rational
$u$ avoiding the excluded values, form (7), and test for a
simple real solution in the good open by algebraic isolation.
Check (8) directly. This is a finite search for an **equation
and isolator**. An isolator is not a PowerPoint acquisition.
For a proposed setting outside this open, direct verification
of (8) and the signed drawing still suffices.

**Two rows instead.** For the polynomial change of degree
$n-3$ on this fixed pencil, both $M_0=M_1=0$ are necessary
and sufficient before affine normalization. Indeed the first
two coefficients of the Lagrange interpolant of $y$ are
$M_0,M_1+f_{n-1}M_0$. On the good open take the common zeros
of the coefficients of (7) as a polynomial in $u$, before
removing content. A product of linear polynomials in $u$
vanishes identically exactly when one factor does. This tests
the **same** matching in both rows. By §4 the affine-saturated
target of the pencil has dimension three, with a unique
generic parameter for each configuration up to affine change.
Theorem A with $r=3$ gives a rationally recovered $T$ and
normalized $h$ on a hypersurface for every $n\ge11$. The
actual affine calibration follows from the unique injection
up to the specified ordering, or by interpolation. No centre
equation is needed on this branch.

### 5.3 The auxiliary can be independent of the input

Over a number field $F$ let $M/F$ be any given finite Galois
extension, including the splitting field of $f$ if desired.
There are rational $u$ for which the real solution of Theorem B
generates an extension of $F$ linearly disjoint from $M$.
With a polynomial denominator of degree at most $n-2$ instead,
one may even require the **normal closure** of the setting to
be disjoint from $M$ and have full symmetric group.

**One pole.** Over algebraically closed constants, let $C$ be
the smooth completion of the ordered injection cover on the
weight line. Its degree above $T$ is
$m_0=(N)_n=N(N-1)\cdots(N-n+1)$. The different values of
$U=M_1/M_0$ above the same generic $T$ prove
$\overline F(C)=\overline F(T,U)$. Over $F$ use the twist
matching the input slots, equivalently the plane curve defined
by the primitive part of (7). Indeed the roots over
$\overline F(T)$ are pairwise distinct and transitive, so this
plane equation is absolutely irreducible. Over $F(U)$ it is
therefore irreducible even after extension of constants. The
degree in $T$ is the degree of the function $U$ on the curve.
It can differ from $m_0$.

For rational specialization use
[Serre, Topics in Galois Theory §§3.3–3.5](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=42)
with the real interval of §5.1. One may insist on parameters
in $\mathbb Q$ even when $F$ is larger. Treat the function field
with $M$ adjoined as a finite separable extension of $\mathbb Q(U)$
and preserve its whole degree by Hilbert irreducibility.
Avoid the finitely many poles, exceptional specializations and
values where the chosen plane equation ceases to give that field.
The polynomial then stays irreducible over $M$. Hence the
specialized setting field itself is linearly disjoint from $M$.
This argument alone does not give disjoint normal closures.

**Moving the whole row.** For $B\in F[X]_{\le n-2}$ replace
the factors of (7) by
\[
                 \sum_i \frac{B(x_i)}{f'(x_i)}\, y_{\sigma(i)} .
                                                                    \tag{10}
\]
After extension to algebraically closed constants the possible
rows are exactly all linear forms annihilating $\mathbf1$, by
interpolation. Thus (10) cuts arbitrary hyperplanes on (5).
That projective curve is nondegenerate by exchanging one
selected slot with an unused one, and birationally parametrized
by the injection curve by §4. For its degree $D$, the geometric
monodromy of the $D$ intersection points is $S_D$ by
[Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=1).
Their $T$ values are distinct for a general hyperplane. Two
different points above the same good $T$ impose two independent
conditions and vary in dimension one. Avoid the finitely
many bad points as well. Consequently the geometric group
on the auxiliary $T$ values themselves is $S_D$.

Over $F$, separate symmetry again defines the eliminant.
The arithmetic group on these $D$ values is therefore also
$S_D$, and its splitting field is regular over $F$. The
real simple intersection from (7) persists upon varying $B$
in a real open, with $B(x_i)\ne0$. Specialize with rational
coefficients of $B$ there, retaining the degree of the
compositum of the generic splitting field with $M$ as above.
This proves the stronger version. Use $A/B$ in (8) and the
same interpolation and extraction. Allowing a larger list of
rational constants here changes the arithmetic conclusion.

These independence assertions isolate a genuinely auxiliary
task. They do not establish constructibility of that task.

## 6. Exact control of the two transformations

[Replay](scripts/WALL_offset_hypersurface.py) and
[dense input](scripts/WALL_offset_hypersurface.json) [exact mod p].
Run with Python, python-flint and SymPy from the package root.

~~~text
python notes/algebraic/scripts/WALL_offset_hypersurface.py --input notes/algebraic/scripts/WALL_offset_hypersurface.json
~~~

The input is irreducible of degree 172 over $\mathbb F_{1031}$
with every coefficient nonzero. The fixed test pencil uses the
metrics of [Projective offsets §7](Wall-Projective-Offsets.md),
with $T$ the **square** of the first weight. This is a
special pencil for testing formulas. No generic monodromy
assumption on it is made. The script interpolates the integral
half product in $T$ through degree 16 and checks an extra value.

Without the input flag it plants the control by inverting
the Dickson polynomial of degree 169 on the field of a
degree-172 factor at $T=1$. This uses
$D_j(v+1/v)=v^j+v^{-j}$ and
$\gcd(169,1031^{344}-1)=1$. The decoder is given only the
monic input and the pencil. It tests every good base-field
parameter and all embeddings of a degree-172 factor into
the input field, using finite-field traces to find one
embedding and Frobenius for the rest. It does not require
a tangent space, a complementary factor or the planted
change. With this irreducible input a unique geometric
matching at a rational parameter must be Frobenius invariant.
The replay enumerates the invariant matchings, without claiming
uniqueness over the algebraic closure.

* Six good parameter fibres give a factor of the right degree.
  Exactly one matching passes the polynomial first row and
  it passes the second too. It recovers $T=1$ and a degree-169
  polynomial. The endpoint factor has all degrees $0$ through
  $172$. The full offset product has all degrees $0$ through
  $192$ except $141$ in this reduction.
* The weighted normal from (3) has degree 169, with the
  derivative of degree 168. The replay checks annihilation
  of all tangent generators. The map (4) with two test linear
  factors has rank 168. This checks the formula on variations,
  not the generic proof by specialization.
* In a different fibre $T=581$ no embedding passes the first
  polynomial row. The pole $u=0$ selects one embedding. The
  derivative of its constraint in $T$ is $64$ modulo 1031.
  Its numerator has degree 170. The endpoint has every degree
  from 0 through 172. In both cases the inverse polynomial
  is checked by composition in the quotient algebras.

These computations verify finite algebra. No actual real
crossing or characteristic-zero Galois group is inferred from
the finite field. The [previous real certificate](scripts/WALL_projective_real.json)
checks the drawing for its own rational settings.

## 7. A rational test of actual acquisition

**Uniform mechanism before computation.** For a fixed full
product with the first weight squared unknown, try to recover
that weight after replacing every slope by its square. The
polynomial of squared slopes is available by even and odd
parts. Interpolate the coefficients in the missing weight
and require agreement in every degree. If the coefficient gcd
is linear, the setting is rational. A higher gcd leaves a
candidate equation. Check whether the inverse also gives a
genuine single pole in (8), with no denominator vanishing at a
slot. If the degree drops or the signs are ambiguous, this
control fails. Use the previously certified 192 crossings for
one end-to-end drawing within the original time box. This
tests a sufficient method, not a claim on every input.

### 7.1 Any fixed rational function of the slopes [proof-review]

**Theorem C.** Fix any nonconstant rational function $R$ in
characteristic zero, independently of the metrics. In the full
degree-$N$ offset family with $k\ge6$ suppose the metrics and
all weights except the first are given. Put $T=a_1^2$. For
general settings the monic polynomial with roots $x_i=R(y_i)$
recovers $T$ rationally, even when $R$ has arbitrarily high
degree. The genericity assertion is for each fixed $R$ and the
full product, without selecting a subset of its roots.

*Proof.* The sum of all slopes is known in advance,
\[
                      \sum_i y_i=2^{k-1}\sum_j p_j .             \tag{11}
\]
At infinity each signed summand has expansion
$\pm a_j(1+O(Y^{-2}))$ so only the clearing quadratics
contribute to the second leading coefficient.

We first show that among the possible choices of one preimage
under $R$ for each $x_i$, the correct list is generically the
only one satisfying (11). Translate the centres together by
an independent variable $c$. The slopes move to $y_i+c$.
Work over algebraically closed constants containing the
original settings and slopes. Suppose there are algebraic
functions $z_i(c)$ with
\[
          R(z_i(c))=R(y_i+c),\qquad
          \sum_i z_i(c)=\sum_i(y_i+c).                            \tag{12}
\]
On the normalization of the correspondence $R(z)=R(t)$ over
the $t$-line there is a finite set of finite branch values
and images of poles of $z$. Translating that set by $-y_i$
gives pairwise disjoint sets for general settings. Indeed
the finitely many forbidden differences are constant, and
scaling all centres and radii scales every nonzero difference
of the slopes. The same argument, or independent translation,
ensures the $R(y_i)$ are finite and distinct generically.

At a finite possible branch value for one term in (12), all
others are regular and unramified. The sum identity forces
this term to have no pole or ramification either, on every
branch of the compositum. In local series it too lies in the
ordinary power series ring. Its field over the $c$-line is
thus unramified at all finite points. By Riemann–Hurwitz a
connected cover of the projective line in characteristic zero
branched only at infinity has degree one. Each $z_i$ is a
polynomial and has degree one by the first equality of (12).
Hence $z_i$ is an affine symmetry of $R$ applied to $y_i+c$.
The symmetry group is finite since it acts faithfully on
the function field extension over $R$. Its slopes are roots
of unity. Their sum must be $N$ by (12), so they are all one.
A finite-order translation in characteristic zero is trivial.
This proves uniqueness over the generic common translate,
and hence generically in the original family, since the
translation is an invertible change of parameters with $c$
adjoined. Only finitely many preimage choices occur, so the
failure locus can be removed by a Zariski open restriction.

Consequently a competitor for $T$ must give the same monic
polynomial of slopes. Before monic normalization the leading
coefficient is
\[
      L(T)=\prod_{\epsilon_2=1,\ \epsilon_3,\ldots,\epsilon_k=\pm1}
           \left(T-\left(\sum_{j>1}\epsilon_j a_j\right)^2\right).
\]
Its degree is $q=2^{k-2}$ and generically its next coefficient
is nonzero. Reduction at a root of $Q_2$ leaves only the pure
second term, independent of $T$ and nonzero before normalization.
Thus both leading coefficients agree. Reduction at a root of
$Q_1$ now gives $T'^q=T^q$ by [Projective offsets §7](Wall-Projective-Offsets.md).
No nontrivial $q$th root of unity preserves $L$ as a polynomial,
so generically $T'=T$. Galois descent gives the assertion.

**Coefficient procedure.** Write $R=C/D$. Take the resultant
in $Y$ of the unnormalized product and $X D(Y)-C(Y)$.
Compare its coefficients to the supplied monic input up to
scale, excluding vanishing leading coefficients, denominator
zeros and repeated roots. The squarefree gcd of the resulting
univariate conditions after exclusions is generically linear.
This uses no labelled roots. In the quotient by the recovered
product the powers of $R(Y)$ are a basis by distinctness.
Linear algebra gives the inverse. For positive real settings
and $T>0$ the signed offsets and evaluation of $R$ read every
real input root. These real requirements must still be checked.

### 7.2 End-to-end check over the rationals [exact]

[Single-pole replay](scripts/WALL_offset_single_pole.py) takes
$R(Y)=Y^2$. The decoder gets the transformed polynomial and
a fixed list of six rational metrics and five weights. The
planted weight and the original polynomial are withheld.
Write the primitive integral slope polynomial as
$g(Y)=E(Y^2)+Y O(Y^2)$. Its squared-root transform is
\[
                         f(X)=E(X)^2-X O(X)^2 .
\]
The input and endpoint have every degree $0,\ldots,192$.
Before monic normalization the coefficients of the transformed
product have degree at most 32 in $T$. Exact interpolation
at 34 samples, including a redundancy check, gives gcd degrees
**32 and 1** after comparisons in degrees 191 and 190,
respectively. The unique answer is $T=1$. The script verifies
the full polynomial identity independently of the two leading
tests, then checks the recovered polynomial, guard and every
one of the 192 signed rational crops against the
[original certificate](scripts/WALL_projective_real.json).

For the actual one-pole form put
\[
       y=-E/O\bmod f,\qquad
       u=\frac{[X^{191}]\,(X y\bmod f)}{[X^{191}]y},\qquad
       A=(X-u)y\bmod f .
\]
Then $y^2=X\bmod f$. Good reduction at 1013 checks that
$O$ is a unit, that $y$ has degree 191, that $f(u)\ne0$
and that $A$ has degree exactly 190. The residue of $u$ is
735. All are nonvanishing checks over the rationals because
the leading coefficients and inverses survive reduction.
At 1009 the squared-root input fails the good-reduction test
and that prime is skipped. Squaring each acquired slope returns
the desired root. This example verifies (8) directly. It
does not compute the product over all injections in (7).

## 8. What is left

For a general prescribed input Theorem B provides a real branch,
one rational pole and a formula for all remaining settings.
Its product has $(N)_n$ factors, and there is no efficiency
bound useful for large inputs. More importantly, a real zero
of (7) is not an available setting merely because it is simple
or because its field is disjoint from the input splitting field.
Theorem A recovers the generator without that extra acquisition
on a hypersurface. Theorem C gives another sufficient test when
the forward rational function is known. Neither forces its
hypotheses on an arbitrary polynomial. The unrestricted degree
bound remains ten. No result here concerns the smaller fields
$M,M_8$. The paper arguments await independent audit.
