# Can two lifts be chosen for a prescribed field?

2027-01-02 UTC · Codex (GPT-6) · Front 5 · $P$ · [proof-review] unless marked

## 1. What to test

In [Audit of PR 42 §5](Audit-Sine-Settings.md) the field can
have odd squarefree discriminant and full symmetric group in
every degree. The direct half-angle can require twice the
degree. To use this on an arbitrary prescribed field $K$,
we could try to choose **two points over each embedding**
of $K$, allowing their products to vary. Can the same short
rational function read out a generator on all these pairs?
The earlier [Sine Generators §3](Wall-Sine-Generators.md)
explicitly excluded a symmetry of the readout and required a
different proportion of marked roots. It does not decide this.

Test the full $2n$-root crossing. The coefficients of the
drawing can be arbitrary, even transcendental, and the
generator can be **any** generator of the prescribed rational
field. Test first a rational map of degree two on the circle,
then a rational map of any fixed degree. A freely varying
product would give a new way to move away from the adjacent
Chebyshev family. If the products are forced, try to recover
the surviving presentations from the input alone, and test
them on the split-at-2 class in [Global Factors §5](Wall-Global-Factors.md).
The point of the split test is to address **all choices of
generator at once**, even outside the family of the previous
note.

Before computation, allocate an hour for checks of the
differential identities, the sparse disk count, and a
coefficient-to-drawing example with a hidden fractional
linear change. A misplaced pole or a second normalized
chart would defeat the recovery proof. These are checks of
the argument, not a degree search.

## 2. Result for quadratic readout

Let $f\in\mathbb Q[Y]$ be irreducible of degree $n$ with a
chosen real root. Consider a two-frequency equation
$$
   F(z)=A z^{2n}+C z^{n+q}+E z^n+\bar C z^{n-q}+\bar A,
             \qquad 0<q<n,\quad A C\ne0,\quad E\in\mathbb R.       \tag{1}
$$
Assume $\gcd(n,q)=1$. A **full paired presentation** means
$2n$ distinct roots and a rational function $R$ real on
the unit circle, finite on the roots, mapping them two to
one onto the roots of $f$, with a circle preimage for the
chosen real slot. A degree-$2n$ half-angle extension of a
degree-$n$ answer, when irreducible over the settings with
the input still irreducible, gives this situation. The
definition does not assume irreducibility over the settings.

**Theorem A.** For $n\ge53$ and odd squarefree absolute
field discriminant, a full paired presentation with
$\deg R=2$ exists if and only if there are a positive
rational $h$, rational $a\ne0,b$, and an invertible
fractional linear map over $\mathbb Q$ taking the input
roots to the roots of
$$
              D_n(X,h)+aD_q(X,h)+b,                         \tag{2}
$$
where $D_0=2,\ D_1=X,\ D_{j+1}=X D_j-hD_{j-1}$. The
image of the designated root must be strictly inside
$(-2\sqrt h,2\sqrt h)$, and the other images must avoid
the two endpoints. These are Dickson polynomials,
$D_j(X,h)=h^{j/2} C_j(X/\sqrt h)$.

For a given $f$ the test and the settings require only
rational arithmetic, real algebraic sign and root isolation,
and at most a quadratic extension before the trigonometric
operations. The test does not need a proposed generator
of the form (2) to start with. If we allow an arbitrary
generator of $K$ as the output, the field question in this
scope is exactly whether $K$ has such a Dickson generator
with the required real slot. In §5 we show that **every**
degree-$n$ field split completely at 2 with the indicated
discriminant fails the test for $n>63$, for every choice
of generator and every $q$. This last statement allows
arbitrary initial real settings in (1) and in $R$.

**Scope.** This leaves other frequencies with unmarked
extra roots, more than two lifts per slot, changing the
target by base extension before choosing a generator, and
general high-degree readouts. In particular a generator
of $K F$ over an auxiliary field $F\subset P$ need not
generate $K$ over $\mathbb Q$. A global test requiring
the latter property must not be used to exclude the former.

## 3. Why the pairing is forced

### 3.1. Sparse forms in two charts

Let a binary form of degree $m$ have powers in a list
$0=e_0<\cdots<e_{s-1}=m$ in one chart and a list of
length at most $s$ in another. Assume an adjacent gap
in the first list exceeds $2s$. Then the second chart
has the same pair of coordinate points, up to order.

Indeed the product of the shifted Euler operators $L-e'_j$
in the second chart kills the form. In the first chart
$L$ is a linear vector field on binary variables, so each
factor moves a power by at most one. Split the first form
at the gap. The two images have disjoint supports and
therefore vanish separately. Each nonzero piece belongs
to the span of the second list. It cannot vanish to order
$s$ at a noncoordinate point, by the Vandermonde in the
powers there. The low piece vanishes to order at least the
gap at infinity, the high piece at zero, provided both
endpoint coefficients are present as assumed. This proves
the assertion, also when intermediate coefficients vanish.

### 3.2. The two involutions

A degree-two rational map has a nonidentity deck involution
$\tau$ of the line, since the quadratic function field
extension is Galois. The two different preimages at each
of our slots are exchanged by $\tau$. Hence the transformed
binary form has the same roots and is proportional to $F$.
The largest gap in (1) is at least $n/2$. For $n>20$,
§3.1 shows that $\tau$ is either $z\mapsto-z$ or
$z\mapsto c/z$. In the latter case $|c|=1$ because
the real structure $z\mapsto1/\bar z$ preserves the
unique deck involution.

In the sign case $n,q$ are odd and $E=0$. Write $u=z^2$.
Then $R=M(u)$ for a fractional linear $M$ and we have
a common equation of support
$0,(n-q)/2,(n+q)/2,n$ on the $n$ values $u_i=M^{-1}(y_i)$.
The endpoints are present. The largest gap is at least
$n/3>8$. By §3.1 any other such chart on the $y_i$ differs
only by rescaling or inversion. This comparison includes
algebraic conjugates and initially transcendental charts.
Normalize $M^{-1}$ to take the value 1 at a rational
argument. Since real arguments go to the circle, this is
a phase change. The normalized map has at most two
conjugates over $\mathbb Q$, itself and its inverse.
Ordinary complex conjugation acts by inversion, hence
nontrivially. Finite orbit implies algebraicity by extension
of embeddings via transcendence bases. The ratios of its
values satisfy the quadratic descent law (7) of
[Audit §4](Audit-Sine-Settings.md), contradicting $n>34$.

For inversion rotate so that $\tau(z)=1/z$. Then
$R=M(x)$ with $x=z+1/z$ and $M$ real fractional linear.
The polynomial is reciprocal or anti-reciprocal. The
latter would contain both fixed points $1,-1$, impossible
since the fibres consist of two different points. Thus
the $n$ images in this chart satisfy
$$
                   C_n(x)+a_0 C_q(x)+b_0=0,                  \tag{3}
$$
with real coefficients and $a_0\ne0$. No roots occur at
$\pm2$. There is no freedom left to pick a different
product for each pair.

## 4. Descent of the cosine chart

The remaining issue is substantial. The fractional linear
change in (3) could so far have arbitrary real coefficients.
The following uniqueness proof also works over $\mathbb C$.

### 4.1. The only chart changes are signs

Suppose $T(x)=(a x+b)/(c x+d)$ takes the root set of (3)
onto another of the same shape with the same $n,q$.
Put $l=cx+d$, $J=ad-bc$. Let $t=T(x)$ and
$$
     L_t=(t^2-4)\partial_t^2+t\partial_t,\qquad
     \mathcal L=l^n L_t l^{-n}
$$
with the change of variable understood. Since
$L_t C_j=j^2 C_j$, the polynomial $G$ on the left of (3)
is annihilated by the order-five operator
$$
        \mathcal A=(l\partial_x-nc)
                     (\mathcal L-n^2)(\mathcal L-q^2).       \tag{4}
$$
Indeed $G$ is proportional to the transformed polynomial
multiplied by $l^n$, and the last first-order operation
kills $l^n$. In $\mathcal L$ the coefficients at
$\partial_x^j$ are polynomials of degree at most $j+2$.
Before conjugation the order-two and order-one coefficients
are
$$
    P=((a x+b)^2-4l^2)l^2/J^2,\qquad
    Q=2cP/l+(a x+b)l/J .
$$
Conjugation replaces $\partial_x$ by $\partial_x-nc/l$,
so the denominators cancel. By Leibniz the coefficients
of (4) have degree at most $j+4$ at order $j$.

In $x=z+z^{-1}$ put $W=z-z^{-1}$. For $j\ge1$,
$\partial_x^j z^u=z^u P_j(z)/W^{2j-1}$ with Laurent
exponents of $P_j$ between $-(j-1)$ and $j-1$, by
$\partial_x=W^{-1}z\partial_z$. Thus $W^9\mathcal A$
moves each Laurent power by at most **13**. For $j\ge1$
the bound is $(j-1)+(j+4)+9-(2j-1)=13$, and order zero
gives $4+9$. Split the five powers $-n,-q,0,q,n$ at a
gap of size greater than 26, possible for $n\ge53$.
Taking the highest group alone, either $V=z^n$ or
$V=z^n+a_0 z^q$, gives $\mathcal A V=0$ separately.
In either case $V$ is not in $\mathbb C(x)$.

Write $t=w+w^{-1}$. Five independent solutions of (4)
on an ordinary local chart are
$$
       l^n w^n,\quad l^n w^{-n},\quad l^n w^q,\quad
       l^n w^{-q},\quad l^n .
$$
These exhaust the solutions by order. In particular
$V\in\mathbb C(w)$, by the identity of algebraic germs.
So $\mathbb C(w)=\mathbb C(z)$ as quadratic extensions
of $\mathbb C(x)$, forcing $T$ to preserve the branch
pair $\{-2,2\}$. If $c\ne0$, at $z=0$ both $t$ and
$w,w^{-1}$ are finite, with $w$ a local coordinate up
to translation, since the two rational parameters differ
by a Möbius transformation. The nonzero sum $V/l^n$
vanishes there to order at least $n+1$. This is impossible
for a sum of at most five powers at a nonzero finite $w$
by Vandermonde. Thus $c=0$, and the affine map preserving
the branch pair is $T=\pm x$.

### 4.2. Getting the constants without the answer

For a given $f$ and $q$ solve for the reduced fractional
linear $Z=M^{-1}$ with
$$
      (\operatorname{den}Z)^n
        (C_n(Z)+a_0 C_q(Z)+b_0)=u f,\qquad u\ne0.            \tag{5}
$$
Use a nonzero coefficient equal to one to fix projective
scale, and impose invertibility. For any two solutions
the coordinate comparison of §4.1 applies, so the normalized
tuples are at most two with a fixed normalization rule.
The other coefficients are determined once $Z$ is given.
Rational polynomial elimination and squarefree parts thus
need equations of degree at most two for the coordinates.
Test the identities and the chosen interval by exact signs.
No assumption about availability of a root of an arbitrary
eliminant is needed. A more direct linear-algebra recovery
is given below.

All conjugates of $Z$ are $\pm Z$. Normalize the denominator
to have its first nonzero coefficient one. It is then
rational, and the numerator is $\gamma$ times a rational
linear polynomial, where $\gamma\in\mathbb R^\times$ and
$\gamma^2\in\mathbb Q$. Take $\gamma>0$ by sign. Hence
$X=Z/\gamma$ is rational fractional linear, $h=1/\gamma^2$
and its monic polynomial is (2) with rational coefficients
by uniqueness of the monic polynomial on the transformed
roots. Conversely put $x=X/\sqrt h$ in (2) to get (3).
Use $x=2\cos\theta$ and the two actual graphs
$$
            \cos(n\theta)=-a_0\cos(q\theta)-b_0/2 .
$$
Rational isolation of the input and monotonicity between
the endpoints of the cosine chart select a singleton on
$0<\theta<\pi$. The fractional linear readout then recovers
the designated root by arithmetic. The operations are in
[Front 5 §1.1](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean#L112), including the sine
primitive at line 270.

### 4.3. Direct recognition for consecutive frequencies [proof-review]

Here is an alternative to multivariate elimination in (5)
on the original adjacent slice $q=n-1,b_0=0$. It works for
$n\ge9$ independently of §§3–4.2. Keep $a_0\ne0$ and
exclude endpoint roots, so $a_0\ne\pm1$.

Given a degree-$n$ polynomial $f(y)$, solve
$$
         A_2 f''+A_1 f'+A_0 f=0,\qquad \deg A_j\le j+2.       \tag{6}
$$
There are **12 unknowns**. To see what the kernel detects
write $x=u/l$ with $u,l$ linear forms in $y$ and
$J=u'l-ul'\ne0$. Put
$$
 D=u^2-4l^2,\qquad
 B=(2n+(2n-2)a_0^2)l+(2n-1)a_0u.
$$
For this calculation use a chart with infinity away from
the roots of $l,D,B$. One can try five rational choices of
infinity in the input line since there are at most four
bad points. Transform $f$ homogeneously with its degree
remembered. If $f$ has the proposed form it is proportional
to the sum of
$$
           \Phi_\pm=l^n(z^{\pm n}+a_0 z^{\pm(n-1)}),
                    \qquad z+1/z=u/l .
$$

These functions are independent. With $z-z^{-1}=\sqrt D/l$
their Wronskian is $-J l^{2n-2}B/\sqrt D$.
Indeed $z'/z=J/(l\sqrt D)$, and the product of the
two functions is $l^{2n-1}((1+a_0^2)l+a_0u)$.
Taking the logarithmic derivative of their ratio gives
the displayed Wronskian. Thus the coefficient of the first
derivative in the monic second-order equation is
$$
       H_1=-(2n-2)\frac{l'}l-\frac{B'}B+\frac{D'}{2D}.       \tag{7}
$$
Both monic coefficients are rational functions of $y$,
by exchange of the two solutions. The coefficient $H_0$
has at most simple poles on $lDB=0$ and none elsewhere.
Indeed away from the branch and pole the solutions are
regular, so one can divide the derivative determinant by
the Wronskian. At $l=0$ one solution is analytic and
nonzero, and at a zero of $D$ their sum is analytic and
nonzero by the endpoint condition. Use
$H_0=-(\Phi''+H_1\Phi')/\Phi$ with the indicated solution,
even if $B$ also vanishes there. At infinity at least one
solution is a nonzero constant times $y^n$ to leading
order, since both leading terms cannot vanish for distinct
inverse points. Thus $H_0=O(y^{-2})$. Clearing $lDB$ proves
existence in (6).

Conversely, **any** nonzero relation (6) annihilates both
summands. To see this, put $y=M(x)$, the inverse chart, with
linear denominator $l_*(x)$. Multiplication by $l_*^n$ is
the gauge carrying $f(M(x))$ to (3) up to scalar. In this
gauge $\partial_y$ becomes a scalar multiple of
$l_*^2\partial_x-nl_*'l_*$. The $i$th derivative coefficient
in the $j$th power has a factor $l_*^{j+i}$ by the product
rule. Therefore after multiplying the conjugated (6) by
$l_*^2$ all coefficients are polynomials, of degree at most
$i+4$ at order $i$. As in §4.1 multiply by $(z-z^{-1})^3$.
This moves exponents by at most seven. The two supports
$\{n-1,n\}$ and $\{-n,1-n\}$ are separated by more than
fourteen. They must be killed separately. Independence
now forces $A_2\ne0$ and $A_1/A_2=H_1$.

Reduce $H_1=U/V$ to lowest terms. The pole of $x$ has
residue $-(2n-2)$. The endpoints have residues $1/2$
or $-1/2$ if a zero of $B$ coincides. An additional pole
has residue $-1$. Thus gcds of $V$ with $U-r V'$ recover
$l$ and the unordered pair of endpoints. They determine
the fractional linear chart up to sign, by assigning the
three values $\infty,2,-2$. Try both signs, solve for the
scalar and the relative weight by linear algebra, and check
**every coefficient**. Require real settings and the chosen
real arc. The prescribed root has not been used for any
setting. In particular failure of all five charts really
rejects this slice, even with arbitrary initial real
coefficients.

## 5. A field that cannot be obtained in this way [proof-review]

This step tests **the field**, not whether the supplied
primitive element was cleverly chosen. Suppose a rational
Dickson polynomial (2) of degree $n$ with simple roots
splits completely over $\mathbb Q_2$. Its scaled roots
$x_i=X_i/\sqrt h$ satisfy
$$
       x_i^2\in\mathbb Q_2,\qquad
       x_i/x_j\in\mathbb Q_2\quad(x_j\ne0).
$$
All $2n$ lifted points $z+1/z=x_i$ satisfy one nonzero
five-term equation. Use $v(2)=1$. By [Audit §4.1](Audit-Sine-Settings.md)
a multiplicative disk $v(z/z_0-1)\ge1/2$ contains at most
34 roots. At valuation radius 1 the bound is 12 by the
same calculation. No integrality of the five coefficients
is required.

Across the lifts there are at most four distinct valuations
by the lower envelope of the five coefficient lines. Each
nonzero valuation takes just one disk of radius 1 in this
notation. Indeed for $v(z)<0$ one has $x=z(1+z^{-2})$,
where $v(z^{-2})\ge1$ since $v(z)=v(x)$ is half-integral.
The $x$ ratios at the same valuation are rational 2-adic
units, hence congruent to 1 modulo 2. Invert for $v(z)>0$.

For unit lifts, distinguish two cases.

* All nonzero $x_i$ have integral valuations. If $v(x_i)\ge1$
  or $x_i=0$, then $(z-1)^2=z(x_i-2)$ puts $z$ in the
  disk about 1 of valuation radius $1/2$. If $v(x_i)=0$,
  $v(x_i+1)\ge1/2$ since $x_i^2$ is a rational 2-adic
  unit and $(x_i+1)^2=x_i^2+1+2x_i$. Thus
  $z^2+z+1=z(x_i+1)$ puts it in one of two such disks
  at the primitive cube roots, which have distinct residues.
* All nonzero $x_i$ have strictly half-integral valuations.
  Those of valuation at least $3/2$ and any zero again
  give the disk at 1. For $v(x_i)=1/2$ all the corresponding
  lifts are in **one** further disk. Indeed two such lifts
  $z,w$ have $v(x_i-x_j)\ge3/2$ by rationality of the
  ratio, and $v(z-1/z)=1/2$ by squaring. If $v(z-w)<1/2$,
  then $v(w-1/z)=v(z-w)$, contradicting
  $x_i-x_j=(z-w)(1-1/(zw))$.

There are at most three unit disks. If valuation zero
occurs there are at most two nonzero levels by inversion
symmetry. Hence
$$
               2n\le\max(4\cdot12,\ 3\cdot34+2\cdot12)=126. \tag{8}
$$
For a field split at 2 every rational generator has all
its conjugates in $\mathbb Q_2$. This proves the field
exclusion in Theorem A. No degree hypothesis beyond $n>63$
is needed for (2) itself.

The exclusion is nonvacuous in the precise class of the
wall. [Global Factors §5](Wall-Global-Factors.md)
[proof-review] supplies totally real symmetric fields of
odd squarefree field discriminant split completely at 2,
by taking the projective line and a rational point. One
can also get this existence directly, as described below.
The previous adjacent family avoids this obstruction by
**not** splitting completely at 2 in these degrees.

### 5.1. Direct existence without a specialization assumption

For fixed $n\ge5$ take a monic integral polynomial $G$
with $n$ distinct integer roots. Work with binary forms
of degree $n$. Choose an integral $H$ reducing to a monic
irreducible degree-$n$ polynomial at a prime $r>n$, $r\ne2$.
In addition choose the projective pencil through $G,H$
avoiding in characteristic zero the locus of a triple
root or two double roots, including zero forms in the
corresponding affine cone. Indeed the bad projective locus
has dimension at most $n-2$ by specifying those roots and
the residual form. Projection from $G$ misses a general
direction in dimension $n-1$, and any fixed integer
congruence class of $H$ is Zariski dense. Independence of
the pencil and avoidance persist outside a finite set of
primes by properness of the incidence (or a homogeneous
Nullstellensatz identity with denominators cleared).

Choose a rational parameter close to $G$ at infinity,
at 2 and at all exceptional primes except $r$. Simple
split roots persist there by continuity and Hensel.
Choose it close to $H$ at $r$ for irreducible reduction.
This uses weak approximation on the parameter line.
At every other finite prime the primitive homogeneous
parameter gives either simple roots or just one double
root. Thus any nontrivial inertia acts by one tame
transposition. The field discriminant is odd squarefree,
and the transitive group generated by these transpositions
is $S_n$, since the quotient by the normal subgroup of all
finite inertia would be unramified everywhere finite and
hence trivial by Minkowski. One can include the ramified
primes of previous normal closures in the split list and
choose $r$ fresh. The resulting intersections are unramified
at every finite prime. This proves existence in every
stated degree without using the general curve lemma.

## 6. More complicated readouts [proof-review]

**Theorem B.** For any fixed $d$, the field conclusion of
Theorem A holds for all sufficiently large $n$ even with
$\deg R\le d$. The bound in this section depends on the
common-zero estimate [Sine Generators §3.1](Wall-Sine-Generators.md)
[proof-review]. Theorem A and (8) do not use that estimate.
For $d\ge2$ it is enough here that $n>(4096d^2)^{24}$.
There is no degree limit on the rational change used to
choose a generator **inside the input field**.

Use the Laurent form $F(z)/z^n$ as a function of
$U=z^n,V=z^q$. More generally write it as
$$
        Q(U,V)=A U+B/U+C V+D/V+E,\qquad ABCD\ne0 .
$$
If $E=0$ and $AB=CD$ the two parts of $V Q$ factor
after allowing Laurent monomials. Equivalently
$Q=(A U+C V)(1+B/(C U V))$. Thus all the roots arise
from two binomials. In this case the roots lie in at most
two scalar translates of roots of unity, of orders $n-q$
and $n+q$. We treat this case separately below.

Otherwise $Q$ is irreducible in the torus. Indeed project
onto $U$, viewing $VQ$ as a quadratic in $V$. The
discriminant is $(A U+B/U+E)^2-4CD$. Its two factors
have disjoint roots and are both squares up to units
only when both quadratics have a double root, which
requires $E=0,\ AB=CD$. Primitivity completes the proof.
It follows that on a graph $w=c z^{\pm1}$, two equations
of the same shape (at least one irreducible in the torus)
share at most eight distinct nonzero roots **unless the
equations agree up to scalar after substitution**. Indeed
both define curves of bidegree $(2,2)$ after clearing
monomials, with no boundary component, and the torus map
$z\mapsto(z^n,z^q)$ is injective. Use intersection number
eight on the product of two lines.

### 6.1. The partners determine a symmetry

First assume the irreducible torus case. Consider the $2n$
ordered pairs $(z,w)$ with $w$ the other member of the
same fibre. They lie on $R(z)=R(w)$ off the diagonal.
There are at most $d$ components, since none is vertical
or horizontal and the bidegree is at most $(d,d)$.
On a normalization the coordinate functions have the
same degree $e\le d$ by multiplicativity and the genus
is at most $(e-1)^2$. When the functions are independent
modulo constants in the multiplicative sense, the cited
bound with slot parameter $n$ and frequency bound $n$
accounts for fewer than $n/(8d)$ of these points. On a
dependent component equality of degrees forces a graph
$w=c z^{\pm1}$, by comparing divisors. Since $2n>n/8+8d$,
some nondiagonal graph preserves both $F$ and $R$.

There is just one nonidentity common symmetry of this
kind. Two such permutations send each root they both move
to its unique partner, and each has at most two fixed
points. Agreement on at least three points gives identity
of the transformations. In particular the nonidentity
element has order two.

We also need uniqueness **between** presentations. For
two of equal readout degree use $R(z)=R'(w)$ and match
the slots. The identical estimate with at least $2n$
pairs and the eight-point bound give one monomial graph
identifying both the readouts and equations. No majority
on one component, or absence of symmetries, is needed.
The argument works over complex coefficients and hence
applies to every conjugate.

### 6.2. Descent in the presence of symmetry

Choose integers $i,j$ with $in+jq=1$ and impose the
normalization $(A/B)^i(C/D)^j=1$ by rescaling $z$.
Under $z\mapsto c z$ this expression changes by $c^2$.
A phase suffices in the original real presentation.
The normalized tuples, projectivizing the equation and
readout coefficients, differ by at most the four operations
$z\mapsto\pm z^{\pm1}$. The common symmetry reduces
the orbit to at most two. Thus all coefficients lie in one
field of degree at most two over $\mathbb Q$. A fixed
point of the nonidentity symmetry is impossible on the
marked set. Its coordinate would have degree at most two,
and its $R$ value degree at most four. All pairs are
therefore its orbits.

If the symmetry is sign, use $u=z^2$. On these $n$ values
the Galois action permutes the labels up to the common
inversion induced by the chart change between normalized
tuples. It gives a character, because the only common
nonidentity symmetry is sign. Complex conjugation of
coefficients is inversion by the real structure, so the
character is nontrivial. The sign case is excluded by (7)
of [Audit §4](Audit-Sine-Settings.md) exactly as in §3.2.

Otherwise rotate to make the common symmetry inversion.
The equation is reciprocal since the anti-reciprocal
case has fixed roots. We again get (3), now with a
possibly nonlinear rational readout of $x$. The chart
changes between any two conjugates in this new normalization
must preserve the unique inversion, so still have the form
$z\mapsto\pm z^{\pm1}$. In particular the $x_i$ transform
by a common sign and the input permutation. There is one
$x_i$ per slot. The sign is a quadratic or trivial character,
trivial on ordinary complex conjugation since the reciprocal
equation and the function of $x$ are real. Choose a positive
$\gamma$ with $\gamma^2$ rational realizing that character
(or 1). Then $x_i/\gamma$ transforms exactly like the labels.
The $n$ values are distinct, so each generates precisely
the original field of its label by equality of stabilizers.
This gives (2) over $\mathbb Q$ and proves the same split
exclusion by (8). It is the **field** conclusion, not
a claim of fractional linearity of the new readout.

### 6.3. The binomial exception

Odd squarefree field discriminant already implies $S_n$
by the inertia argument of §5.1. In the reducible torus
case one of the two cosets supplies at least $n/2$ different
labels. Absorb its scalar into $R$ to obtain a rational
function $T$ taking specified roots of unity to these
labels. An automorphism over the cyclotomic field can act
on the input as a three-cycle moving three of these labels,
since the commutator subgroup $A_n$ survives abelian base
change. Extend it to $\mathbb C$. The conjugate of $T$
agrees with $T$ at more than $2d$ other specified arguments,
hence is identical by degree. This contradicts the moved
values. The same argument works for a single coset. It
does not require the absorbed scalar to be algebraic.

### 6.4. What the obstruction leaves available

This proof allows arbitrary constants in the final equation
and even in the low-degree readout. It compares *complete*
two-element fibres. It does not count the degree of a
polynomial chosen to represent an arbitrary field element
in the original input. In particular choosing another
generator in $K$ cannot help on the split fields. Conversely
choosing a generator only after enlarging the base, or giving
the pairing a genuinely high-degree rational readout, is
outside Theorem B. It would be incorrect to infer failure
for those choices or for general $P$.

## 7. Letting the settings move before choosing the generator

Suppose we do allow the generator to be chosen in $KF$ over
a larger field $F$. The previous descent argument can fail
now. The low-gonality test in [Audit §3](Audit-Sine-Settings.md)
does not immediately apply either. That argument needs
individual marked functions, but here only unordered
**pairs** need be defined. The following argument deals
with the signs without splitting all $n$ pairs on one
curve of degree $2^n$.

**Theorem C [proof-review].** Let $D$ be a smooth
geometrically integral curve over a characteristic-zero
base, of geometric gonality $e$. Consider a nondegenerate
two-frequency equation over its function field with
coprime frequencies $p>q>0$, all four extreme and inner
coefficients nonzero and irreducible torus equation as in
§6. Use $n\ge9$ disjoint pairs of distinct nonzero roots
over the geometric generic point, possibly leaving other
roots unmarked. Assume the pairs belong to the prescribed
constant twist. Precisely, over the algebraic closure of
the constants their elementary symmetric functions are
rational on $D$, and the arithmetic action on blocks
contains $A_n$. A real circle form can be split by
adjoining $i$ to the constants, which retains $A_n$.

Unless **all ratios of marked points are constant**,
$$
                         p\le 32\cdot224672\,e .               \tag{9}
$$
This statement uses no degree bound on a readout formula and
no small-step hypothesis on the field of constants. The
arithmetic action hypothesis holds, for example, for a
rational symmetric input over solvable constants. The bound
is deliberately asymptotic.

*Proof.* Work on the joint splitting cover over geometric
constants and use the action including changes of constants.
Restrict to a subgroup acting by $A_9$ on nine chosen pairs
and fixing all other blocks as blocks. Its image on the
18 points lies in $\mathbb F_2^9\rtimes A_9$ and surjects
onto $A_9$. Pass to the subgroup of even total sign changes.
This still surjects since $A_9$ has no quotient of order
two. Its kernel is either zero or all even sign vectors.
Indeed any nonzero even vector is nonconstant since nine
is odd. Add its translate by a three-cycle on coordinates
where its bits are not all equal. This gives a vector of
weight two, whose translates span the even vectors.

In the full-kernel case the group contains the pure
permutations in any orientation. In the zero-kernel case
it is isomorphic to $A_9$ and a block stabilizer $A_8$
cannot swap the two entries, since it has no quotient of
order two. Consistently transport one choice in one block
to the other eight. In both cases the resulting nine
chosen entries carry the ordinary $A_9$ action.

If all their ratios were constant, divide the coordinate
by the first entry. The other eight and 1 are constant
roots of the transformed equation. The coefficient rows
have rank four. Otherwise two independent equations
would share nine points on the torus image
$(z^p,z^q)$, contradicting the bidegree intersection
argument of §6, which needs irreducibility of only the
first equation. Thus the normalized coefficients are
constant and every root has constant ratio to the first.

Otherwise all pairwise ratios of those nine choices have
the same positive degree by double transitivity. Select
five and adjoin just those five to the geometric function
field of $D$. The resulting curve has degree at most 32
over $D$ since each entry satisfies its own quadratic.
Its gonality is at most $32e$. The $A_5$ action permuting
the five choices and fixing the other four descends to
this field, since it preserves the field generated by the
five entries. The proof of [Audit §3.1–3.3](Audit-Sine-Settings.md)
now applies there. In detail it requires invariance of
degrees under this action, the common equation, and the
degree of a pencil. It does not require a rational point
or descent of the pencil. This proves (9).

**Constant ratios.** If the ratios are constant, (1) up
to scaling the variable is constant too by the same rank
argument. One can see the cost of that scaling without
choosing a marked point. In split coordinates use the
normalization of §6.2 with $p$ in place of $n$. The
normalizing multiplier satisfies a quadratic equation over
the base function field. After normalization all marked
values are constants over geometric constants, and the
coefficients and unordered pair data over the constant
input splitting field have at most the common sign
ambiguity. This supplies no freely moving configuration.
In particular (9) excludes bounded-gonality motion even
with a new generator at every parameter value. It makes
no assertion that isolated points on the twist are absent.

## 8. Exact test of recovery

Use $n=54$, a hidden coordinate
$x=(5y-2)/((y+3)\sqrt h)$, and
$C_n(x)+C_{n-1}(x)/(107\sqrt h)=0$. For $h=1$ this
is the earlier odd squarefree family since $107=2n-1$
is prime. Use $h=3$ also to test the quadratic endpoint
pair. Do not supply $h$, the pole, the coordinate map or
the relative weight to (6). Check the simplified residues,
all input coefficients, and the selected root interval.
For a negative control perturb the input by a constant
and require the recovery to reject it. These are checks
of (6)–(7), with no claim that a negative control field
has no different generator.

[WALL_paired_readouts.py](scripts/WALL_paired_readouts.py)
[exact] gives rank 11 in (6) in both tests, with every
input degree from 0 to 54 present. In the coordinate
$s=1/(y+3)$ the recovered center is $5/17$, the Dickson
parameter $h/289$ and the relative weight $-1/1819$.
The sign convention of the recovery reverses the original
cosine. Writing $X=s-5/17$ and $x=17X/\sqrt h$, draw
$$
   \cos(54\theta)=\frac1{107\sqrt h}\cos(53\theta),
       \qquad 26\pi/54<\theta<27\pi/54,
       \qquad y=\frac{17}{5+2\sqrt h\cos\theta}-3 .
$$
There is exactly one crossing on this interval by
alternating signs on all 54 intervals. This picks the
largest $y<2/5$ since $x=2\cos\theta$ is the smallest
positive cosine root. Its brackets are $(9/25,361/1000)$
and $(83/250,333/1000)$ respectively. Adding 1 to the
expanded integral input raises both ranks to 12. The
existence of a relation is intrinsic even if a chosen
chart has an exceptional point at infinity. Indeed the
formulas for $\mathcal L$ in §4.1 give an alternative
direct check of the coordinate bounds, or one can use
the degree bounds of (6) in a generic chart and take
the limit of the closed rank-drop condition. The script
also checks the disk cutoffs and final arithmetic of (8).

## 9. Allowing unused roots and common frequency factors

The previous tests impose full pairs. A natural escape is
to choose a larger frequency and leave many unmarked roots.
Here is a separate quantitative obstruction which also
covers that case. Its asymptotic nature matters.

**Theorem D [proof-review].** Fix $d\ge1,C_0\ge1$. For
all sufficiently large $n$ no degree-$n$ $S_n$ field
split completely at 2 admits the following data for
**any rational generator** $y$ (an element generating
the field over $\mathbb Q$).

* A nonzero equation (1) with $n$ in the exponents replaced
  by $p\le C_0 n$, $0<q<p$, not necessarily coprime.
* A rational function $R$ of degree at most $d$ and
  nonzero finite roots $z_i$ of that equation such that
  $R(z_i)=y_i$ for **every** conjugate of $y$.

Only one lift per slot is needed. Extra roots and repetitions
elsewhere are free. All coefficients may be arbitrary
complex numbers, with both outer coefficients nonzero.
The argument again uses [Sine Generators §3.1](Wall-Sine-Generators.md)
[proof-review]. It excludes in particular such a strategy
after any solvable preparation if the rational generator is
the output of this readout. Indeed the action on the
target labels over solvable constants still contains $A_n$,
so an equation at one label gives the required matches
at every label. For arbitrary settings the all-label
condition is essential.

**Step 1. Cosets.** Among the selected roots, any scalar
multiple of a set of roots of unity accounts for at most
$2d+3$ labels. Otherwise absorb the scalar into $R$.
An automorphism over the cyclotomic field moving three
of those labels by a three-cycle leaves more than $2d$
other arguments with values unchanged. As in §6.3 this
is impossible. A binomial case, including a missing
inner pair of terms when the equation is just quadratic
in $z^p$, is therefore excluded for large $n$.

**Step 2. Uniqueness.** Use the comparison curve of §6.1
for two presentations with equal map degree and fixed
frequencies, including any conjugate of the given one.
One has $2p\ge n$. For
$n>\lceil4096 C_0 d^2\rceil^{24}$ the independent
components account for fewer than $n/8$ matches. If
using degree bounds in that estimate one can take the
actual common degree of the two maps in place of $d$.
On a dependent graph $w=c z^{\pm1}$ the eight-point
bound counts **torus points**, which now have fibres
contained in cosets of the roots of unity of order
$\gcd(p,q)$. So any such graph accounts for at most
$8(2d+3)$ matches unless it identifies the equations.
There are at most $d$ graphs. For large $n$ some graph
therefore identifies both equation and readout. This
does not require the extra unmarked roots to have any
prescribed images.

**Step 3. Descent without adjoining large roots of unity.**
Consider the projective coefficient lists of the equation
and of the reduced numerator and denominator of $R$
(the latter taken jointly). A coefficient on power $j$
has weight $j$ under $z\mapsto c z$. Form the positive
gcd $g$ of all differences of occupied weights **within**
each projective list, taking both lists together. Both
powers 0 and $2p$ occur in the equation, and weight 0
occurs somewhere in the map list by coprimality. So all
occupied powers are multiples of $g$, and we can use
$u=z^g$, with a reduced rational readout of degree at
most $d$. Distinct labels still have distinct arguments.

In the new weights this gcd is 1. Choose by Bézout a
monomial in ratios of nonzero coefficients within the
two lists having weight 1. Make it equal to 1 by scaling
$u$. This fixes the scale uniquely. By Step 2 every
conjugate of the normalized projective tuple either
coincides or comes from inversion followed by the unique
renormalization. This is valid also if the reversed
support differs, since in that case it cannot be the
support of a conjugate. Consequently the coefficients
of both normalized lists lie in one field of degree at
most two. In particular high common frequency factors
have not created large coefficient fields in this argument.

**Step 4. Slot count in a small local extension.** Choose
an embedding at 2. Each $y_i$ belongs to $\mathbb Q_2$.
The normalized $u_i$ has local degree at most $2d$ by
the readout equation. At each of at most four valuation
levels divide by one chosen $u_*$ at that level. The
residues of the ratios belong to the union of the fields
$\mathbb F_{2^j}$ for $1\le j\le4d^2$ since each ratio
has degree at most $4d^2$. When two such residues agree,
$v(u_i/u_j-1)\ge1/(4d^2)$ by the same degree bound for
that ratio. Hence a bounded number of multiplicative
disks of this fixed radius contains all the $u_i$.

By (6) of [Audit §4](Audit-Sine-Settings.md), at valuation
radius $\delta=1/(4d^2)$ the number of roots in each disk
is bounded solely in terms of $d$. Explicitly choose
$k$ with $2^{-k}\le\delta/2$. Then
$L_2(j)\le4k+j/2^k$ and
$j\delta-L_2(j)>4\delta$ for $j>8k/\delta+8$.
This bounds the largest minimal index as before. It gives
a constant upper bound for the number of labels, proving
the theorem.

**Decision.** The advantage of the first paired example
is real, but a short common readout on a rational generator
cannot extend to all prescribed fields. Extra roots at
linear frequency growth do not resolve this. The remaining
distinction is between a rational generator and a generator
over a larger available field. In the latter case even if
the final arithmetic eventually recovers the original root,
the composition as a rational function of the crossing
can have degree growing with the input. Theorem C addresses
only a moving family of bounded gonality there. None of
these statements excludes arbitrary paired readouts over
$P$ or decides real closedness.
