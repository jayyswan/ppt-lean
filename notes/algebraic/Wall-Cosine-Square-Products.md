# Which products force the individual cosine shifts?

2027-01-02 UTC · Codex (GPT-6) · Front 5 · full $P$ · [proof-review]
unless indicated

## 0. The proposed construction and its test

Start with a prescribed totally real input, choose a generator
$\alpha$ and a field of real cosine shifts $\beta_j$. One
projective square at a primitive shift gives the entire orbit
by conjugation. For $m>n$ shifts at a degree-$n$ generator,
[Local Sections §10](Wall-Local-Sections.md) then has enough
columns for a linear relation. We can work with
$\alpha-\beta_j$ positive at all slots. The positive settings
$1+u_j t^2$ are the case $\alpha=t^2,\ \beta_j=-1/u_j$
up to column scales.

Try **one product over a proper subset**, using the symmetry
of the accessible field to move it. Test precisely which
products supply the individual shifts or a common denominator
that cancels in the drawing. The full product is the danger.
[Offset Sweeps §§6–7](Wall-Offset-Sweeps.md) used imaginary
shifts, and its even-degree rejection used the opposite norm.
[Elliptic Shifts §4](Wall-Elliptic-Shifts.md) gets both norms
and an everywhere unramified character, without settling its
vanishing. [Quadratic Completion §1](Wall-Quadratic-Completion.md)
puts a square right into the polynomial but requires a special
quadratic tower.

**Uniform test.** Fix the accessible field first. Can both norms,
total positivity, no finite ramification in the square test and
splitting at any preassigned finite list force even one extra
product relation? Seek a failure with both fields of odd
squarefree discriminant and with the entire possible space of
independent signs. A failure would rule out this inference even
on the discriminant class sufficient for the wall, including
after normal auxiliary extensions that leave the input unsplit.
If the sign group drops, check for an actual drawing before
treating the construction as a counterexample.

Within one hour check the moving polynomial, the branch count,
the separated real roots, the two norms and a certificate for
a surviving nonsquare. A repeated finite critical value, an
incorrect pole order, or loss of the nonsquare under passage to
the splitting field would invalidate the corresponding proof
step. This is a check of a uniform argument. No frequency or
field census is intended.

## 1. A sufficient product and a drawing [proof-review]

Let $K=\mathbb Q(\alpha), F=\mathbb Q(\beta)$ have linearly
disjoint normal closures $N,B$ with groups $S_n,S_m$,
$n\ge5$ odd, $m>n$. Write $L_0=NB$. Assume all the conjugates
are real, all $\alpha_i>\beta_j$, and every $\beta_j$ is in
$P$. No assumption that the $\alpha_i$ are available. Put
$$
                    D_{ij}=\alpha_i-\beta_j .
$$
Call a binary matrix mixed if it is **not** a sum of whole rows
and whole columns over $\mathbb F_2$. Equivalently some two by
two rectangle has odd sum. Indeed vanishing on every rectangle
recovers every entry from the first row and first column.

**Product criterion.** If any mixed product
$\prod D_{ij}^{e_{ij}}$ is square in $L_0$, all the $\alpha_i$
are in $P_{\rm Alg}$. In particular one nonempty proper subset
of columns whose product at $\alpha$ is square up to a scalar
over $B$ suffices. For this last assertion it suffices that the
identity hold in $KB$ with scalar in $B^\times$.

**Proof.** The space of relations over $L_0$ is invariant under
both symmetric groups. Add the image by a row transposition
to the relation, then do the same with a column transposition.
Using a rectangle of odd sum gives precisely its four corners.
Conjugate to get every rectangle. For the subset assertion
first compare the identity in two rows to remove the scalar.
The resulting two-row product is mixed since $n>2$ and the
subset is nonempty and proper.

Fix column 1 and put $d_i=D_{ij}/D_{i1}$, $c_j=\prod_i d_i\in B$.
All $d_i/d_k$ are squares in $L_0$. Multiplying these ratios
over $k$ shows $d_i/c_j$ is square there since $n$ is odd.
It is square already in $B(\alpha_i)$. Indeed the only possible
nontrivial quadratic character of $S_{n-1}$ is sign, so any
lost square class comes from the input discriminant in $B$.
But the norm of $d_i/c_j$ to $B$ is $c_j^{1-n}$, a square.
The odd degree detects a nonsquare from the base.

Thus in the input algebra over $B$ we can extract
$$
       v_j^2=\frac{X-\beta_j}{c_j(X-\beta_1)},\qquad v_1=1.
                                                               \tag{1}
$$
All $c_j$ are positive. No construction of $N$ was used. We
can form $B$ from the labelled shifts, compute the norms by
determinants and find the coefficients of $v_j$ by number
field arithmetic or exact enumeration. This also works when
the relation was given only as an existence proof.

Solve $\sum_j b_j/v_j=0$ in dimension $n$ over $B$ with
$b\ne0$. After specializing at each label and dividing by
$\sqrt{\alpha_i-\beta_1}$ the desired zero is that of
$$
                   \sum_j\frac{\pm b_j\sqrt{c_j}}{\sqrt{X-\beta_j}}.
                                                               \tag{2}
$$
The signs may differ by label. The functions have distinct
private branch points, so no nonzero choice vanishes
identically. Every such zero is isolated. All sign choices
are available, and rational isolating intervals can be chosen
from the input. The field of coefficients contains the actual
shift labels, so sign choices do not require a permutation of
an unknown input field.

For clarity, take rational $l<\alpha_i<h_*$ above all shifts,
$X=(l+h_*t^2)/(1+t^2)$ on the positive $t$ interval.
Divide (2) by $\sqrt{1+t^2}$ to get a sum
$\sum \lambda_j/\sqrt{t^2+q_j^2}$ with
$q_j^2=(l-\beta_j)/(h_*-\beta_j)>0$.
[Local Sections §2](Wall-Local-Sections.md) gives the following
direct check. Start on a lower circle arc of radius $R$.
Scaling vertically by $1/q_j$, offsetting by $-d_j$ and undoing
the scaling adds $d_j(t,-q_j^2)/\sqrt{t^2+q_j^2}$, where
$d_j=-\lambda_j/q_j^2$. Each velocity is a multiple of $(1,t)$.
On a compact rational window a large integer $R$ keeps its
first coordinate positive at every intermediate step. The
last offset by $R$ removes the circle, leaving the desired
ordinate. Crop the isolated horizontal cut to read its point.
The radius-$R$ circle about that point cuts the preceding arc
in isolation there. Otherwise that arc locally lies on the
circle by analyticity and its normal offset is constant,
contradicting isolation. The normal direction recovers $t$.
These are the [whole-arc operations](../../Pptc/Defs.lean#L438).
The needed square roots also follow from
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
[Lean], for nonzero polynomials over $P$ of degree at most ten.
Inverting a primitive generator in a supplied input basis uses
only field arithmetic. $\square$

**Odd subsets.** In the subset assertion odd cardinality gives
the individual projective square even at the original generator.
Modulo column scalars all $D_{1j}$ now agree in square class
by (1), so their odd product has that same class. In fact for
a fixed $j$ normalize $D_{ij}$ by its column norm. It is square
in $B(\alpha_i)$ and belongs to $\mathbb Q(\alpha_i,\beta_j)$.
The only possible discrepancy is the helper sign character
of $S_{m-1}$, again killed by taking the odd-degree norm in the
input direction. This gives the individual identity over $KF$.
Even subsets need only (1), which already suffices for (2).
This distinction is important for even $m$.

**One exact pair test.** Set $J=\mathbb Q(\beta_1+\beta_2,
\beta_1\beta_2)$ and $Q(X)=(X-\beta_1)(X-\beta_2)$.
Existence of *any* mixed relation is equivalent to
$$
                 Q(\alpha)/N_{KJ/J}Q(\alpha)
                      \ \in (KJ)^{\times2}.                    \tag{1a}
$$
Indeed with $j=2$ multiply (1) by
$((X-\beta_1)/\prod_i D_{i1})^2$ to get the normalized
product over $KB$. For descent take a square root there. It transforms
by a sign character of $\operatorname{Gal}(B/J)$, acting
trivially on $K$. Its norm down to $B$ transforms by the
same character raised to $n$, but this norm is one of
$\pm(N_{KJ/J}Q(\alpha))^{(1-n)/2}$ in $J$. Odd $n$ forces
trivial character. The converse follows by comparing two
rows. This uses a degree-$n\binom m2$ algebra, avoiding
both normal closures. With a successful square root one
can transport the pair identity to $(1,j)$, divide by the
normalized first linear factor and use (1) directly.

## 2. Both complete products can fail as strongly as possible [proof-review]

**Theorem.** Fix *any* totally real monic $h\in\mathbb Q[X]$
of degree $m=2k$, $k\ge5$, with group $S_m$. Write $F,B$ for
its root and splitting fields as above. Given any finite set
$S_*$ of rational primes, there exist infinitely many totally
real $S_n$ fields $K$ with a generator $\alpha$, $n=2k-1$,
having all the following properties.

* $K$ has odd squarefree field discriminant, splits completely
  at $S_*$, and $N$ is disjoint from $B$. We may require
  disjointness from any additional fixed finite Galois extension.
* $\alpha_i>\beta_j$ for all pairs, both complete products
  $\prod_j D_{ij}$ and $\prod_i D_{ij}$ are squares in the
  respective **root** fields, and every $D_{ij}$ gives an
  everywhere unramified or trivial quadratic extension of
  $\mathbb Q(\alpha_i,\beta_j)$, split above $S_*$.
* Over $NB$ the only products that are squares are sums of
  whole rows and whole columns in the binary notation of §1.
  In particular
  $$
       [NB(\sqrt{D_{ij}}:i,j):NB]=2^{(n-1)(m-1)}.               \tag{3}
  $$
  The same degree holds after adjoining to $NB$ any normal
  algebraic extension $U/\mathbb Q$ containing $B$ but not $N$.

This gives an explicit obstruction to trying to deduce (1)
by combining complete products and local data. The quantifiers
are $h,S_*$ first, then $K,\alpha$. Neither an adaptive change
of generator nor selection of a new helper after seeing $K$
is excluded. The finite list cannot depend on the resulting
input. In particular this is consistent with
[Global Factors §7.2](Wall-Global-Factors.md).

**Cosines.** For example use $h=C_m+cC_{m-1}$, $C_0=2$,
$C_1=X$, $C_{r+1}=XC_r-C_{r-1}$, with $c=B_0/A_0$ as in
[Audit of Sine Settings §5](Audit-Sine-Settings.md)
[proof-review]. Here $A_0$ is a power of a prime dividing
$2m-1$ and $0<B_0<A_0$ is odd, prime to $mA_0$ and divisible
by all other prime divisors of $2m-1$. That argument supplies
$S_m$ and odd squarefree field discriminant also on the helper
side. Alternatively the theorem just requires $S_m$ and total
reality. The roots are individually accessible, since
$2\cos(m\theta)=-2c\cos((m-1)\theta)$ has a crossing in each
successive interval cut out by $j\pi/m$. The signs alternate
at the endpoints, so degree gives exactly one per interval,
and $2\cos\theta$ reads the shift. These are scaled and
translated [sine graphs](../../Pptc/Defs.lean#L260).
Thus this uses a real, drawable, sufficiently large helper.
Disjointness alone was never an obstruction to the drawing.

## 3. A pencil with the two norms built in [proof-review]

Write $c=[X^{2k-1}]h$. Choose rational polynomials
$$
   P=X^k+\tfrac c2 X^{k-1}+\cdots,\qquad
   A=-\tfrac12\prod_{\nu=1}^{k-1}(X-r_\nu).
$$
Here $P$ is a polynomial, distinct from the notation for the
PowerPoint field. Require $E=h-P^2$ squarefree of degree
$2k-2$ and coprime to $h$. These conditions are open and
possible. The coefficient of $X^{k-2}$ controls the degree.
Away from roots of $h$, a double zero prescribes the value
and derivative of $P$ up to two choices, imposing two conditions
with one point moving. Avoiding roots of $h$ needs just finitely
many further exclusions.

Take a parameter $s\ne0$ and put
$$
        g=P+s^2 A,\qquad f=(h-g^2)/s^2
              = E/s^2-2PA-s^2A^2.                              \tag{4}
$$
Then $f$ is monic of degree $n$, and at its roots and those
of $h$ the products are exactly
$$
        h(\alpha_i)=g(\alpha_i)^2,\qquad
        -f(\beta_j)=(g(\beta_j)/s)^2.                           \tag{5}
$$
The sign uses odd $n$. The important requirement is that
**one ratio still be nonsquare in the splitting field**.

On the smooth curve $C:y^2=h(x)$ take $T=(y-P(x))/A(x)$.
Work first over algebraically closed constants of characteristic
zero. Take $A$ general, with roots avoiding $Eh$. The $2k-2$
points over the roots of $A$ are simple poles. At the two
infinities the expansion on the positive sheet has
$y-P=E/(y+P)$ of pole order $k-2$, so $T$ has a simple zero.
On the negative sheet $T$ has a simple pole. The other zeros
are simple by the choice of $E$. Thus $\deg T=2k-1$, unramified
over $0,\infty$.

Every other branch value can be taken simple with a single
ramified point. At a root of $h$, $y$ is a parameter and
$T$ is unramified. For a finite nonzero value $t$ off these
points, contact is the order of $P+tA-y$ in $x$. Order at
least three at a point prescribes three jets of $A$ with
the point and $t$ moving. Two double contacts prescribe four
jets with two points and $t$ moving. The two $x$ values must
be distinct since $y=P+tA$. In either case the conditions
are independent for fixed points and $t$ by interpolation
using degrees through $k-2\ge3$. Their images are not dense.
This leaves a nonempty open of choices of $A$, even after
fixing $P$. The branch count is $2(k-1)-2+2n=6k-6$ by
Riemann–Hurwitz.

The cover is connected and its branch permutations are
transpositions. They generate since the projective line has
no connected nontrivial unramified cover. The graph of these
transpositions is therefore connected and the group is $S_n$.
Base change by $T=s^2$ does not reduce the group, since
the quadratic extension ramifies at zero while the splitting
field there is unramified. The marked sheet after base change
is the function field of $C$ with $\sqrt T$ adjoined,
and the $x$ polynomial is precisely (4).

Fix two different roots $b,b'$ of $h$. In the function field
of $C$, $(x-b)/(x-b')$ has even divisor but is nonsquare.
Indeed a rational function of $x$ becoming square upon adjoining
$\sqrt h$ has class either trivial or $h$, and the two odd
places give neither class. This ratio stays nonsquare on
adjoining $\sqrt T$ since $T$ has simple zeros. Its square
root gives an unramified quadratic extension of that marked
sheet. It cannot be inside the $S_n$ splitting field over
the $s$-line. The only quadratic extension there over the
marked sheet comes from sign on $S_{n-1}$. At a simple branch
transposition choose an unmoved sheet as marked sheet.
The sign extension ramifies there. This proves the required
nonsquare even with algebraically closed constants.

The geometric argument fixes the columns pointwise. To
permute them, apply the nonsquare conclusion to **every
pair** and use the arithmetic group
over $\mathbb Q(s)$, which is $S_n\times S_m$ on the two root
sets by geometric $S_n$. Any mixed relation there gives all
rectangles. By the column norm (5) and odd $n$ these make
each same-row ratio square, a contradiction. The $n+m-1$
independent row and column relations are thus the entire
kernel. Elementary square-class theory gives (3) generically.

## 4. Simultaneous arithmetic specialization [proof-review]

Include in a finite set $S$ the requested primes, 2, the
ramified primes of $B$ and of any fields to avoid, all
denominators of $h,P$, and the primes where $h$ or $E$ loses
degree or separability. This choice precedes $A$.

Choose the $r_\nu$ to be distinct rational squares above all
the $\beta_j$ in the real order, integral outside $S$ and
sufficiently large in absolute value at every prime of $S$.
We may take squares of positive integers prime to $S$ divided
by a common sufficiently high even power of the product of
$S$. The resulting choices are Zariski dense in the ordered
root space, so the open requirements on $A$ can all be met.
At each such prime $h(r_\nu)$ is a square in $\mathbb Q_p$,
since it is $r_\nu^{2k}$ times a unit arbitrarily close to 1.
Also every $r_\nu-\beta_j$ is square in its local root field
by proximity after dividing by $r_\nu$. At 2 take the error
strictly smaller than $|4|_2$.

**At the real place and $S$ take $|s|$ large.** At every
$r_\nu$ the two local branches $y=\pm\sqrt{h(x)}$ give
simple solutions near $r_\nu$ of $A(x)=(y-P(x))/s^2$ by
the implicit function theorem or Hensel lifting. These
are $2k-2$ distinct roots in the base completion. The last
one lies there too and is asymptotic to $s^2/4$ by the
coefficient of $X^{n-1}$ in (4). Thus all input roots are
real above every shift, the input splits at $S$, and the
differences are squares locally over the shift field
at $S$, including for the large root.

**Every other place has even valuations for the differences,
without further conditions on $s$.** Fix $p\notin S$ and
extend the valuation normalized by $v(p)=1$. The $\beta_j$
are integral and pairwise distinct in residue. For integral
$\alpha_i$, at most one $D_{ij}$ can have positive valuation.
By (5) that factor then has the valuation of $g(\alpha_i)^2$,
even in the integer normalization of its own field. For a
pole of $\alpha_i$, $v(s)=0$ is impossible by integrality
of the monic polynomial. If $v(s)\ne0$, the coefficient of
$X^{n-1}$ in (4) has valuation $-2|v(s)|$, using the unit
leading coefficients of $E$ and $A$ respectively. Every
lower coefficient has valuation at least this large.
At a pole the two highest terms must tie. Thus
$v(D_{ij})=v(\alpha_i)=-2|v(s)|$, still even after
renormalization. At odd primes this gives an unramified
or split quadratic extension. All real places split by
positivity.

**Keeping the field discriminant squarefree.** The
degree-$n$ homogeneous form associated to $h-(P+tA)^2$
has $n$ distinct projective zeros at $t=0$ (including
infinity). For finite $t\ne0$ it has at most one double
zero and no worse multiplicity by §3. A root of $h$ at
which $P+tA$ vanishes is simple since $h$ is separable.
These assertions for all finite $t$ persist outside
finitely many primes. For example the projective
discriminant in $t$ has only simple zeros in characteristic
zero, as each branch is simple, with a single ramified
point and $A y\ne0$ there. Retain its degree and
separability and exclude primes $\le n$. A triple or two
doubles would force a multiple discriminant zero by
the corank of the resultant matrix. Also retain separability
of $A$ and coprimality with $hE$.

At each of the resulting finitely many new exceptions
outside $S$ require $s$ sufficiently close to zero.
There the binary form of $E$ in degree $n$ has simple
reduction including its one point at infinity. Hence the
field is unramified. At all remaining primes with $s$
integral, the multiplicity statement applies directly.
Inertia can only exchange the pair above a double zero,
by lifting the coprime factors over unramified constants,
using the reciprocal chart if necessary. At a remaining
prime with $|s|_p>1$, both points over each root of $A$
are unramified and distinct on $C$ in reduction, since
$h$ is a unit there. Lift the equation
$A=(y-P)/s^2$ at these points over unramified constants.
The last root is unramified as well. Thus any nontrivial
finite inertia is a transposition at an odd prime. The
corresponding local algebra has just one ramified quadratic
factor and has discriminant exponent one.

Finally use [Hilbert irreducibility with weak approximation,
Serre §§3.3–3.5](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
for the finite Galois extension obtained by adjoining the
two root sets **and all the square roots** over $\mathbb Q(s)$.
The exceptional specializations losing group form a thin set.
The finitely many real and finite open conditions above can
be imposed simultaneously outside it. Exclude zeros, poles
and collisions. The specialized group preserves (3) and
$S_n\times S_m$ on the two sets of roots. Alternatively the
disjointness requirements follow from splitting at the
ramified primes of the fields to avoid, since an intersection
would be unramified at every finite prime. Repeating with
earlier normal closures on the avoidance list gives infinitely
many different fields. This proves the arithmetic assertions.

## 5. Persistence and the precise scope [proof-review]

Let $M_0=NB(\sqrt{D_{ij}}:i,j)$ for a specialization above.
By (3) the sign subgroup $V$ over $NB$ consists of *all*
binary matrices with even row and column sums. The conditions
follow from (5) and their common dimension is $(n-1)(m-1)$.
The matrices supported on the four corners of rectangles
span $V$. Conjugation acts by row and column permutations.

For $U$ as in §2 the image of the absolute Galois group
over $U$ in $\operatorname{Gal}(M_0/\mathbb Q)$ is normal,
fixes the columns and acts on the rows through a group
containing $A_n$. Indeed its projection on $S_n$ is a
nontrivial normal subgroup. Commuting this image with $V$
recovers $V$. On a fixed column pair the sum of a rectangle
and its translate taking row pair $\{i,k\}$ to $\{j,k\}$
is the rectangle on $\{i,j\}$. Thus $V$ is in the image,
and (3) persists over $NU$. This covers the solvable closure
of $B$ and arbitrary further normal preparation that has
not already supplied $N$. It makes no normality assumption
about $P$ or $P(i)$.

In particular a projective individual square over $KF$
would give a rectangle relation over $NB$, impossible here.
Even a proper subset product up to a column scalar fails.
Equivalently these examples give everywhere unramified
elementary abelian extensions over $NB$ of rank
$(n-1)(m-1)$, completely split over the specified primes
and at infinity.

**Comparison with literal squared input.** Take rational
$b$ strictly between the two sets of real roots. With
$u_j=1/(b-\beta_j)>0$ and $t_i^2=\alpha_i-b$,
$$
                    1+u_j t_i^2=D_{ij}/(b-\beta_j).
$$
Allowing all $\sqrt{\alpha_i-b}$ still cannot turn a mixed
product of the $D_{ij}$ into a square. Any such product
would already have class over $NB$ in the span of the
$\alpha_i-b$. This span is fixed by the column group.
The difference between the matrix and a column transposition
would therefore be a relation. Choose two columns with
nonconstant difference. Their difference repeated on those
two columns and zero elsewhere is mixed, impossible for
$m>2$. Column scalars cancel on rectangles. Thus even on
the separable input $f(T^2+b)$ the positive metrics above
lack the individual projective identity. This last input
has degree $2n$ and repeated squared labels. There are $n$
distinct squared labels, and reading their positive square
roots would suffice. The degree-$n$ theorem itself uses
the freely chosen generator version. It does **not** rule
out §10 for a prescribed center with all squared labels
distinct, or even another orbit for the very same input.

## 6. Exact check of the obstruction [exact] and local justification [proof-review]

[Replay](scripts/WALL_cosine_square_products.py) with python-flint.
Here $m=12$, $n=11$, $c=1/23$, $h=C_{12}+cC_{11}$ and
$P=X^6+cX^5/2+1$. Put
$$
 L=16\cdot23\operatorname{disc}(23h),\qquad
 r_i=(i+1/L)^2\ (3\le i\le7),\qquad s=10^{12}+L^{-18}.
$$
Use (4). The script verifies (5), the full input support
$0,\ldots,11$, and two real zeros around each $r_i$ by
opposite signs at $r_i\pm1$ versus $r_i-g(r_i)/g'(r_i)$.
The eleventh is to the right by monicity. The binary
discriminant of the pencil in $t$ has degree at most 40
by homogeneity. Interpolation at 41 nonzero integers gives
degree 30 with the correct nonzero value at zero. Reduction
of its primitive part modulo $1000003$ retains degree and
is squarefree. This checks the branch count separately
from the specialization.

Here are details enabling the specialization to be checked
without factoring a large input discriminant.

* At $p\mid L$ put $l=v_p(L)$, $U=L^2X$,
  $w_i=(1+iL)^2$, $V=\prod(U-w_i)$,
  $H_*=L^{24}h(U/L^2)$, $P_*=L^{12}P(U/L^2)$ and
  $q=2/(s^2L^2)$. The local equations are
  $W^2=H_*(U)$ and $V(U)=q(P_*(U)-W)$.
  At $w_i$, $H_*(w_i)$ is a square unit, by congruence
  to $w_i^{12}$ modulo $p^l$ with $l\ge4$ at 2.
  Start with either square root. The residual valuation
  is at least $34l$. The derivative of $V$ has valuation
  at most $4l+7v_p(2)$ by the checked product of differences.
  The Jacobian determinant has valuation at most
  $4l+8v_p(2)$ since the terms with $q$ have higher
  valuation. Hensel's inequality holds strictly.
  The displacement has valuation at least $34l-(4l+8v_p(2))$,
  greater than the pairwise separation valuations including
  those between opposite signs. Thus the ten points are
  distinct, with distinct $U$ since $W$ is determined by $U$.
  Each $U-L^2\beta_j$ differs from $w_i$ by valuation at
  least $l$, using $v_p(\beta_j)\ge-l$ by the monic equation.
  Upon division by $L^2$ this gives local squares. Finally
  $v_p([X^{10}]f+s^2/4)\ge-12l$ by the script. The last
  root, from the trace, differs from $s^2/4$ by valuation
  at least $-12l$, enough also after subtracting $\beta_j$.
* Primes of the numerator of $s$ avoid the discriminant
  and leading coefficient of $E$, giving the simple binary
  reduction at $t=0$. Elsewhere outside $L$ and this
  numerator, write $F_1$ for the integral numerator of $f$.
  Its leading coefficient is a unit. The gcd of the value
  and first derivative at zero of
  $\operatorname{Res}(F_1+Z,F_1')$ has no prime support
  left here. The derivative is computed by finite
  differences through degree ten. If $F_1,F_1'$ had gcd
  of degree at least two in reduction the Sylvester matrix
  would have corank at least two, killing both quantities.
  Thus §4 applies also to this concrete specialization.
  The pole argument outside $L$ needs the unit leading
  coefficient of $E$ only at primes of the numerator of $s$.
* Reduction modulo 17 is irreducible. Consequently the
  inertia argument of §4 gives $S_{11}$, since the
  transpositions generate a transitive group by absence
  of a nontrivial everywhere unramified extension of
  $\mathbb Q$. The helper has $S_{12}$ by the cited cosine
  argument and the splitting at primes of $L$ gives
  disjointness.
* At 151 the two squarefree factorizations have degree
  patterns $(1,1,9)$ and $(1,1,3,7)$. Both splitting
  fields therefore have odd residue degree. At the
  input root 106 the differences from helper roots 105
  and 13 have opposite quadratic characters. Their ratio
  stays nonsquare in the compositum since the residue
  extension has odd degree. This last check is essential.
  A nonsquare in just the prime field could otherwise
  disappear. By §3 this one failure proves (3) for the
  specialization, of rank $10\cdot11=110$.

## 7. Decision

**Completed in scope.** A proper subset can replace all
individual witnesses. There is no inference to such a subset
from both full norms, even with all the extra conditions of
§2. In particular a nonzero unramified character in this
construction can persist after all the allowed normal
preparations in §5. The calculation does not contradict a
descent using an actual quadratic tower with special
ramification as in [Relative Offsets](Wall-Relative-Offsets.md).

**Keep the prescribed input first.** The proof builds bad
inputs for a fixed helper. Reversing that quantifier has no
justification. For a proposed completion of a given input
one can now accept even a proper subset product provided
the helper is available and the hypotheses of §1 hold.
A direct way to target this is to work over the field of
an unordered pair of shifts, allowing the coefficient
choice to distinguish that pair. A rational identity in
the full helper polynomial treats all shifts alike. No
method of obtaining the pair identity for an arbitrary
input is established here.

## 8. Starting from a prescribed input at 2 [proof-review]

There is a more direct test of that proposed pair construction.
Keep the input fixed. Try a rational expression of bounded
degree in a cosine root for the positive setting, allowing
all the coefficients and the frequency to depend on the
input. Test whether the pair ratios can survive at 2 even
when the two sets of labels have distinct reductions. If
they cannot, this rules out a class of formulas across all
frequencies for the actual prescribed setting, independently
of the reverse construction above. Check the obstruction
modulo 4 over the unramified quadratic ring within one hour,
including cases of two residues, a nonunit setting and a
successful rescaling. A third residue in the prohibited cases
would disprove the calculation.

### 8.1. Three input residues suffice

Work in a finite unramified extension of $\mathbb Q_2$.
Suppose $t_i$ are integral with at least three distinct
residues, $u\ne0$ and for some scalar $\lambda\ne0$ all
$$
                      \lambda(1+u t_i^2)
$$
are squares in this field. Then
$$
                         |v_2(u)|\ge2.                         \tag{6}
$$
Indeed normalize $A+BT^2=\lambda(1+uT^2)$ by dividing by
a square so $A,B$ are integral and at least one is a unit.
This works because the minimum valuation occurs as the
valuation of an actual value, by distinct residues, hence
is even. Write
$$
               A=a^2+2c,\qquad B=b^2+2d
$$
integrally using the perfect residue field. A square root
at $t_i$ reduces to $a+b t_i$ and therefore its square is
congruent to $(a+b t_i)^2$ modulo 4. Thus
$\bar c-\bar a\bar b T+\bar d T^2$ vanishes at three
residues. Every coefficient must vanish. In particular one
of $a,b$ is even and the corresponding $A$ or $B$ is
divisible by 4. This proves (6). The argument requires no
global symmetry group. It applies to any projective solution
in the input algebra over the helper if the local compositum
is unramified. The same proof works for three distinct
projective residues with primitive homogeneous representatives.

In particular let a prescribed monic polynomial be integral
and separable modulo 2, of degree at least three. All its
roots lie in an unramified extension locally by simple
lifting. Every rational center integral at 2 preserves these
distinct residues. The input can be specified first.
For the adjacent cosine $h$ of §2, **all** $m$ shifts have
distinct reductions. Indeed in characteristic two the pullback
by $X=z+z^{-1}$ after clearing powers is
$(z+1)(z^{2m-1}+1)$. The double root at 1 is simple in $X$
since $X=(z+1)^2/z$ there. All others pair off simply.

Let $u=R(\beta)$ with $R=U/V$ rational over $\mathbb Q$,
$\deg U,\deg V\le d$, $m>2d$. If numerator and denominator
have equal minimum coefficient valuations, some conjugate
of $u$ is a unit. After common normalization at most $2d$
residues can be zeros or poles. More generally normalize the
two polynomials separately. At a surviving label the
valuation of $u$ is the **difference** of the two minimum
valuations. The projective identity over $F$ must hold on
that conjugate. Hence the minima must differ by at least
two. In particular **every** primitive positive setting
of this shape with equal minima or minima differing by one
fails, even if the rational coefficients are chosen after
the polynomial. For example the direct settings $2+\beta$
and $1/(2-\beta)$ fail for every such frequency.

### 8.2. Both sides can change generators

Suppose the row and column labels in §1 are viewed
projectively over the unramified local field. If in some
common projective coordinate each set has at least three
distinct reductions, **no mixed product can be square in
$NB$**. We assume here that $NB$ is unramified at 2.

Indeed §1 would give all the ratios (1). Use a projectivity
over the local integers with unit determinant to send three
columns with distinct reductions to $0,\infty,1$. Such a
matrix exists by taking the first two primitive vectors as
basis and then rescaling by units. This preserves distinct
reductions. Ratios of linear forms change by column scalars
only. In the new coordinate the rows $x_i$ therefore satisfy
$x_i=c\,t_i^2$ and $x_i-1=c'\,w_i^2$ for two common scalars.
When $v_2(c)$ is odd there are only the two reductions
$0,\infty$ for $x_i$. Otherwise absorb an even power of 2
to make $c$ a unit. Then the $t_i$ have at least three
projective residues by injectivity of squaring in the
residue field. The second square violates (6) with $u=-c$.

Thus choosing **any** primitive generators on both sides
that each retain three reductions cannot rescue this pair
test. In fact the exclusion of mixed products persists over
$NU$ for **any** normal $U$ as in §2, even ramified at 2.
Indeed if the relation space over $NB$ is contained in the
span of rows and columns, its orthogonal complement, the
sign subgroup over $NB$, contains every rectangle. These
rectangles survive by exactly the commutator argument of §5.
This uses neither full norm. No such conclusion for arbitrary
nonnormal preparations follows from this argument.

**Check [exact].** The [replay](scripts/WALL_cosine_square_products.py)
enumerates the 216 ordered coefficient pairs modulo 4 in the
unramified quadratic ring with both entries nonzero modulo
4 and at least one unit. Exactly 63, 99 and 54 pairs allow
zero, one and two finite residues respectively. None allows
three. The control with second coefficient zero modulo 4
allows all four. The script also checks the rescaling below
modulo 16 on rational integers.

**Scope and escape.** The theorem in §2 deliberately splits
the input at 2, so it is not explained by §8. For any fixed
integral input and locally integral conjugates of $u$, replacing
$u$ by $8u$ makes all $1+8u t_i^2$ squares locally by Hensel,
even in the local input algebra. It preserves real positivity,
primitivity and degree. Thus §8 gives a concrete rejection
test for the direct cosine proposal and an inexpensive way
around that local test. It does not give the missing global
witness. In particular the sufficient class of *fields*
split at 2 is still open, as are generators whose labels
coalesce and choices after scaling.
