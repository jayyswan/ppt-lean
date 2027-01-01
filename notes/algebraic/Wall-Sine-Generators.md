# Changing the generator for a sine crossing

2027-01-01 UTC · Codex (GPT-6) · Full $P$ · Front 5

**Results.** The cheap nonlinear change is in §4. Recover the
generator from the input coefficients by a quartic and arithmetic,
then draw the two sines. This handles a special family of odd-degree
inputs. The degree-83 test forces a departure from linear fractional
changes with up to nine extra degrees. It uses an existing field
in a new presentation. The general descent proof in §§3,5 still
requires existence, and §6 shows why existence fails under natural
uniform bounds. In particular §6.4 treats arbitrary generators and
arbitrarily long number-field towers of bounded step degree.
Paper results are [proof-review]. The checks are
[exact](scripts/WALL_sine_generators.py).

## 1. Aim and decision tests

Given a rational polynomial $f$ with a prescribed real root $\alpha$,
find a new generator of its root algebra satisfying the two-frequency
equation of [Hidden Crossings §5](Wall-Hidden-Crossings.md). The
coefficients of the change and of the drawing have to be available
before acquiring $\alpha$. In particular, a dimension count after
splitting $f$ would not be a construction.

Test both directions. In the **forward** direction take $z=Z(x)$
on the input roots. In the **reverse** direction take $x=R(z)$
on roots of the equation to be drawn. A low degree in one direction
need not mean a low degree in the other. In either case test for
uniqueness by comparing two presentations over $\mathbb C$. If
there is rigidity even without knowing the settings, descend them
and construct the actual crossing. An uncontrolled family of
different presentations would defeat that recovery. Also try to
obstruct a forward presentation by imposing several different
local ramification indices at one prime. If rigidity holds this
can affect **all** preparations of the specified type, even
transcendental ones. If the settings can avoid descent the local
test alone is insufficient, as in
[Available Factors §9](Wall-Available-Factors.md).

For a positive test take a quadratic in the tangent half-angle
coordinate as readout, with no requirement that the
forward transformation be linear fractional. Check a proof of
separation from every low-degree forward generator, and run
a coefficient-only recovery on a concealed rational image.
For the negative test check the local root-count argument
including exponents coincident in the residue field. A failure
of the local determinant, the reconstructed support or the
readout invalidates the corresponding proof step. One hour of
compute at most, no census or first-degree claim.

## 2. A pair of frequencies from a Möbius equation [proof-review]

First use the following subfamily with no constant term
$$
           z^m=M(z),\qquad
           M(z)=a\,\frac{z-b}{1-\bar b z},\qquad
           |a|=1,\quad b\ne0,\quad |b|\ne1,\quad m>1.       \tag{1}
$$
With $a=e^{2i\beta}$ and $z=e^{2it}$ the equation becomes
$$
    \sin((m-1)t-\beta)
       = |b|\sin((m+1)t-\beta-\arg b).                    \tag{2}
$$
Indeed multiply $z^m(1-\bar b z)-a(z-b)$ by
$e^{-i((m+1)t+\beta)}$ and divide by $2i$.
There are no zeros of the denominator on the unit circle.
The graphs in (2) are single translated and scaled sines,
including when $m$ is even. Use $t$ in one period of $z$
and avoid a period endpoint by shifting the interval. See
[Front 5 §§1.1–1.2](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean#L270). All constructions below
are for $P$, with algebraic outputs in $P_{\rm Alg}$.

## 3. Recovering the full two-frequency drawing [proof-review]

In fact the following result uses **both arbitrary frequencies
and a constant**. It is independent of the two-pole lemma in the
previous note. The very large threshold makes the proof uniform.
Section 5 gives a sharper result for (1).

Write $z=e^{i\theta}$ and let
$$
  F(z)=A z^{2p}+B z^{p+q}+E z^p+
                    \bar B z^{p-q}+\bar A,\qquad
           0<q<p,\quad A\ne0,\quad E\in\mathbb R.            \tag{3}
$$
This is $z^p$ times the real expression in the two-frequency
drawing. Call it nondegenerate if $E\ne0$ or $|A|\ne|B|$.
A **forward** presentation of a squarefree $f\in\mathbb Q[X]$
of degree $n$ is a rational function $Z$ of degree $d$ such that
$F(Z(x_i))=0$ for every root $x_i$ of $f$, with the $Z(x_i)$
finite and distinct. Require $|Z(x)|=1$ on the real projective
line. A **reverse** presentation is a rational function $R$ of
degree $d$ and a choice of $n$ different zeros $z_i$ of $F$
such that $x_i=R(z_i)$. Require $R$ real on the circle and the
lift of the prescribed real root to be on the circle. Equivalently
one can test that last condition after recovering $R,F$. Maps and
coefficients may at first be arbitrary complex numbers. In both
cases the correspondence gives a change of generator on the
chosen slots. The fractions are reduced.

**Theorem 1.** Take $C\ge1$, $p\le Cn$, $L_0=\lceil4096Cd^2\rceil$
and $n>L_0^{24}$.

1. Every forward presentation has its map determined up to
   $Z\mapsto cZ^{\pm1}$ at fixed $d,p,q$. After imposing
   $Z(x_0)=1$ at a rational $x_0$, its coefficients belong to
   one extension of $\mathbb Q$ of degree at most two. This does
   not require nondegeneracy.
2. For reverse presentations suppose also $n\ge 7(2p)/8$,
   (3) is nondegenerate, and no nonidentity $z\mapsto c z^{\pm1}$
   fixes $R$. The pair $(R,F)$ is determined up to
   $z\mapsto c z^{\pm1}$ and scalar on $F$, at fixed $d,p,q$.
   Its normalized coefficients lie in a solvable extension of
   $\mathbb Q$.
3. In either case the prescribed root is constructible from $f$.
   The existence test and preparation involve no unconstructed
   roots of the input as settings. The bounds allow $d$ to
   increase with $n$.

The point of the theorem is that one need only show **complex
existence with the real drawing conditions** in these ranges.
It does not assert existence. There is a forward obstruction in
§6. Both directions require all input slots, as happens e.g.
for one root of an irreducible polynomial over the settings.

### 3.1. A bound on common zeros

Here is the main estimate. Work on a smooth connected projective
complex curve of genus $g\le d^2$. Let $U,V$ have positive
degrees at most $d$ and be multiplicatively independent modulo
constants. Let $F,G$ have support contained in
$\{0,p-q,p,p+q,2p\}$ with both endpoints present. There is no
reality requirement. Under the numerical hypotheses of Theorem 1
and $2p\ge n$, the number of distinct common zeros of
$F(U),G(V)$ is **less than $n/(8d)$**.

We give the argument since applying an estimate for two units
minus one directly to general (3) would not be justified. The
idea of using a Wronskian to count common zeros is related to
[Corvaja–Zannier, Thm 1](https://ems.press/content/serial-article-files/31918#page=1).
We use the usual divisor and Riemann–Roch conventions of
[Fulton, Ch. 8](https://users.math.msu.edu/users/magyarp/Math419H/Fulton-Alg-Curves.pdf#page=119).

**Wronskian bookkeeping.** Write $L=L_0$ locally in this proof.
Take $S$ consisting of all zeros and poles of $U,V$ and an
extra point $P_0$ away from the common zeros. Put
$\chi=|S|+2g-2\le 8d^2$. The orders of a nonzero rational
function define its divisor. Its height here is its degree
as a map, zero for a nonzero constant. A function with zeros
and poles only in $S$ is an $S$-unit.

The Wronskian of $k$ independent sections of a line bundle of
degree $\ell$ has degree $k\ell+(2g-2)\binom k2$. Indeed the
product and chain rules change the determinant by the $k$th
power of a frame factor and the $\binom k2$th power of a
coordinate derivative. Nonvanishing follows by choosing a basis
of distinct orders at one point and using the Vandermonde
determinant. At each point its order is at least the sum of
the orders of any basis minus $\binom k2$. A common zero of all
the sections contributes at least $k$ by factoring out the
local parameter in the determinant.

We use two consequences.

* If distinct $S$-units $m_i$ have a relation over functions
  with poles bounded by $H P_0$, choose a minimally dependent
  subset **over the constants of the nonzero terms** $a_i m_i$
  in that relation. With $r$ terms, remove the minimum order
  of the terms at each point. They are now sections of a common
  bundle of degree $\ell$ without a common zero. Each has at
  most $H$ zeros outside $S$. At each point of $S$ omit a
  nonvanishing section and use the remaining $r-1$ in the
  Wronskian. These choices differ by scalars. Thus
  $r(\ell-H)\le(r-1)\ell+\chi\binom{r-1}2$.
  Every ratio of two monomials in this subset has height at
  most $(r+1)H+\chi\binom{r-1}2$, since $a_i/a_j$ has height
  at most $H$.
* Suppose the space spanned by $m_i$ times a basis of
  $\mathcal L(H P_0)$ has the full product dimension $N_0$.
  Let an $N$-dimensional subspace vanish at $k$ common points
  outside $S$, and put $c=N_0-N$. Set
  $D_*=\sum_{P\in S}\max_i\operatorname{ord}_P m_i$.
  Then
  $$
               k\le H+(c/N)D_*+\chi(N-1)/2.                \tag{4}
  $$
  Use the Wronskian of the subspace as sections of
  $\mathcal O(H P_0)$ allowing meromorphic poles at $S$.
  At each $P\in S$ order all $N_0$ basis columns by increasing
  monomial order and row reduce the subspace in that order.
  Its $N$ pivot orders are lower bounds on the section orders.
  Omitting $c$ columns costs at most $c$ times the maximum
  monomial order. Summed over $S$ the full column orders
  total zero. The Wronskian has no poles elsewhere, and
  contributes at least $Nk$ at the common zeros. This gives (4).

**Separated exponents.** Suppose every nonzero integer pair
$(i,j)$ with $|i|,|j|\le L$ has $|ip+jq|>L^{12}$. Take all
monomials in $U^p,U^q,V^p,V^q$ with individual exponents from
0 through $L$. With $H=0$, $N_0=(L+1)^4$, these are independent.
Indeed if $(s,t)\ne(0,0)$ is the pair of exponent differences
in $U,V$, the height of $U^s V^t$ is at least
$\max(|s|,|t|)/(2d)$. Invert any nonsingular two-row minor of
the valuation matrix of $U,V$ (integer determinant of absolute
value at least one). Thus even the smallest possible height
exceeds $\chi\binom{N_0}2$, contradicting the first consequence
if there were a relation.

In the first two variables $U^q F(U)$ is a nonzero polynomial
of individual degrees at most two. Its monomial multiples in the
box span at least $(L-1)^2$ dimensions there. The same holds
for $V^q G(V)$ in the last two. The sum of these two ideals in the
box, using the full other pair for each, has codimension at
most $((L+1)^2-(L-1)^2)^2=16L^2$ by tensoring the quotients.
It vanishes at the common zeros. Thus $c/N\le32/L^2$ and
$D_*\le4Lpd$. Formula (4) bounds the count by
$128Cnd/L+64d^2L^4<n/(8d)$.

**Close exponents.** Otherwise there exist $0\le b\le a\le L$, $a\ge1$,
with $|bp-aq|\le L^{12}$, allowing zero. Indeed $p>L^{12}$,
so opposite signs are necessary unless just the $q$ coefficient
is nonzero. In the latter case take $a=1,b=0$. Write
$$
   t=\lfloor p/a\rfloor,\qquad p=at+u,\qquad q=bt+v,
              \qquad |u|,|v|\le L^{12}+L^2 .
$$
Regard $F(U),G(V)$ as polynomials in $U^t,V^t$ respectively,
of degrees $2a$, with coefficients functions on the curve.
These coefficients have a common effective pole bound $D_0$
of degree at most $L^{14}$. Indeed every exponent of $U,V$
left in a coefficient has absolute value at most
$2(L^{12}+L^2)$, on the union of the zero and pole divisors.
In particular the leading coefficients are nonzero. When
$b=a$ some other terms join the leading coefficient, but
distinct powers of a nonconstant function cannot cancel.

Set $J=aL$, $H=L^{16}$. Use $(U^t)^i(V^t)^j$ for $0\le i,j\le J$
times $\mathcal L(H P_0)$, of dimension $h=H+1-g$ by
Riemann–Roch. There are $r_0=(J+1)^2\le4L^4$ monomials.
Independence follows from the first consequence since every
nonconstant ratio has height at least $t$ and
$t>(r_0+1)H+\chi\binom{r_0}2$ by $n>L^{24}$.
Now $N_0=r_0 h$.

Multiply the first equation by the shifts with leading index
$(i,j)$ for every $i\ge2a$ in the box, and the second for
$i<2a,\ j\ge2a$. In each case include all coefficients
$\mathcal L(H P_0-D_0)$, losing at most $\deg D_0$ dimensions.
These products are independent by their distinct leading
indices and injectivity of multiplication by the leading
coefficient. Hence
$$
     c/N_0\le (2a)^2/(J+1)^2+\deg D_0/h\le 8/L^2 .
$$
With $D_*\le2Jtd\le2Lpd$, (4) gives
$k\le L^{16}+32Cnd/L+32d^2 L^{20}<n/(8d)$.
This includes small $q$, small $p-q$ and exact rational
resonances. It finishes the estimate.

### 3.2. From many common zeros to uniqueness

Forward, compare two maps $U=Z(x)$ and $V=Z'(x)$, where the
prime denotes a second presentation. In §3.1 use the projective
line. If they are multiplicatively independent the $n$ slots
contradict the bound. Otherwise equal degrees force
$V=cU^{\pm1}$ by taking divisors.

Reverse, compare $R(z)=R'(w)$ in the product of two lines. It
has bidegree $(d,d)$, no vertical or horizontal components and
at most $d$ irreducible components. On each normalization the
degrees of $z,w$ are equal by multiplicativity of degree. Call
this common degree $e\le d$. The genus is at most $(e-1)^2$
by the arithmetic genus of a bidegree-$(e,e)$ curve (subtract
the Euler characteristic of $\mathcal O(-e,-e)$ from that of
$\mathcal O$ and normalize). Each matching pair of lifts gives
a common zero on at least one normalization. The independent
components therefore account for fewer than $n/8$ of the pairs.
On a dependent component $w=c z^{\pm1}$ again by degrees. There
can be only one such graph by the symmetry assumption. More than
$7n/8$ pairs lie on it.

Write $D=2p$. Substitute this graph in the second equation and
clear negative powers. Two polynomials of the same allowed support
now share more than $7n/8\ge49D/64>3D/4$ distinct roots.
They are proportional. Here are the details, also applicable to
complex conjugates over the rationals in the algebraic sense.
Write $Fh'=Gh$ with cofactors of equal degree below $D/4$.
If $p-q\ge D/4$, compare the constant blocks first to see that
$h,h'$ are proportional. Otherwise the gaps of size $q>D/4$
separate three blocks, of exponents
$\{0,p-q\},\{p\},\{p+q,2p\}$.
A nonzero middle coefficient immediately gives proportionality.
If it vanishes, the two outer blocks of $F$, after stripping
their initial powers, are relatively prime since
$A\bar A-B\bar B\ne0$. Consequently the same multiplier taking
both blocks of $F$ to those of $G$ is polynomial. It must be
constant by the leading degree. This reasoning uses only zero
and nonzero tests preserved by every field automorphism.

### 3.3. Actual preparation in $P$

All uniqueness comparisons work over $\mathbb C$ without any
reality conditions on the second presentation. A field
automorphism of $\mathbb C$ over $\mathbb Q$ can therefore
be used as that second presentation even though it need not
commute with complex conjugation.

Forward normalize $Z(x_0)=1$ by a phase, at any rational $x_0$.
Every conjugate is now $Z$ or $1/Z$. Normalize the fraction
by fixing one nonzero coefficient. The tuple has orbit of size
at most two, so is defined over at most a quadratic field.
Here and below finite orbit implies algebraicity by extending
embeddings via transcendence bases. For the equation substitute
the normalized map into (3), clear denominators and reduce
modulo $f$. Solve the real linear system in the real and
imaginary parts of $A,B$ and in $E$. Keep $A\ne0$. All needed
real coordinates are in $P$.

Reverse, rescale $z$ by a phase so that the leading and constant
coefficients are equal, then divide to make both one. Both
settings are compatible with the circle and (3). The conjugates
of the normalized pair now lie in a single orbit under
$z\mapsto\zeta z^{\pm1}$, $\zeta^D=1$. The coefficients are
algebraic. Over the cyclotomic field, Galois acts on this orbit
commuting with the dihedral action. In detail, on a transitive
orbit of a group $G$ with stabilizer $H$, the commuting permutations
are $N_G(H)/H$ up to opposite multiplication, by looking at the
image of the base point. Hence the splitting field of the
coefficient tuples over the cyclotomic field is solvable.
The same holds over $\mathbb Q$ by including all the tuples.
Taking real and imaginary parts preserves solvability. This uses
the real solvable subfield of $P$ from
[Front 5 §1.1](ledger/FRONTS/engines-and-ppt-primitives.md).

For an explicit recognition algorithm enumerate the algebraic
solutions of the **normalized finite projection** to coefficients,
by polynomial elimination. Unknown lifts may be included as
variables or eliminated by resultants. Impose distinct finite
lifts and images, coprimality and the exact map degree, with
inverse variables for inequations. In the reverse test impose
$E\ne0$ or the nonzero outer determinant and the absence of
a symmetry. The latter is an algebraic constructible condition
by eliminating $c$ in $R(c z^{\pm1})=R(z)$ with the identity
excluded. These conditions use the polynomial coefficient slots,
before testing reality. The projection is finite by §§3.1–3.2
and normalization. In the forward test project only to $Z$.
Test the real conditions on the finite list and use the linear
system above in the forward case. This is an existence algorithm,
with no efficiency guarantee.

Finally cross the two individual harmonics of (3), putting the
constant on one side. Isolate real solutions on the circle by
the rational tangent half-angle substitution, using algebraic
isolation and inverse trigonometric functions only for crop
endpoints. A multiple isolated zero is allowed. Compute $z$ at
the selected crossing by sine and cosine. In the reverse case
evaluate $R(z)$. In the forward case take the monic gcd of $f$
and the cleared equation $Z(X)=z$ over the measured coefficients.
At a correct crossing it is linear by injectivity. Unwanted
crossings can be discarded by testing the recovered root against
the prescribed isolating interval and $f$. All coefficients used
after measurement have real and imaginary parts in $P$.
In particular no general degree-$d$ root operation is assumed.

## 4. A direct nonlinear algorithm for a family in every odd degree from five [proof-review]

The large bound in Theorem 1 is unnecessary for this example.
There is **no search over the hidden parameters**. The cost
of finding them is a single equation of degree at most four,
even when the input degree grows. We test separately whether
the nonlinear step is avoidable.

For an odd integer $n\ge5$ write $U=Y-i\sqrt2$, $V=Y+i\sqrt2$,
$$
 B=n(1+(n-1)s),\qquad C=n(n+1)s,\qquad
 P_s(Y)=\frac{\Re(U^{n+1}+U^n V)
                  +\Im(BU^{n+1}+CU^n V)/\sqrt2}{2Y}.
                                                               \tag{5}
$$
This is a monic polynomial of degree $n$. The numerator is zero
at zero. Take real parameters $0<s<1/(2n)$ and $\lambda\ne0$.
The input is a monic polynomial $f\in\mathbb Q[X]$ with roots
$$
               x_i=y_i^2+\lambda y_i,\qquad P_s(y_i)=0.       \tag{6}
$$
Assume the images distinct. Neither $s$ nor $\lambda$ is supplied
or assumed in $P$. For (5) put $z=U/V=e^{i\theta}$. The numerator
divided by $(UV)^{(n+1)/2}$ has exactly the frequencies
$p=(n+1)/2,q=(n-1)/2$. It is
$$
 \cos(p\theta)+(B/\sqrt2)\sin(p\theta)
 +\cos(q\theta)+(C/\sqrt2)\sin(q\theta).
$$
At consecutive extrema of $\sin(p\theta)$ the signs alternate
since $B-C=n(1-2s)>2\sqrt2$. Thus all $n+1$ zeros are real
on the projective line and simple. Infinity is not a zero.
Deleting $Y=0$ leaves $n$ real roots.

**Recover the settings.** Let $u=\sum y_i$, $c=2n(n-1)$
and write $e_j$ for the elementary symmetric coefficients in
the $y_i$. From (5),
$$
 u=\tfrac12[(n+1)B+(n-1)C],\qquad e_2=-c/2.
$$
Here $u$ is nonconstant affine in $s$ and positive. Each even
$e_j$ is constant and each odd $e_j$ affine in $u$, since the
real part is $2Y\Re U^n$ and the imaginary part contributes
the opposite parity. In particular
$$
             e_3=-\binom{n+1}3 B
                 -\left(\binom n3-\binom n2\right)C .
$$
Its slope is nonzero for $n\ge5$. Compute $D=\sum x_i-c$ and
$T=\sum x_i^2$ by Newton sums of the given polynomial. Then
$$
 \lambda=D/u-u,\qquad
 T=S_4+2\lambda S_3+\lambda^2 S_2,\qquad
 \begin{cases}
 S_2=u^2+c,\\
 S_3=u^3+3cu/2+3e_3,\\
 S_4=u^4+2cu^2+c^2/2+4ue_3-4e_4 ,
 \end{cases}                                                  \tag{7}
$$
where $S_j=\sum y_i^j$. The sixth and fifth degrees cancel
after clearing denominators. In fact
$$
 0=(c^2/2-4e_4+cD+D^2-T)u^2-2u^3e_3+6Du e_3+cD^2.
$$
The leading coefficient is minus twice the nonzero slope of
$e_3$. The equation is always a genuine quartic, including at
$D=0$ (discard any extraneous zero). Real roots are available by
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
[Lean]. Only field operations are needed to recover $s,\lambda$
from a nonzero $u$.

**Test all coefficients.** Retain admissible candidates only.
Compute
$$
    \operatorname{Res}_Y(P_s(Y),X-Y^2-\lambda Y)=f(X)           \tag{8}
$$
as a test, discarding false positives. Equivalently reduce
$P_s(Y)=A_0(X)+A_1(X)Y$ modulo $Y^2+\lambda Y-X$ and compare
the monic normalization of
$A_0^2-\lambda A_0A_1-XA_1^2$ with $f$. For a correct
candidate $A_1$ is invertible modulo $f$: otherwise, at a
root both coefficients vanish and the quadratic divides
$P_s$, contradicting distinct images or separability. Thus
$$
                  Y=-A_0/A_1\pmod f                          \tag{9}
$$
is the actual forward generator, obtained by arithmetic.

Use (9) to transport the specified input interval by refining
it away from poles, or choose the lift by algebraic root isolation
and (6). Draw the two harmonics above with opposite signs and
read $Y=-\sqrt2\cot(\theta/2)$, then $X=Y^2+\lambda Y$.
Discard the extra $Y=0$ before selecting the branch. There is
no need to draw a polynomial of degree $n$.

For prime $n>82$ and $1/s$ prime greater than $2n$, (5) is the
monic version of [Hidden Crossings §6.1](Wall-Hidden-Crossings.md)
[proof-review]. Its Eisenstein argument gives degree $n$ and
its inertia argument gives $S_n$. Every rational $\lambda$
gives a generator since the intermediate degree is at most two
and divides $n$. No group assertion is needed in (7)–(9).

**Why this goes beyond changing two poles.** As a function of
$z$ the map $R(z)=Y^2+\lambda Y$, $Y=i\sqrt2(1+z)/(1-z)$,
has degree two and is unramified at zero with $R(0)\ne R(\infty)$.
It has no symmetry $z\mapsto c z^{\pm1}$. Moreover no nonconstant
rational $Z$ can satisfy $Z(R(z))=c_1z^k$ for $k\ne0$.
The fibre of $R(0)$ contains a second point different from
zero and infinity, which would give an extra zero or pole.

Suppose some forward two-frequency change of degree $d'$ works
on the same slots, with possibly different frequencies bounded
by $Cn$. Compare $z$ and $Z(R(z))$ on the line. If the two
supports differ, §3.1 needs a small adjustment given below.
The two functions are independent by the preceding fibre
argument. Consequently for bounded $d',C$ and all sufficiently
large $n$ this is impossible. In particular the low cost of
(7) hides a forward generator of **unbounded** rational degree.

**Exact test of the nonlinear claim.** With $n=83,s=1/167$
and $\lambda=7$, give (7) only the monic polynomial in (8).
Check all coefficients, (9), its separation on the input
algebra and the support at the crossing. Independently try
to exclude *any* old two-pole presentation of this test with
up to nine extra degrees. A five-term binary form of degree
$n+b$ is annihilated by the product of five Euler factors in
its chart, padding the list of exponents if necessary. The
operator has nonzero top symbol. After applying to $fh$ and
using homogeneity to promote lower derivatives of $f$ to order
five, one obtains a relation between the six fifth derivatives
of $f$ with homogeneous coefficients of degree $b+5$.
The relation is nontrivial: at a covector annihilating the
radial vector all promoted terms disappear, whereas the
top symbol times $h$ survives generically since the chart Euler
field $U\partial_U$ is generically nonradial. A full column
rank at $b=9$ therefore excludes all $b\le9$ by multiplication.
A rank drop alone is inconclusive. This checks strictness below
the large asymptotic threshold.

**Different frequencies in §3.1.** For two arbitrary pairs
$p_j,q_j$ with $n/2\le p_j\le Cn$ the same conclusion holds
with $n>L^{40}$, where here $d$ bounds the degrees of both
functions (use $d=2d'$ in the preceding application).
Classify each pair by the minimum of $|ip_j+kq_j|$ over
nonzero integer pairs of sup norm at most $L$. If both minima
exceed $L^{12}$ use the separated proof without changing
anything else. If both are at most $L^{26}$ use the close
proof independently on each side with its own $a_j,b_j,t_j,J_j$,
and $H=L^{30}$. The pole budget is now $L^{28}$.
The box has at most $4L^4$ monomials. In the independence
argument the ratio height is at least $\min(t_1,t_2)/(2d)$
by the valuation minor, more than $(4L^4+1)H+8d^2(4L^4)^2$.
Each side loses a fraction at most $2/L$ of leading indices.

In the remaining mixed case one minimum is at most $L^{12}$
and the other exceeds $L^{26}$. Use $H=L^{16}$ and the close
box on the first side only, paired with the separated square
on the second. Every distinct monomial ratio has height greater
than $L^{26}/(2d)$, again sufficient. The separated square loses
at most $4/L$ of its indices, the interval at most $2/L$.
As before cover the missing rectangle by taking first all
allowed leading multiples of one equation, then those of
the other on the remaining indices. In either case with close
frequencies $c/N_0\le12/L^2$, $c/N\le24/L^2$,
$D_*\le4LCnd$, $N_0\le 8L^{34}$. Thus (4) still gives
less than $n/(8d)$. This is an asymptotic separation for every
fixed frequency ratio bound $C$, not an exclusion at unlimited
frequencies.

**Replay [exact].** [WALL_sine_generators.py](scripts/WALL_sine_generators.py)
uses only the transformed coefficients on entry to recovery.
For the indicated test the third Newton sum, after clearing
$u^3$, has gcd of degree one with the quartic. This gives
$s=1/167,\lambda=7$ by field arithmetic. Both polynomials in
(9) have degree 41. The script verifies (8), the inverse on
the algebra and the independent expansion of the two harmonics.
Every coefficient of $f$ is nonzero. The chart support is
$0,1,83,84$. The order-five derivative matrix has rank 90
out of 90 at both 1009 and 1013, hence over $\mathbb Q$ and
$\mathbb C$. This is an integer minor certificate via reduction.
Thus no linear fractional change with **any** five exponents
and at most nine extra degrees could have worked here.

## 5. A smaller bound for (1) [proof-review]

Use the definitions of forward and reverse presentation with
$z^m=M(z)$ instead of (3). Put $D=m+1$ and suppose
$$
      m>d,\qquad n>4d,\qquad
      n^3>8\cdot 6^3 D^2 d^2(2d^2+4d).                      \tag{10}
$$
For either direction the entire presentation, including $M$,
is unique up to a rescaling or inversion of $z$. No condition
on the symmetry group of the readout is needed here. The
normalized coefficients require at most a quadratic field
before restoring the real circle.

**Proof.** Compare two presentations on the components of §3.2,
or just on the input line in the forward case. Let $z,w$ have
equal degree $e$ on such a curve. The functions
$$
              u=z^m/M(z),\qquad v=w^m/N(w)
$$
have degree $De$ with zeros and poles on at most $8e$ points.
Here $N$ is the second Möbius map. For the forward case use
$e=d$ on the line. The inequality in
[Corvaja–Zannier, Theorem 1, characteristic zero](https://ems.press/content/serial-article-files/31918#page=1)
bounds the number of common $u=v=1$ points for multiplicatively
independent functions by $6(\deg u\deg v\,\chi)^{1/3}$, using
a weakened constant. Here $\chi$ is the size of the union of
the pole and zero sets plus $2g-2$. Common points lie outside
those sets. Summed over components, $\sum e\le d$ and
$\sum\chi\le 2d^2+4d$ by $g\le(e-1)^2$.
Hölder's inequality and (10) give fewer than $n/2$ points
on all independent components combined.

Some dependent component has at least three common points.
Taking divisors and using equal degrees gives $v=c u^{\pm1}$
and already one common point gives $c=1$. Orders of absolute
value at least $m$ occur exactly above the zero and pole of
the corresponding circle parameter. All other orders have
absolute value at most $e<m$. Thus $w=c' z^{\pm1}$ on the
component. Substituting recovers $N$ from $M$ by the same
change, as an identity. In the reverse case the component
also identifies the two readouts.

Normalize the zero $b$ of $M$ to 1 by $z=bZ$ and replace
$M$ by $M(bZ)/b^m$. Rescaling between normalized presentations
is now trivial. The only possible reversal exchanges the zero
and pole via $Z\mapsto \lambda/Z$ with $\lambda$ the normalized
pole. Thus all normalized tuples form at most two points.
As in §3.3 the tuple descends to degree at most two. For a
real drawing $\lambda=1/|b|^2>0$. Restoring unit radius by
$Z=\sqrt{\lambda}\,z_{\rm new}$ costs only a square root
and amounts to a phase change of the original parameter.
Use (2) and §3.3 to finish. The argument also works over
complex numbers without reality up to that last restoration,
provided the zero and pole of each Möbius map are finite,
nonzero and distinct.

In particular (10) suffices with $d$ growing more slowly
than $n^{1/4}$ when $D=O(n)$. The original expression (5)
has exactly the four exponents $0,1,n,n+1$ with unequal
outer and inner amplitudes, so it fits (1) with $m=n$.

## 6. Obstruction with arbitrary forward generators [proof-review]

**Theorem 2.** Fix any integer $k\ge1$. Choose five distinct
primes $e_j>\max(4,k)$. In every degree $n\ge\sum_j e_j$
there are infinitely many totally real rational $S_n$ inputs
with the following property.

Let a generator $Z$ of the input algebra be given by a polynomial
of degree below $n$ evaluated at the $n$ roots. Allow **any**
such polynomial separating those roots, including reduction of
any rational function modulo the input. Suppose that up to a
common scalar its coefficients belong to some number field of
degree at most $k$, chosen after seeing the input. Then its
$n$ values cannot be nonzero roots of a common nonzero polynomial
with at most five terms. The exponents are arbitrary integers
and the five coefficients can even be complex.

For $k=2$ one can take $5,7,11,13,17$, with sum 53. Here are
three implications.

* A general rational change of generator, even of maximal degree
  in the input algebra, cannot always prepare a sine crossing.
  The same holds with any fixed bound on the total degree of the
  coefficient field of the change. This does not bound a tower
  just by bounding its individual steps.
* By Theorem 1 the same inputs rule out every forward presentation
  in the range there even with **arbitrary** settings, including
  those arising from earlier $P$ operations. Bound (10) gives
  another such exclusion for (1). These are statements about the
  final presentation on the full set of slots. The amount of
  preparation before that presentation is irrelevant.
* The reverse presentations of Theorem 1 and those of §5 with
  $D<2n$ fail on these inputs too. To see this take a finite
  solvable normal extension containing the normalized presentation.
  Its intersection with the splitting field of $f$ leaves at
  least $A_n$ acting, because $A_n$ is perfect for $n\ge5$.
  Thus all slots have equally many distinct lifts to zeros of
  the recovered equation. They have exactly one each since
  there are fewer than $2n$ zeros. Interpolate the lift $z$
  in the input algebra. Every field automorphism over $\mathbb Q$
  sends the presentation to one related by scaling or reversal,
  hence sends the interpolated lift to a scalar multiple of $z$
  or its inverse **in the algebra**. Its projective coefficient
  tuple therefore has degree at most two. Apply the theorem.
  This uses uniqueness of the lifts, not an assumption that the
  inverse map itself has small rational degree.

### 6.1. A local determinant insensitive to frequency collisions

Normalize $v(p)=1$ for a rational prime $p$. Suppose $s\le5$,
$u_i=1+t_i$ are distinct and $v(t_i)\ge\delta>11/(p-1)$.
For distinct nonnegative integer exponents $a_j$,
$$
 v\det(u_i^{a_j})=
        \sum_{i<j} v(t_i-t_j)+\sum_{i<j}v(a_i-a_j)            \tag{11}
$$
when $p>5$. In particular the determinant is nonzero even
when all frequencies coincide modulo arbitrarily high powers
of the prime.

Expand by the binomial theorem and Cauchy–Binet. A summand
indexed by $0\le h_1<\cdots<h_s$ is a product of determinants
of $t_i^{h_j}$ and of $\binom{a_i}{h_j}$. In the first remove
the Vandermonde in $t$. The quotient is integral homogeneous
of degree $W=\sum h_j-\binom s2$. In the second first clear
$\prod h_j!$ and remove the Vandermonde in $a$, again over the
integers, by alternation. At $W=0$ both resulting numerators
are units and the factorials are prime to $p$. For $W\ge1$
the extra valuation is at least
$$
       W\delta-\sum_j v(h_j!)\ \ge\
       W\delta-\frac{W+10}{p-1}>0 .
$$
There is a unique least term. This proves (11).

### 6.2. Five distinct valuations are forced

Choose $p>1+11k\max_j e_j$ also larger than $n+5$.
At $p$ require $f$ monic and congruent modulo $p^2$ to
$$
     \prod_{j=1}^5((X-c_j)^{e_j}-p)\prod_i(X-d_i)
$$
with all centers distinct modulo $p$, filling to degree $n$.
At three other large primes prescribe squarefree reductions
of types $(n)$, $(n-1,1)$ and $(2,1,\ldots,1)$. These force
$S_n$ by [Dedekind's cycle rule](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisapp.pdf#page=15).
Indeed the first gives transitivity, the next double transitivity,
and conjugating the transposition then gives them all. One can
simultaneously approximate any given monic polynomial with
distinct real roots, by choosing large common denominators prime
to the moduli and rounding numerators within their residue
classes. The real simple-root condition is open. This gives
infinitely many required polynomials.

Work over a completion $K$ of the coefficient field of the
normalized generator above $p$, of absolute ramification index
at most $k$. Adjoin roots of unity of orders $e_j$ unramifiedly
and still call the field $K$. For block $j$ put $\pi^{e_j}=p$.
Its extension has degree and ramification index $e_j$ over
$K$ by the valuation of $\pi$, since $e_j>k$ is prime. Substituting
$X=c_j+\pi T$ and dividing $f$ by $p$ gives reduction a nonzero
constant times $T^{e_j}-1$. Hensel lifting gives all $e_j$ roots
in $K(\pi)$. Each generates it by its distance from the center.
They form a single inertia orbit over $K$.

Suppose one sparse equation holds on all generator values.
Normalize away the common scalar. Its coefficients can be taken
algebraic, since this is a nonzero kernel of a matrix of
algebraic powers. Retain only nonzero coefficients and shift
the exponents to start at zero. Extend the chosen valuation.
The generator values on block $j$ are distinct conjugates of
equal valuation $v_j$. If $v_j$ belongs to the value group of
$K$, scale the block by a common element of $K$ to get units.
Their residues agree by total ramification. Divide by the
first unit. The resulting units differ from 1 by elements of
valuation at least $1/(k e_j)>11/(p-1)$. By (11) any $s$ rows
give an invertible matrix on the $s\le5$ monomials. Scaling
the columns does not affect rank. This is impossible.

Consequently $v_j$ has exact denominator $e_j$ relative to
the value group of $K$. All five $v_j$ are distinct. But
for any root of a sparse polynomial the minimum of
$v(c_i)+a_i v_j$ over its terms must be attained twice.
The lower envelope of at most five lines with distinct slopes
has at most four breakpoints. This contradiction proves the
claim, independently of any bound on the frequencies.

**Scope.** Larger coefficient fields with suitable local
ramification can remove this test. For example adjoining a
real $(\prod e_j)$th root of $p$ already changes the value
group in all five directions. It does not by itself supply
a generator. The inputs here are deliberately ramified,
so this argument does not address the squarefree-discriminant
target of the ledger.

### 6.3. Concrete counterexample and determinant check

For a reproducible test of the local construction take $p=401$,
$e=(5,7,11,13,17)$, $k=2$, and centers
$2(j+401i)$ with $0\le j\le4$, $0\le i<e_j$. In this paragraph
index $e$ from zero. Choose an odd prime $r\ne401$ with exactly
one colliding pair of centers modulo $r$. Test the polynomial
$$
                f(X)=\prod_{j,i}(X-2(j+401i))-2\cdot401r.   \tag{12}
$$
Eisenstein at two, separation by endpoint signs, the five
local blocks and one transposition would check the mechanism
without a probabilistic Galois assumption. A failed test would
invalidate this specialization. At 401 the scaled reductions
now have the form $cT^{e_j}-2r$ with $c\ne0$. Split these
separable polynomials by an unramified extension before Hensel
lifting. The block argument is otherwise unchanged. At $r$ the
same argument with the colliding pair gives ramified degree
two and the other roots are unramified. Since 53 is prime,
a transposition and transitivity give $S_{53}$.

For (11) use $1+\zeta^i\pi$, $\pi^5=401$ and $\zeta$ of
order five in $\mathbb Q_{401}$. Take the five exponents
$0,p,p^2,2p^2,p^2+p$. Test the determinant modulo $401^{24}$
in the power basis. The expected valuation is 16, with 14
coming from the frequency differences. A different valuation
would break the collision check.

[Replay](scripts/WALL_sine_generators.py) [exact]. Take $r=131$.
The colliding centers are $2,12840$. All 53 sign brackets pass
and the determinant valuation is exactly 16. No derivative rank
or gcd computation in §4 is needed for this example.

### 6.4. Cost in towers, without bounding the degree of the generator

The obstruction is stronger than a fixed bound on settings.
Use $h\ge5$ blocks at one prime $p$, with **any distinct primes**
$5\le e_1<\cdots<e_h$ of sum at most $n$. Keep the other
congruences and real conditions of §6.2. Suppose a five-term
presentation exists with the projective tuple of the separating
generator in a number field $K$. Write $D$ for the spread of
the exponents (largest minus smallest). For **every** place
of $K$ over $p$ let $a$ denote the absolute ramification index.
At least one of the following holds:
$$
 \begin{split}
 &\text{all but at most four of the primes }e_j\text{ divide }a,\\
 &D\ge p\quad\text{and}\quad 11a e_h\ge p-1.                 \tag{13}
 \end{split}
$$
Indeed each prime not dividing $a$ still gives a totally ramified
block of degree $e_j$ after unramified extension, exactly as in
§6.2. If $11a e_h<p-1$ the determinant argument works on every
one of those blocks. If $D<p$, it works **without** the bound
on $a$: every exponent after translation is below $p$, so all
factorials appearing in the determinant are units and every
positive $W$ costs strictly positive valuation. Either test
forces distinct nonintegral relative valuations on the surviving
blocks, of which there can be at most four. This proves (13).

**Growing total degree.** Put $J=\prod_{j=1}^{h-4}e_j$.
Choose $p>1+11J e_h$. Either alternative forces $[K:\mathbb Q]\ge
a\ge J$, even with unlimited frequencies. Using the first $h$
primes starting at 5 and $h$ maximal gives
$$
                  [K:\mathbb Q]\ \ge\
                    \exp\big(\Omega(\sqrt{n\log n})\big)
$$
on these inputs. Indeed the [prime number theorem for the
$j$th prime](https://mathworld.wolfram.com/RossersTheorem.html)
gives $e_j\sim j\log j$, so the sum grows as
$\tfrac12 h^2\log h$ and $\log J\sim h\log h$. This is the
field degree required for the **change**, even though the
five final coefficients were left free.

**Arbitrary tower length.** More sharply, fix a step bound
$k\ge2$, use five primes $e_j>k$ (and $>4$), and take any
$n\ge\sum e_j$. Allow any tower from $\mathbb Q$ of real
or complex number fields with each relative degree at most
$k$. The final field may contain the projective tuple without
being generated by it. Each local ramification factor is at
most $k$, so none of these five primes can divide $a$.
Consequently a successful tower of length $t$ must satisfy
$$
                   D\ge p,\qquad k^t\ge(p-1)/(11e_5).
$$
The prime is chosen in the input and can be arbitrarily large
**at the very same degree**. In particular for $k=10$ use
$11,13,17,19,23$, of sum 83. For every $n\ge83$ and any
proposed finite bounds on length and frequency depending only
on $n$, there are totally real $S_n$ inputs requiring **both**
bounds to be exceeded if such a tower prepares a five-term
crossing. An unlimited length with bounded frequencies fails,
as does unlimited frequency with bounded length. This covers
generators of arbitrary degree, without any sparsity condition
on the change of generator itself. For a rational expression
over the tower, reduction modulo $f$ preserves its coefficient
field if the denominator is invertible.

A real tower preparing a tangent half-angle generator can append
$i$ in one quadratic step. For $k=10$ the input stays irreducible
over every such tower: the Galois closure of a finite tower has
no prime divisor above ten in its group order, by taking the
normal closures at each step over all previous conjugates.
Thus its intersection with the $S_n$ splitting field leaves
$A_n$ acting for $n\ge83$. A field generator for one prescribed
slot then automatically separates the full orbit. In applying
this observation the sparse relation must hold on that orbit,
as it does if its coefficients too are in the tower.

## 7. Decision

**Completed in scope.** A genuinely nonlinear change can be
found without the root. The degree-83 input has a high-degree
forward formula and a quadratic reverse formula. The two
presentations generate the same number field. This expands
recognition from arbitrary supplied coefficients in that family,
without a claim to newly solve the field itself.

**Abandoned as a general proof.** Preparing a five-term crossing
on the preserved orbit by a tower of degree-ten number-field
steps with either a degree-only frequency bound or a degree-only
length bound fails by §6.4. A change of generator of high rational
degree alone does not avoid that theorem. Increasing the power
of the final sine alone does not avoid it either.

**Still open.** The full toolkit can use large-degree preliminary
steps, including arbitrary radicals, or change the orbit before
the proposed crossing. Even within bounded-degree steps (13)
leaves simultaneous growth of frequency and depth open. The
earlier squarefree-discriminant input reduction in the
[index](ledger/INDEX/20-where-things-stand.md) avoids the
particular high local indices of §6. The new obstruction gives
a reason to distinguish that class from arbitrary inputs.
Neither the local argument nor the low-degree rigidity bound
decides real closedness of $P_{\rm Alg}$.
