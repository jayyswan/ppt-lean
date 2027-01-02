# Review of PR 42 and the cost of moving the marked roots

2027-01-02 UTC · Codex (GPT-6) · Front 5 · Full $P$

**Main result [proof-review].** In §5 a single crossing
constructs a prescribed root in an explicit family of
totally real $S_n$ fields of odd squarefree discriminant
in every degree $n\ge5$. The readout through an extra
quadratic field is essential for this rational equation
in degrees above 34. See §6 for an exact replay. The
main geometric hypothesis of PR 42 fails (§2). Its
determinant method does give a stronger bound on curves
over the arithmetic base (§3). These results do not
settle $P_{\rm Alg}=\mathbb R_{\rm alg}$.

## 1. Decision and tests

The missing step in [Sine Way Around §4](Wall-Sine-Way-Around.md)
is a curve supplying settings over available fields for a
**prescribed** input. The marked readouts must distinguish its
conjugates. Their simultaneous rotation does not change the
root field. First check the geometry in [Sine Settings
Variety](Wall-Sine-Settings-Variety.md), then ask what remains
after removing this freedom.

* If the normalized fourfold has canonical singularities and
  big canonical class, a moving family of rational or elliptic
  curves cannot cover it. Test the actual one-parameter
  scaling orbits and a differential at their endpoint. A pole
  on a resolution disproves (Can5) regardless of numerical
  intersections.
* For twists with alternating or symmetric permutation action,
  test whether cancellation among determinant terms can
  support moving ratios at bounded gonality in unbounded
  degree. A surviving cancellation would invalidate a uniform
  obstruction. A proof going through cancellations would
  decide also the low-degree component question of §7 there.
* Check the local claim about the readout at 2 against a
  bound for sparse roots in the actual residue disk. A
  uniform bound would replace the heuristic for rational
  settings. Distinguish a change of base from changing the
  ground field of the readout.

Allow one hour for exact checks of steps in these arguments,
including the previous numerical intersection identity, one
small scaling degeneration, the determinant grouping and the
local bounds. These are tests of the proofs. No inference
about a new degree from a sample.

## 2. Scaling settles (Can5)

**Verdict [proof-audited on PR 42, new calculations below
proof-review].** The fourfold is ruled for every feasible
$1\le N\le2p$. The hypothesis (Can5) is false for every
$p\ge4$. The obstruction to covering by rational curves in
that paper cannot be used. The calculation of the canonical
divisor in codimension one can coexist with this failure.

Work geometrically. For any $\lambda\ne0$ send the roots
to $\lambda z_i$ and send the coefficient of $z^j$ to
$\lambda^{2p-j}$ times itself. This preserves the equations,
including multiplicities. On the dense open with finite
nonzero roots, dividing by $z_1$ gives an actual product
$$
      W_N^\circ \ \simeq\ \mathbb G_m\times
                       (W_N^\circ\cap\{z_1=1\})
$$
on that open. Every component meets the open since the
iterated monic root cover is finite flat, and the connected
group preserves each component. A smooth projective model
has Kodaira dimension $-\infty$ by restriction to the
$\mathbb P^1$ factor of a product model. This also holds
geometrically for a twist. For the unordered or block
quotients the general scaling orbit still has finite
stabilizer and sweeps out a rational curve. At real settings
the unit circle acts by rotations. None of this produces
the first setting on a prescribed twist.

### 2.1. A pole at the all-zero configuration [proof-review]

Here is an independent check at the missing boundary, avoiding
any assumption about the global bigness argument. Set $a=1$,
$k=p-q$, and write
$$
       F=z^{2p}+c z^{p+q}+e z^p+d z^k+b .
$$
All roots are finite in this chart. On the five-root cover a
rational top form, up to sign, is
$$
   \omega=db\wedge dc\wedge dd\wedge de\,
             \frac{\prod_{i<j}(z_i-z_j)}{\prod_i F'(z_i)}.       \tag{1}
$$
It is the complete-intersection residue. The diagonal entries
of the triangular divided-difference Jacobian are
$F'(z_i)/\prod_{j<i}(z_i-z_j)$ on the simple-root locus.

We claim $\Omega=(\prod_i z_i)^u\omega$, $u=\max(0,k-2)$,
is a regular canonical section on the normalization in this
chart, in the sense of reflexive differentials. It suffices
to test codimension one because the normalization is normal.
A divisor lies over a divisor downstairs by finiteness.
Away from $b=0$ the only relevant generic degeneration is a
single ordinary double root in the torus. Indeed the incidence
$F(x)=F'(x)=0$ for $x\ne0$ is irreducible, with independent
linear conditions. Adding $F''(x)=0$ lowers dimension by the
three-exponent Vandermonde in $1,z^k,z^p$. At a general
smooth point of the discriminant the tangent condition
$\delta F(x)=0$ follows by differentiation, and determines
$x$ uniquely by the coordinates $1,x^k,x^p$ and
$\gcd(k,p)=1$. At the ordinary double root the selected
sheets have ramification two if either colliding label is
selected. The base differential has order one there. One
selected root contributes one denominator zero, two contribute
two and also one Vandermonde zero. Thus there is no pole.

At generic $b=0$ let $r\ge1$ selected roots approach zero.
Use a uniformizer with $b=t^k$. The $k$ roots at zero have
distinct nonzero leading coefficients in $t$ by simple-root
lifting after division by $t^k$. One marked root already
requires ramification $k$. The orders from (1) are
$$
 (k-1)+\binom r2-r(k-1)
          =-(r-1)(2k-r-2)/2.
$$
The other roots are generically simple. This independently
recovers the final conductor coefficient in §3 of PR 42.
The intermediate expression there should read
$\sum_{j=2}^r(d_j-1)$, with **no second subtraction**
of $r-1$. The factor in $\Omega$ adds $ru$, which suffices
for all $1\le r\le k$. If no root approaches zero there is
no pole. This proves the claim.

Now take the divisor obtained by putting $z_1=t$ and
$z_i=t v_i$ on the product chart, and scaling
$(c,e,d,b)$ with weights $(k,p,p+q,2p)$ from the slice
$v_1=1$. At $t=0$ this maps to $F=z^{2p}$ with all five
labels zero. The slice is generically smooth and this is
a birational parameterization, hence defines a divisorial
valuation on the normalization. The base wedge has order
$5p-1$ (the weight sum minus one), the Vandermonde has
order ten, and the derivatives have total order $5(2p-1)$.
There is no extra cancellation since the change is
generically invertible and all terms have the same weight.
Consequently
$$
              \operatorname{ord}_{t=0}\Omega
                =14-5p+5u<0 \qquad(p\ge4).                  \tag{2}
$$
For $k\ge2$ the answer is $4-5q$. If the normalization
were canonical, some multiple of its canonical divisor
would be Cartier, and the corresponding tensor power of
this regular section would pull back without a pole. This
contradicts (2). One can take a resolution dominating the
graph of the parameterization to read the valuation. This
failure is independent of the tangent-cone check at five
distinct nonzero double roots.

### 2.2. What survives of the original argument

The adjunction formula follows by summing the classes of the
successive divisors. The conductor calculation in (1) has
the same answer at infinity by inversion. The effective
decomposition in §4 of the original paper proves bigness of
the canonical **Weil divisor on the singular model** for
five labels. Indeed the lower bound on the coefficients at
$\epsilon=0$ is positive, and the root projection is
generically finite when four marked rows have rank four.
For clarity, this rank holds generically on every component.
The generic monodromy is doubly transitive by the irreducible
incidence for two distinct nonzero roots (two independent
linear conditions). A general torus double root gives a
transposition, hence full symmetric monodromy. The rows of
all $2p$ distinct roots have rank exactly four, since two
independent degree-at-most-$2p$ polynomials cannot vanish
on all of them. Thus a generic ordered quadruple has rank
four. This also justifies generic rank for the complement
argument of [Way Around §2](Wall-Sine-Way-Around.md).
The projective bundle in that argument is on a dense open.
The general-line check does not meet the center of (2).

## 3. Rigidity on the actual twist, including cancellations [proof-review]

Let $D$ be a smooth geometrically integral projective curve
over a characteristic-zero field $F$. Work with its geometric
function field. Let $z_1,\ldots,z_N$ be nonzero functions
satisfying the same nonzero equation supported on
$$
                   0,\quad p-q,\quad p,\quad p+q,\quad 2p,
                   \qquad p>q>0 .
$$
Suppose the arithmetic action on their ratios contains
$A_N$ permuting the labels, with $N\ge5$. It is enough that
each such permutation occurs up to simultaneous inversion.
This holds on the indicated $S_N$ or $A_N$ twist over the
settings field. In particular extension of rational constants
by a solvable normal extension retains $A_N$ for an $S_N$
input, since a solvable quotient kills $A_N$. This is a
condition on the curve **over the base**, not on every
geometric curve in the fourfold.

**Theorem.** Either all $z_i/z_j$ are constant or, writing
$h$ for the degree of any off-diagonal ratio on $D$,
$g$ for its genus and $e$ for its geometric gonality,
$$
   p h\le 28084(8h+2g-2),\qquad p\le224672\,e.              \tag{3}
$$
There is **no nonvanishing-subsum assumption**. In particular
a non-isotrivial map from a curve of gonality at most ten
cannot work at arbitrarily large frequencies, even with
arbitrarily large genus. Since $N\le2p$ for distinct marks,
this also rules out such a mechanism in unbounded degree.
The constants are loose. They do not rule out low frequencies
in the examples of PR 42.

### 3.1. A height from the Galois action

Write $h_D(f)$ for the degree of a function, zero on
constants. Double transitivity gives a common degree $h$
for the ratios. Assume $h>0$. For an integral vector $v$
of sum zero define
$H(v)=h_D(\prod_i z_i^{v_i})$. It is symmetric under
$A_N$, homogeneous for integer multiplication in absolute
value, and subadditive. These follow from the divisor of
a product and invariance of degree under change of constants.
Then
$$
                2H(v)\ge \frac N{N-1}|v_i|h                 \tag{4}
$$
for each $i$. Indeed extend homogeneously to rational
vectors. Average the permutations fixing $i$ to get entries
$v_i$ and $-v_i/(N-1)$ elsewhere. The height of this vector
is at most $H(v)$. Subtract a translate moving $i$ to another
index and use the triangle inequality. This proves (4)
without needing an odd permutation.

### 3.2. A circuit bound and the two cuts

Use the first five marks and divide them all by $z_1$ to
obtain $r_1=1,r_2,\ldots,r_5$. Consider the determinant of
their five powers as in [Way Around §5](Wall-Sine-Way-Around.md).
It vanishes since its columns are dependent over the function
field. Regard its 120 monomial terms as vectors **over the
constant field**, keeping their indices even if some terms
coincide. The union $T$ of zeros and poles of the four ratios
has size at most $8h$.

For any minimally linearly dependent set (circuit) of $l$
terms the degree of any ratio in the circuit is at most
$$
          \binom{l-1}2 (|T|+2g-2).                          \tag{5}
$$
Here is the full Wronskian argument. Subtract the minimum
of the orders of the $l$ functions at each point, treating
them as sections of the resulting line bundle of degree $L$.
They have no common zero and all their zeros are in $T$.
At each point of $T$ omit a nonvanishing section. The
Wronskians of the remaining $l-1$ differ by nonzero constant
factors because every deletion gives a basis. In a local
frame, derivative orders $0,\dots,l-2$ lose at most
$\binom{l-1}2$ from the sum of vanishing orders. The
Wronskian is nonzero by taking a basis with distinct local
orders in characteristic zero. The chain rule makes its
degree $(l-1)L+(2g-2)\binom{l-1}2$. Thus
$lL\le(l-1)L+(|T|+2g-2)\binom{l-1}2$. The degree of a
ratio is at most $L$, giving (5). This proof needs only
circuits, and does not apply a no-subsum estimate to a
potentially degenerate 120-term relation.

Partition the columns into consecutive groups as follows.

| Range | Groups of exponents |
| --- | --- |
| $q\ge p/2$ | $(0,p-q)$, $(p)$, $(p+q,2p)$ |
| $q<p/2$ | $(0)$, $(p-q,p,p+q)$, $(2p)$ |

Group terms by the set of rows assigned to each group.
The signed sum in **each** group of terms is, up to sign,
a product of determinants. All are nonzero. For the first
cut these are monomials and two-by-two differences of powers.
For the second the middle determinant is a monomial times
a Vandermonde in the $q$th powers. No ratio of distinct
marked functions is constant.

Some circuit therefore crosses groups of terms. Otherwise
the spans of the groups would form a direct sum, as seen
by taking a basis from each group and looking for a minimal
dependence in their union. The full determinant would then
force each grouped sum to vanish. In a crossing circuit
two terms differ by at least $p/2$ in the exponent assigned
to some row. Their exponent difference vector has sum zero.
By (4) the ratio has degree at least $ph/4$. By (5) it has
degree at most $7021(8h+2g-2)$. This proves the first
inequality of (3), including in the presence of vanishing
subsums.

### 3.3. Removing spare genus

Let $x$ be a map of degree $e$ to the line, defined over
the algebraic closure. Pass to the smooth curve $D'$ with
function field generated by $x,r_2,\ldots,r_5$ over those
constants. Let $m=[D:D']$ denote the mapping degree.
On $D'$ we have $e'=e/m$, $h'=h/m$. All the terms in the
determinant live on $D'$, and all their ratio degrees
divide by $m$ in this passage. Thus the same circuit proof
gives $ph'\le28084(8h'+2g'-2)$, even though $x$ and $D'$
need not be defined over $F$.

A general constant linear combination of the four ratios
generates the extension of the field of $x$ by separability
and has degree at most $4h'$ by its poles. Together with
$x$ it maps $D'$ birationally onto a curve in the product
of two lines. Its arithmetic genus bounds the geometric
genus by $(e'-1)(4h'-1)$. Hence $8h'+2g'-2\le8e'h'$,
as required. This handles high-genus sources of low gonality,
including a component of degree at most ten over a rational
parameter curve, when that component supplies the twist over
the indicated base.

### 3.4. Why the hypotheses matter

The obstruction still holds over $L$ for rational symmetric
inputs. The arithmetic permutation action survives there.
The proof does not concern a curve defined only after adjoining
the input's splitting field. It also does not bound the
gonality of the auxiliary curves available in $P$ from above.

There is a safe version of Lemma E of PR 42. Work on a real
arc where a simple unit root persists, the base has available
points accumulating in the arc, and the map and the component
are defined and regular there. The implicit function theorem
on the real circle and a cropped sine crossing give infinitely
many points on that component. Mere incidence with one real
point is insufficient. For example take
$\cos(2\theta)+\cos(\theta)-2-x^2=0$ over the real line.
The only real circle point is $x=0,\ z=1$. The total complex
curve is irreducible since the right side for $x^2$ is
$(z-1)^2(z^2+3z+1)/(2z^2)$, not a square. Moreover a map
of large degree to a line by itself supplies only an **upper**
bound on gonality.

For an actual supply of high gonality one can use the smooth
Fermat curves $X^r+Y^r=Z^r$, $r\ge3$. They have dense real
radical points by varying rational $0<x<1$. Even without
the exact plane-curve gonality theorem their gonality grows.
For any degree-$e$ function, a general linear combination of
the affine coordinates is primitive over that function and
has degree at most $r$. Thus $(r-1)(r-2)/2\le(e-1)(r-1)$.
This belongs to the trinomial version of Lemma E. What is
missing is a map of such a source into the **prescribed**
twist moving the ratios.

## 4. A definitive test at the prime 2 [proof-review]

The congruence in [Way Around §9](Wall-Sine-Way-Around.md)
suggests a uniform question. Can a degree-$N$ field with
odd field discriminant be generated by a real half-angle
readout $t$ of a single rational two-sine equation? An
isolated example in degree six does not decide existence
in unbounded degree.

**Theorem.** If $t$ generates such a field, then $N\le34$.
Here rational settings means that the nonzero equation in
$z=(1+it)/(1-it)$ has at most five Laurent terms and is
defined over $\mathbb Q(i)$, as happens for rational sine
and cosine amplitudes and constant term. Exponents are
arbitrary. In fact it suffices for the images of all the
conjugates of $t$ to satisfy one common equation, even
with arbitrary complex coefficients.

### 4.1. Counting sparse roots in a disk

Use $v(\ell)=1$. For a nonzero polynomial
$P(X)=\sum_{i=1}^s a_i X^{m_i}$ with $s\le5$, consider
$P(1+U)=\sum c_jU^j$. We can clear negative exponents
and absorb a nonzero disk center into the coefficients.
The coefficients in this calculation are algebraic at the
place in question. In the common-equation variant a linear
dependence over $\mathbb C$ on algebraic points already
exists over $\overline{\mathbb Q}$ by matrix rank.

Normalize $\min_{0\le j<s}v(c_j)=0$, possible by the
Vandermonde in the distinct exponents, since
$c_j=\sum_i a_i\binom{m_i}j$. Then
$$
      v(c_j)\ge -L_\ell(j),\qquad
      L_\ell(j)=\sum_{\nu\ge1}\min(4,\lfloor j/\ell^\nu\rfloor).
                                                                  \tag{6}
$$
Indeed apply the linear functional
$Q\mapsto\sum_i a_i Q(m_i)$ to the degree-below-$s$
interpolant of $\binom Xj$ on the exponents. It takes
integral values on each integral polynomial by expansion
in the binomial basis and normalization. In Newton
interpolation a divided difference of order $d\le4$ of
$\prod_{a=0}^{j-1}(X-a)$ is a sum of products of consecutive
runs of lengths $h_0,\ldots,h_d$ evaluated at the respective
nodes, with $\sum h_i=j-d$. This follows by the divided
difference product rule, assigning each linear factor
either to a value or to a first difference equal to 1.
The difference is zero for $j<d$. Every run is divisible
by $h_i!$. On dividing by $j!$, the loss at level
$M=\ell^\nu$ is at most
$\lfloor j/M\rfloor-\sum_i\lfloor h_i/M\rfloor\le d$,
since $d+(d+1)(M-1)<(d+1)M$. This proves (6) even when
some exponent differences have enormous valuation.

At radius $v(U)\ge1/2$ some scaled coefficient has
valuation at most 2. For $\ell=2$, $L_2(j)\le12+j/8$,
so $j/2-L_2(j)>2$ for $j\ge38$ and directly for
$j=35,36,37$. For $\ell\ge3$, $L_\ell(j)\le4+j/6$,
which suffices for $j\ge19$, and the same strict inequality
holds for $15\le j\le18$. Thus the disk contains at most
**34** roots at 2 and **14** at any odd prime, by the
largest index attaining the minimum. For a polynomial this
last assertion follows by scaling to the unit disk and
reducing a product of linear factors of Gauss norm one.
Each root in the disk contributes a linear reduction,
the others constant reductions.

### 4.2. Applying the count

At 2 all conjugates of $t$ lie in an unramified extension
since the field discriminant is odd. For any such conjugate
let $z=(1+it)/(1-it)$. Then $v(z-1)\ge1/2$. For
$v(t)<0$ the valuation is 1, and for $v(t)>0$ it is at
least 1. For a unit, $v(1-it)$ is zero unless $t$ reduces
to 1. In that case $v(t-1)\ge1$ and $v(1-i)=1/2$, so
$v(1-it)=1/2$. All the $z$ are distinct and finite, proving
the theorem. This gives actual emptiness above the bound
in the primitive rational case. It does not quantify random
densities in smaller degrees.

**Changing the quadratic coordinate.** Suppose the target
has odd squarefree field discriminant and a separating
tuple of nonzero algebraic values $z_i$ satisfying one
five-term equation transforms by
$$
     \sigma(z_i/z_j)=(z_{\sigma i}/z_{\sigma j})^{\chi(\sigma)}
                                                                  \tag{7}
$$
for a nontrivial quadratic character of the absolute Galois
group of $\mathbb Q$. Then again $N\le34$. Choose a finite
prime ramified for $\chi$ (every nontrivial quadratic
number field has one). At this prime inertia fixes all
but at most two target labels, and fixes all at 2.
Indeed the discriminant exponent is at least
$\sum f_{\mathfrak p}(e_{\mathfrak p}-1)$, so only one
quadratic ramified factor with residue degree one can occur.

Divide all entries fixed **as labels** by one such entry.
By (7) inertia takes each resulting ratio to itself or
its inverse, and some inertia element acts by inversion.
Hence these ratios are units, reduce to $\pm1$, and have
ramification index at most two. They are within valuation
at least $1/2$ of their residue sign. At 2 the signs agree
in the residue field. Use one disk at 2 or two at an odd
prime, adding back at most two omitted labels. This proves
the assertion. It covers a rationally descended norm-one
torus, including replacing $i$ by $\sqrt{-3}$ throughout.
It does **not** prohibit a genuine extension of the field
of settings by $\sqrt3$.

**Consequences for hidden generators.** Under the forward
uniqueness hypotheses of [Sine Generators, Theorem 1(1)](Wall-Sine-Generators.md)
[proof-review], no such forward map exists for these inputs
when $N>34$, even initially with arbitrary settings. In fact
normalize at a rational argument to have value 1. Uniqueness
up to inversion makes the map algebraic over a field of
degree at most two and ordinary complex conjugation sends it
to its inverse by the circle condition. Thus (7) holds with
nontrivial character. This application alone uses that earlier
uniqueness proof. The disk bound requires neither that proof
nor a bound on frequencies. For the full field $L$ the
descent hypothesis in (7) is substantive.

## 5. A family that reaches the squarefree target class [proof-review]

The way past §4 here is to **identify inverse points**.
Write $C_0=2,C_1=X,C_{j+1}=XC_j-C_{j-1}$, so that
$C_j(z+z^{-1})=z^j+z^{-j}$. The Chebyshev slice of
Engine S is already in [Chebyshev Moment](Wall-Chebyshev-Moment.md).
The new point here is control of **all finite inertia** on
an explicit arithmetic subfamily, together with recovery of
a hidden quadratic image.

**Theorem.** For every $n\ge5$ choose any prime $l\mid 2n-1$.
Set $A=l^r$ with $r\ge1$. Take a positive odd $B<A$, prime
to $nl$, divisible by all the other primes dividing $2n-1$.
Then
$$
                     H=A C_n+B C_{n-1}                       \tag{8}
$$
defines a totally real $S_n$ field of **odd squarefree field
discriminant**. Such choices exist for all sufficiently large
$r$, just by taking the product of the indicated other primes
(empty product 1). For each $n$ one can even arrange infinitely
many linearly disjoint normal closures. The construction
does not demand a squarefree polynomial discriminant.

### 5.1. Reality and irreducibility

At $\theta=j\pi/n$ the sign of $H(2\cos\theta)$ is $(-1)^j$
by $A>B$. There is exactly one simple root in each intervening
interval by degree. All roots lie strictly between $-2$ and 2.

In the binary reduction at $l$ there is only a **simple**
root at infinity because the next coefficient is $B$.
Thus at most one irreducible factor of this primitive
integral polynomial can have leading coefficient divisible
by $l$. As $A$ is a prime power, any factorization would
include a monic nonconstant factor up to sign. For an
integral root $x$ of that factor, $C_{n-1}(x)$ belongs
to $A\mathcal O_{\mathbb Q(x)}$ by (8) and coprimality.
Its conjugates have absolute value at most 2, strictly
less than $A$. Taking norms forces $C_{n-1}(x)=0$, and
then also $C_n(x)=0$, impossible by the recurrence back
to $C_0=2$. This proves irreducibility.

### 5.2. All reductions

Work projectively in the variable $X$. At an odd prime
dividing $AB$, the reduction is either $C_n$ with that
prime not dividing $n$, or $C_{n-1}$ with that prime not
dividing $n-1$, plus the simple point at infinity in
the latter case. These reductions are squarefree since
$z^{2j}+1$ is separable when the characteristic does not
divide $2j$. This covers **every** prime dividing $2n-1$.

At 2 the pullback under $X=z+1/z$, after clearing powers, is
$(z+1)(z^{2n-1}+1)$. Its only repetition is a double root
at 1, which has multiplicity one downstairs because
$X=(z+1)^2/z$ in characteristic two. All other roots are
simple and finite. Thus 2 is unramified.

At every remaining odd prime put $a=B/A$ and $m=2n-1$.
The lifted polynomial and a differential identity are
$$
 \begin{aligned}
 P(z)&=z^m(z+a)+az+1,\\
 z(z+a)P'(z)-(m(z+a)+z)P(z)
   &=-z\{ma(z+1/z)+(m+1)+(m-1)a^2\}.                        \tag{9}
 \end{aligned}
$$
These formulas hold also in characteristic zero. If $a=\pm1$,
the lift factors as $(z+a)(z^m+a)$. The only double root
is $z=-a$, simple downstairs by ramification of $z+1/z$.
Otherwise there are no roots at $\pm1,0,-a$. The right
side can vanish at only one value of $X$ and is simple at
each of its two lifts because $ma\ne0$. A multiple root
of $P$ therefore has order at most two by (9). Thus there
is at most one double root downstairs and all others are
simple. The argument includes primes dividing $n$ or $n-1$
where $AB$ is a unit.

Inertia fixes each simple reduction and can only exchange
the two roots specializing to a double point. This follows
by lifting over the maximal unramified extension, using
the reciprocal chart at infinity when needed. Such a
transposition is tame at an odd prime and contributes one
to the field discriminant exponent. As in [Global Factors
§5](Wall-Global-Factors.md), finite inertia generates the
normal closure group since the fixed quotient is unramified
at every finite prime and hence trivial by Minkowski. A
transitive group generated by transpositions is $S_n$.
This proves the theorem for every allowed pair $A,B$.

### 5.3. Distinct fields for fixed degree

Let $\Delta(T)$ be the discriminant of $C_n+T C_{n-1}$.
It is nonconstant with only simple zeros over characteristic
zero. Indeed the derivative numerator of $C_n/C_{n-1}$ has
degree $2n-2$ and is coprime to the denominator since
$C_{n-1}$ has simple roots and the two polynomials are
coprime. Every critical point gives a multiple root for
some finite $T$. By (9) there is just one double root in
that fibre, and varying $T$ changes its value to first
order by $C_{n-1}(x)\ne0$. Explicitly the double cluster
is a monic quadratic times a local unit, and after centering
at the double root its constant term has a simple zero,
so its discriminant does too.

Infinitely many primes divide values of $\Delta$ on integers.
For if they formed a finite list with product $M$, then
$\Delta(\Delta(0)M t)/\Delta(0)$ is integral and 1 modulo
each listed prime, impossible for large $t$ since $\Delta(0)$
is nonzero. Choose such a new prime outside the primes of
bad reduction of $\Delta$, divisors of $2nm$, and the primes
ramifying in any fixed previous finite Galois compositum.
At that prime impose $v(\Delta(B/A))=1$ by a lift of a
simple residue root modulo its square. With $A=l^r$ this
is one congruence on $B$. The other conditions on $B$ are
compatible by the Chinese remainder theorem. Their combined
modulus is independent of $r$, so $0<B<A$ is possible.
Discriminant valuation one at a prime of monic integral
local presentation forces ramification. Its transposition
vanishes in the intersection with the old compositum and
normally generates $S_n$, so the intersection is trivial.

### 5.4. Recovering the settings from a disguised input

Let $x_i$ be the roots in (8), $a=B/A$, and take any
rational $\lambda$. Supply just the rational polynomial
with roots $y_i=x_i^2+\lambda x_i$, with any nonzero
overall scalar. All the $y_i$ are distinct. The field of
one $x_i$ has no proper intermediate field by maximality
of its point stabilizer in $S_n$, and $y_i$ cannot be
rational by degree. Hence the transformed field has exactly
the same field discriminant.

From the first two ordinary Newton sums $s_1,s_2$ of the
**supplied** polynomial compute $u=s_1-2n$. Then
$$
 \begin{aligned}
       u &= a^2-a\lambda,\\
 (2n-2)v^2-\{s_2-6n-u^2-(6-4n)u\}v+2n u^2&=0,\quad v=a^2.
                                                               \tag{10}
 \end{aligned}
$$
Indeed the nonzero powers in the lifted polynomial are
$0,1,2n-1,2n$. Its first four power sums are $(-a)^j$
by Newton, giving $\sum_i C_j(x_i)=(-a)^j$ for $1\le j\le4$.
Expand $y_i,y_i^2$ to obtain (10). For each positive
candidate $v$ try $a=\sqrt v$ and
$\lambda=a-u/a$. Keep the rational candidates satisfying
the arithmetic conditions above and verify all coefficients.
For that test reduce $C_n(X)+a C_{n-1}(X)$ modulo
$X^2+\lambda X-Y$ to $U(Y)+X V(Y)$. Its norm
$$
                    U^2-\lambda UV-YV^2                       \tag{11}
$$
is the required polynomial up to a scalar. This is a
recognition test with no dependence on an unknown root.

The drawing uses the two graphs
$$
            \cos(n\theta)=-a\cos((n-1)\theta),\qquad
            x=2\cos\theta,\qquad y=x^2+\lambda x .             \tag{12}
$$
These are translated and scaled copies of the sine in
[Defs](../../Pptc/Defs.lean#L270). Restrict to one interval
of §5.1 for the [singleton readout](../../Pptc/Defs.lean#L112).
The desired interval can be chosen in advance by rational
root isolation for (8), ordering the $x_i$ from largest
to smallest, and refining their images under the quadratic
until they meet disjoint isolating intervals of the input.
This terminates by distinctness. No graph of a composed
high-degree polynomial is assumed.

For $n>34$ this example actually requires the distinction
in §4. The real half-angle $t$ at the crossing satisfies
$t^2=(2-x)/(2+x)$, while $x$ and $y$ generate the same
degree-$n$ field. The lift has relative degree **exactly
two** since degree one contradicts §4. All $2n$ roots of
the circle equation are paired by inversion. This belongs
to the larger-field readout of PR 42, with two labels per
block. It also explains the role of the no-symmetry
hypothesis in [Sine Generators §3](Wall-Sine-Generators.md).

**Scope.** This reaches an infinite subfamily of the
squarefree target in every degree $n\ge5$. It does not
supply a setting for an arbitrary prescribed field in
that class. The reduction in [Squarefree Trinomials
§1](Wall-Squarefree-Trinomials.md) asks for every field
with the chosen restrictions. None of the negative results
above excludes a general construction in $P$.

## 6. End-to-end check

Use $n=36,\ A=71,\ B=1,\ \lambda=5$. This is a proof-step
test past the bound in §4, chosen so $2n-1$ itself is prime.
Expand (11) independently of the subsequent recovery. Give
only its coefficients to (10), then prescribe the smallest
positive root. Check every coefficient, the exact norm by
a second substitution, the degree of the lift and the
identification of a single crossing. Check (9) as an
integer identity and the reduction at 2. A failed recovery
or a duplicated readout here would invalidate the construction.

[WALL_audit_sine_settings.py](scripts/WALL_audit_sine_settings.py)
[exact] uses even and odd parts after substituting
$X=(-5+Z)/2,\ Z^2=25+4Y$ to create the input, independently
of the remainder algorithm in (11). All degrees 0 through
36 occur. Recovery gives only $(a,\lambda)=(1/71,5)$,
with all coefficients matching. The lifted degrees are
$0,1,71,72$. The checks of (9) and the binary reductions
at 2 and 71 pass. There are 36 disjoint rational sign
brackets on the input, and the smallest positive root is in
$(7161/16384,463601/1048576)$. It is read by
$$
       71\cos(36\theta)=-\cos(35\theta),\qquad
       17\pi/36<\theta<\pi/2,\qquad
       y=4\cos^2\theta+10\cos\theta .
$$
Here $x^2+5x$ is increasing on $[-2,2]$, so the first
positive $x$ gives the first positive $y$.

## 7. Remaining audit details

**Geometry [proof-review].** The twist in Lemma 2.1 of
[Sine Settings Variety](Wall-Sine-Settings-Variety.md) must
use the real form of the root line. For real $F$ and a
circle point $z$ the field identity is $F(t)=F(\alpha)$
for the corresponding **real** coordinate, or
$F(i,z)=F(i,\alpha)$ after extending scalars. Literally
$F(z)$ cannot equal a real field if $z$ is nonreal.
A change of chart accommodates the exceptional circle point.
The correspondence is on the distinct marked open, with
the designated real slot, and for the primitive readout
only. The binomial-square stratum with $z^p=r$ supplies
radicals alone. It should not be identified with the
nondegenerate second crossing of [Radical Sine §2](Wall-Radical-Sine.md).

The block pullback calculation in §4.2 there omits possible
ramification in the quotient over $b=0$ and $a=0$. Take
$k=2$ with both labels at zero in the same block. At a
generic such divisor their exchange acts by $t\mapsto-t$
in the quadratic local parameter. It is ramification of
index two in the quotient. Subtracting the entire cluster
from the pair diagonal erases it. For example take $p=9$,
$q=7$, nine blocks of size two, and mark all roots. This
does not decide bigness for the corrected block divisor.
It invalidates using that numerical calculation alone to
certify it.

**Numerical identities [exact].** The script in §6 reruns
the [PR 42 functions](scripts/WALL_sine_settings_rh.py)
on all 744 Riemann–Hurwitz rows with no mismatch. The
block formula as written gives failures at block counts
4 through 7 only in the indicated range through $p=100$.
The script checks both row partitions (30 groups of four
terms and 20 groups of six), the weight $-1$ at $(p,q)=(4,1)$
in (2), and the division losses in (6) by all run lengths
in the finite ranges. These checks do not certify the
general geometric arguments.

**The sextic of Way Around §9 [exact, proof-review].** Its
reciprocal primitive polynomial in $w=1/t$ is
$$
      h=w^6+4w^5+28w^4+12w^3-16w^2+4w+3 .
$$
The script checks irreducibility modulo 11 and two real
roots by Sturm. With $g=w^3+1$ one has
$h=g^2+2g+4(w^5+7w^4+2w^3-4w^2+w)$, so $y=g/2$ is
integral at a root. The lattice basis $1,w,w^2,y,wy,w^2y$
has discriminant $\operatorname{disc}(h)/64=
13\cdot29\cdot41\cdot59\cdot384187$. The factors are
distinct primes. Hence it is an integral basis. The inertia
argument of §5.2 proves $S_6$. This verifies the example
independently of the reported random frequencies.

### 7.1. Why the old odd-degree family failed [proof-review]

The sample in [Way Around §8](Wall-Sine-Way-Around.md)
suggests ramification at 2. There is a reproducibility
discrepancy. The [GP loop](scripts/WALL_sine_generators_squarefree.gp)
specifies 33, 30 and 27 triples in degrees 5, 7 and 9.
That is 90 attempts, while the note reports 80. It is
unclear which were included in the cited run.
Here is a uniform proof for
every sampled parameter, without inferring an all-parameter
claim from a finite run. Take $n=2d+1$ and $s$ rational
integral at 2 in [Sine Generators (5)](Wall-Sine-Generators.md).
Its coefficients of degrees $2j+1$ and $2j$ are respectively
$$
 (-2)^{d-j}\binom n{2j+1},\qquad
 -(-2)^{d-j}\binom n{2j}
       \frac{n(n+1)(1+4js)}{2(2j+1)} .
$$
Indeed expand $(Y-i\sqrt2)^n$ and collect the two parities.
The script checks this affine identity at the five degrees
in the old script. For $n\equiv1\bmod4$ the Newton polygon
at 2 has a segment from $(0,d)$ to $(2d,0)$ of slope
$-1/2$. For $n\equiv3\bmod4$ the extra factor 2 in the
even coefficients gives such a segment from $(1,d)$ to
$(2d+1,0)$. In either case $n-1$ roots have valuation
$1/2$. Thus for irreducible degree-$n$ inputs retaining the
field, the field discriminant is even. No assertion of
universal wild ramification at primes dividing $n$ is
needed. Independently, for any rational $s$, an odd
discriminant would force each $Y$ to lie in an unramified
extension at 2. Then $(Y-i\sqrt2)/(Y+i\sqrt2)$ differs
from 1 by valuation at least 1, since $v(Y)$ is integral.
By (6) the disk at valuation 1 has at most 12 roots
($j-L_2(j)>4$ for $j\ge13$ by direct check through 18
and the same tail bound). This also excludes odd field
discriminant for those irreducible inputs in degrees above
12 without the integrality assumption on $s$.

**Decision.** The proposed general-type obstruction on the
unquotiented fourfold is closed negatively. Low-gonality
motion on symmetric twists is independently excluded
asymptotically by §3. For the actual field target, §5 gives
a higher-field crossing with all local requirements proved
when the optional split list is empty. The missing part
is how to get beyond that family for a prescribed field.
The PR's random density claims over varying base fields
and its proposed classification of all singular strata
were not independently verified. They are not used here.
