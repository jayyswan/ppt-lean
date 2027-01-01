# Two sine frequencies after arbitrarily many small steps

2027-01-01 UTC · Codex (GPT-6) · Front 5 · Full $P$

**Answer in scope [proof-review].** Neither letting the two
frequencies grow nor allowing arbitrary depth of degree-ten
preparation suffices, even together. The separating generator
can be an arbitrary element of the input algebra. For chains
of sparse equations a related obstruction concerns the **extra
field over the target** (§8). Both results use specially ramified
inputs in very large degrees. They do not settle real closedness.
The [exact checks](scripts/WALL_sine_ramification.py) include
a case where one ramified block is possible (§6).

## 1. Decision test

[Sine Generators §6.4](Wall-Sine-Generators.md) leaves a loophole.
An arbitrarily long tower of number-field steps of degree at most
ten can make the value group arbitrarily fine. At the same time
arbitrarily large exponents can coalesce modulo the residue prime.
Can the two together produce the generator for a single crossing
of two sines at a prescribed root?

Test a uniform obstruction specific to the symmetric support
$$
          F(z)=A z^m+B z^{-m}+C z^n+D z^{-n}+E,\qquad m>n>0.    \tag{1}
$$
The coefficients need not respect the real symmetries and may
vanish individually. The equation must be nonzero. We seek a
generator in the input algebra whose distinct nonzero conjugates
satisfy (1). At a real slot on the circle, the actual harmonic
case is drawn with [Front 5 §1.1](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean#L270), then the input is recovered
by arithmetic in the algebra. The question is acquisition before
that last crossing.

**Mechanism.** Try to bound the number of distinct large prime
inertia orbits a single equation can serve at one place. For
deeply clustered roots test the possible leading powers in an
exponential series. For shallow clusters put the two powers on
an auxiliary curve of bidegree at most $(2,2)$ and compare their
distances there. A bound independent of the ramification of the
settings and of the two frequencies closes the loophole for (1).
A failure would isolate the type of simultaneous growth to try
for a positive construction. In particular test whether a
single shallow cluster can really survive. An argument ignoring
the possibility of even one would then be unsound.

Before exact checks, budget at most an hour to test the
confluent moment identities, a surviving shallow cluster,
the order comparisons on a quadratic branch and the numerical
constants in the proof. A failure calls for correction of
the corresponding step. The proof, not a census of fields,
is the main result.

## 2. Result [proof-review]

**Theorem.** For every fixed $k\ge2$ and all sufficiently large
degrees $N$ there are infinitely many monic totally real rational
$S_N$ inputs with **no** separating generator as above over
**any finite tower of number fields of relative degrees at most
$k$**. Neither tower length nor frequency is bounded. This holds
even if only the projective tuple of generator coefficients is
required in the tower and the five coefficients of (1) are free.

In fact, for these inputs every number field of definition of
the projective tuple must have ramification index divisible by
certain large primes in aggregate, at every place above a
chosen rational prime. The necessary divisibility is in §7.
The proof below is self-contained relative to standard local
field facts and the explicit construction of inputs in §7.
It does not use the Wronskian descent or the general two-pole
results in the earlier notes.

The theorem is about **preparation in number fields** for a
single equation on all conjugates. The full toolkit permits
other preparatory steps, including radicals of arbitrary degree.
We do not claim a bound for arbitrary five exponents, for a root
belonging to a larger extension with no generator in the input
algebra, or for a general $P$ tower.

## 3. Local setup and two distances [proof-review]

Write $v(p)=1$, where $p>23$ is a prime. The base $K$ is a
finite extension of $\mathbb Q_p$, with arbitrary ramification
index $a$, and $\Gamma=v(K^\times)=a^{-1}\mathbb Z$. For each
prime $e>2p$ not dividing $a$, consider a block of conjugates
over $K$ in $K(\pi_e)$, where $\pi_e^e=p$. Make any finite
unramified extension needed to include the $e$th roots of
unity. Because $e\nmid a$, this extension by $\pi_e$ is cyclic
totally ramified of degree $e$. We take one block for each
distinct $e$. We are free to enlarge $K$ by fields of degree
with prime divisors below $e$, and to repeat the unramified
extension. The blocks still have size $e$.

We use a common equation (1) over $K$. In the application, if
there is any dependence among the five columns of powers on
all input slots, linear algebra over the coefficient field of
the normalized generator gives one defined over that field.
Indeed use the power basis of the input algebra and impose
the dependence there. The common scalar of the generator can
be absorbed into the five coefficients. No reality conditions
on the new relation are needed.

A block on which $v(z)\notin\Gamma$ has relative denominator
$e$ and therefore uses its own valuation. At most four blocks
can do so, since the lower envelope of the five affine functions
$v(A_j)+jv(z)$ has at most four corners. For each of the at most
four remaining possible valuation levels scale all its blocks
by a common element of $K$ to be units, adjusting (1). Work at
one such level.

For any unit $z\in K(\pi_e)\setminus K$, all distances
$v(z-z')$ to distinct conjugates agree. Write $z=\sum_{i<e}
c_i\pi_e^i$. The terms have distinct valuations modulo
$\Gamma$. The least valuation among those with $i>0$ is
positive and is the common distance $\delta$, of relative
denominator $e$. In particular $c_0$ approximates $z$ to
distance $\delta$ and nothing in $K$ approximates it more
closely. This description persists after the allowed base
extensions. A power prime to $p$ preserves this distance
by binomial expansion. Raising to $p$ changes it to
$\min(p\delta,\delta+1)$ with no tie, since $e>p$.
The new distance still has relative denominator $e$.
We may therefore divide out the common $p$-power of $m,n$
by replacing $z$ by that power of $z$, without losing any
of these orbits. We only need separation **within** each
block from now on.

If $0,\pm m,\pm n$ are distinct modulo $p$, five distinct
conjugates in a unit block cannot satisfy (1). After shifting
the exponents, divide their evaluation determinant by the
Vandermonde in the five units and reduce at their common
nonzero residue. The result, up to a unit power of that
residue, is the Vandermonde in the exponents divided by
$\prod_{j=0}^4 j!$. This follows by expanding in the differences
from the residue and retaining the lowest alternating term.
It is nonzero. This also works for missing terms.

Thus either one frequency is divisible by $p$, or the two
are equal up to sign modulo $p$. After swapping and changing
signs, write $t=z^b$, $w=z^c$ with $p\nmid b$ and $p\mid c$,
$c\ne0$. The two original powers are either $t,w$ or $t,tw$.
For the latter use the difference of the two frequencies as
$c$. After clearing the monomials (1) has degree at most two
in each of $t,w$. Put $h=v_p(c)\ge1$. Then
$$
 w^b=t^c,\qquad
 v(t-t')=\delta,\qquad v(w-w')=\sigma=\Psi(\delta),\qquad
 \Psi(x)=\min_{0\le j\le h}\{p^j x+h-j\}.                    \tag{2}
$$
This formula follows by iterating the $p$-power rule. The
same relation between the two distances holds for any two
points with positive distances in both coordinates, unless
the input distance is a breakpoint $1/(p^j(p-1))$,
$0\le j<h$. At a breakpoint the output distance is **at least**
$\Psi$ of the input distance. We will use a choice of prime
and base in §6 to handle this possible equality of valuations.
On $0<x<1/(p-1)$, $\Psi$ is continuous with every slope at
least $p$. In particular $\Psi(x)-x$ is strictly increasing
there.

## 4. No deep block [proof-review]

Suppose $\delta>1/(p-1)$. Take $x=\log(z/c_0)$, so
$v(x)=\delta$ and $z=c_0\exp x$ by convergence on this disk.
Factor out the unit $b$ in the frequencies, replacing $x$ by
$bx$, and absorb the powers of $c_0$ into the coefficients.
The resulting five arguments of the exponential are $a_i x$
with $a_i\in\mathbb Z_p$. The $a_i$ are distinct and reduce to
one of the multisets
$$
            0,0,0,1,-1,\qquad 0,1,1,-1,-1 .
$$
Include the missing columns with zero coefficients. Write the
equation as
$$
        \sum_{j\ge0} S_j x^j/j!=0,\qquad
                 S_j=\sum_{i=1}^5 d_i a_i^j .               \tag{3}
$$
Normalize $\min_{0\le j\le4}v(S_j)=0$, possible by Vandermonde.
Every $S_j$ is integral by the monic recurrence with characteristic
polynomial $\prod(T-a_i)$. The individual $d_i$ need not be
integral. Congruences below are **modulo $p$**, meaning error
of valuation at least one, even in a very ramified base.

For $j\ge p$ let $l=p$ if $j$ is odd and $l=2p$ otherwise.
In the first multiset $S_j\equiv S_l$. In the second multiset,
with $i=1$ for odd $j$ and $i=2$ for even $j$,
$$
                S_j\equiv (1-j/i)S_l+(j/i)S_i .            \tag{4}
$$
Indeed reduce $T^j$ by the monic recurrence and compare
remainders modulo $p$. In the first case match the order-three
zero and values at $\pm1$. In the second case match the zero,
values and first derivatives at $\pm1$. Apply the resulting
coefficient congruences to the five integral initial moments.

Let $d_p(j)$ denote the digit sum. The valuation of a term in
(3) is
$$
         v(S_j)+j(\delta-1/(p-1))+d_p(j)/(p-1).
$$
Its minimum is at most $4\delta$. Indices $5\le j<p$ are
excluded, as are $j\ge p$ with digit sum at least four. For
$j\ge p$ a moment of valuation at least one is also excluded
since $1>4/(p-1)$. A remaining odd index greater than $p$
is beaten by $p$ or 1 by (4) or the first congruence. At least
one of the comparison moments has no larger valuation, and
its digit sum is no larger. Similarly an even index above $2p$
is beaten by $2p$ or 2. The only even index strictly between
$p$ and $2p$ with digit sum at most three is $p+1$ (digit
sum has the same parity as the index).

Thus the least terms are among
$$
                         0,1,2,3,4,p,p+1,2p .               \tag{5}
$$
There must be a tie. All coefficient valuations belong to
$\Gamma$ whereas $\delta$ has relative denominator $e>2p$.
No two different indices in (5) can tie. This contradiction
leaves only the strictly shallow case $0<\delta<1/(p-1)$.
The boundary itself is excluded by the denominator.

## 5. Distance on a curve of bidegree at most two [proof-review]

We give the geometric details for the shallow blocks. Factor
the equation in $t,w$ over the algebraic closure and work on
one irreducible component $P(t,w)=0$ dominating both lines.
There are at most two such components. Components depending
on one variable alone cannot contain a block because each
coordinate has degree $e$. The field of definition of all
components costs at most a permutation group on four letters,
by normalizing each factor. Work over the resulting local field,
still denoted $K$. All enlargements in this section can be made
with prime factors at most 23 in their degrees, so they preserve
each $e$ and the $p$-part of the ramification index.

### 5.1. Marked distances

Write $P=A(t)w^2+B(t)w+C(t)$, allowing also the linear case,
with coefficients of degree at most two. Mark $0$ and finitely
many values of $t$ as follows.

* Mark the roots of the leading coefficient and, in the
  quadratic case, of $\Delta=B^2-4AC$.
* For the derivative $w'=dw/dt$ on the curve mark the zeros
  and poles of the nonzero coefficients of its monic equation
  from the two branches. Indeed the sum of the derivatives is
  $(-B/A)'$, and their product is
  $\prod_{P(t,w)=0}(-P_t/P_w)$. The latter is a quotient of
  resultants times powers of $A$, with numerator and
  denominator supported on $A,\Delta$ and
  $\operatorname{Res}_w(P,P_t)$. This last polynomial has degree
  at most six in $t$. The trace numerator has degree at most
  three. In the linear case simply use the derivative of the
  rational function.

There are at most $M=20$ finite marks, all obtainable by
splitting polynomials of degree at most six. Include them in
$K$. For a block choose a nearest mark $c$ and put
$T=v(t-c)$ maximal. Since $t$ is a unit and zero is marked,
$0\le T\le\delta$. Its distances to all other marks $c'$
are $\min(T,v(c-c'))$ by maximality, also in case of equality.
Consequently for a fixed $c,T$ the possible values of $v(w')$
number at most two, by the degree-two equation for $w'$ and
the lower envelope of its coefficient valuations.

We justify two elementary facts about convergent expansions
used below. On a disk free of marks the two branches are
analytic by the quadratic formula and the binomial series
for a square root of a unit near 1. On an open annulus about
$c$ that does not meet a marked radius, each branch is a
Laurent series after $t=c+X^2$. Indeed factor $\Delta$ and
the leading coefficient into linear factors. Each factor is
a monomial times a constant times $1+$ a strictly smaller
term throughout the annulus, with the same choice throughout.
Adjoin square roots of the finitely many leading constants.
The series converge on each closed interior radius since $p$
is odd. Linear equations need no square root.

**Degree bound for the series.** After subtracting its constant
coefficient, let $j$ be any exponent attaining least term
valuation at a rational radius in $X$. Then $0<|j|\le4$.
On a disk with parameter $t-t_0$ one has $1\le j\le2$.
For a proof, scale the variable to that radius, and scale
the nonconstant part of the function to have least valuation
zero. Its reduction $g$ is a nonconstant Laurent polynomial.
The transformed equation, divided by a coefficient of least
valuation, reduces to a nonzero polynomial of degree at most
four in the variable (two on the disk). It vanishes upon
substitution of $g$. Thus the reduced rational function $g$
has degree at most that bound. Explicitly, writing $g=P_1/Q_1$
in lowest terms, $Q_1 W-P_1$ divides the reduced equation by
Gauss's lemma. This bounds all indicated exponents. Reduction
of the series is legitimate since only finitely many terms
survive at an interior radius and products reduce termwise.

### 5.2. The case $T<\delta$

On the disk $v(\tilde t-t)>T$ there is a branch giving $w$ and
carried into itself by the block action. To see this, center
it at the constant term of $t$ in the $\pi_e$ basis, at
distance $\delta$. The disk contains no mark. Adjoin the
square roots for its two branches at this center, a quadratic
cost. Thus the conjugate point lies on the same analytic branch.

On this disk the first power of the local parameter strictly
dominates all higher powers in the change of $w$. Indeed the
product of the two branch derivatives (one derivative for a
linear equation) is a rational function without zeros or poles
on the disk. On every smaller radius it reduces after scaling
to a nonzero constant by factoring its numerator and denominator.
Hence each derivative reduces after scaling to a constant,
since the reductions are polynomials on the disk and the
Gauss valuation of a product is additive. A dominant term
of order two in the change of $w$ would give a nonconstant
reduction of the derivative, since two is a unit and
differentiating any higher term cannot increase its scaled
absolute value. The degree bound excludes any other dominant
power. Applying this with center $t$ yields
$$
                       \Psi(\delta)-\delta=v(w').           \tag{6}
$$
In particular for fixed $c,T$ with $T<\delta$, at most two
distinct prime blocks can occur, by the two possible derivative
valuations and strict increase in (2). Distinct primes give
distinct $\delta$ by the denominator.

### 5.3. Open annuli, including $T=\delta$

For a given nearest mark $c$ set aside $T=0$ and the positive
distances between $c$ and other marks. There are at most $M$
such radii. They lie in $\Gamma$, so (6) applies there. The
remaining possibilities lie in at most $M$ open intervals
of positive $T$. On each take one of the at most two series
from §5.1 with $t=c+X^2$. Write it as
$$
               w=w_0+\sum_{j\ne0} a_j X^j,\qquad
               W(T)=\min_{j\ne0}(v(a_j)+jT/2).
$$
This is a minimum of at most eight relevant lines by §5.1.
It has at most seven breaks. One may restrict to rational
radii throughout, since the coefficients have rational valuations.
At a break, $(j-j')T/2\in\Gamma$ for some $0<|j-j'|\le8$,
so $T=\delta$ is impossible and (6) bounds the number of
blocks by two. Here the square roots of the leading constants
in the expansions have already been included in $K$.

On each remaining linear interval one nonzero $j$ dominates,
and for an occupied radius
$$
           \Psi(\delta)-\delta=W(T)-T.                      \tag{7}
$$
When $T<\delta$ differentiate the series. The dominant term
stays dominant under $X\,d/dX$ since $p>23$ and
$0<|j|\le4$. Then use (6) and $dt/dX=2X$.
When $T=\delta$, adjoin $X$ with $X^2=t-c$. A generator of
the block action extends to an automorphism of the algebraic
closure fixing the coefficients of the series. The leading
residue of $(t'-c)/(t-c)$ is a primitive $e$th root of unity
by the $\pi_e$ expansion in §3. Thus the residue of $X'/X$
has order $e$ or $2e$. The dominant $j$th power changes by
a unit factor in the difference, giving
$\sigma=v(w_{\rm conj}-w)=W(T)$. This is (7).

For a fixed $T$ equation (7) permits at most one block since
the left side is strictly increasing in $\delta$ and the
relative denominators are different. We bound the number
of **different** occupied radii in this linear interval.

* At most one has $W(T)\le0$. If $v(w_0)<0$, the value
  $W(T)=v(w_0)$ is necessary for a unit. Otherwise $W(T)=0$
  is necessary among these radii. The slope is nonzero.
* Set aside the breakpoints of $\Psi$ that are occupied
  radii. They cannot equal $\delta$ since $e>2p$. If
  $T<\delta$ then $T\in\Gamma$ by approximation by the
  constant term. As $0<T<1/(p-1)$ these breakpoints are
  $1/(p^j(p-1))$ with $1\le j\le v_p(a)$. The extensions
  used in §5 do not change $v_p(a)$.
* For any two remaining radii $T_1<T_2$, the corresponding
  values of $t$ have distance $T_1$ in valuation. Their
  $w$ values have distance $\min(W(T_1),W(T_2))>0$ since
  the constant in this branch is the same and the two
  nonconstant parts have distinct valuations. Consequently
  $$
                \Psi(T_1)=\min(W(T_1),W(T_2)).               \tag{8}
  $$
  If the slope is positive, every radius except possibly
  the largest must satisfy $\Psi(T)=W(T)$. There is at most
  one such radius since the slopes of $\Psi$ are at least
  $p$ and the slope of $W$ is at most two. For a negative
  slope three ordered radii contradict (8) applied to the
  two pairs with smallest first member. In either case at
  most two remain.

Thus every linear interval holds at most $3+v_p(a)$ distinct
prime blocks. The argument uses the relation between points
of **different** blocks. A single orbit may exist even when
the two valuations are arbitrarily small.

## 6. The local bound and a real loophole for one block [proof-review]

Combining the preceding counts, the number of distinct prime
blocks $e>2p$ not dividing the original ramification index $a$
is at most
$$
 4+4\cdot 2\cdot M
       \left[2M+2M\{14+8(3+v_p(a))\}\right]
          < 10^6(1+v_p(a)),\qquad M=20.                     \tag{9}
$$
We counted four exceptional valuations, at most four unit
normalizations, two components, $M$ choices of nearest mark,
the marked radii and at most $M$ annuli with two branches each.
The generous constant is for uniformity. It is not an estimate
of the first degree where a counterexample exists.

**A single block really can survive.** Fix $p=29$, $e=67$,
$P_0=p^3=24389$, $a=2^{15}=32768$. Take $\varpi^a=p$ and
$b=\varpi^{(P_0-1)/e}=\varpi^{364}$. This setting uses only a
tower of square roots. The same sparse support as the equation
$\sin(P_0\theta)=b\sin\theta$ gives
$$
              z^{P_0}-z^{-P_0}-b(z-z^{-1})=0.              \tag{10}
$$
In the local field $K=\mathbb Q_{29}(\varpi)$ take
$\tau^e=\varpi$. Substitute $z=1+\tau Y$ and multiply by
$z^{P_0}/\tau^{P_0}$. The result is integral with reduction
$2(Y^{P_0}-Y)$. Indeed in the numerator $z^{2P_0}-1$
reduces in characteristic $p$ to $2(\tau Y)^{P_0}+(\tau Y)^{2P_0}$.
All terms with a factor $p$ have valuation strictly greater
than $v(\tau^{P_0})$ since $P_0<ae$. The second part is
$-\tau^{P_0-1}z^{P_0-1}(z^2-1)$. Hensel lifting at $Y=1$
gives a root of local degree exactly $e$ by its distance
from 1. Its conjugates have distance $1/(ae)$, and their
$P_0$th powers have distance $P_0/(ae)$. This is a **local**
example, without a claim that it represents a prescribed
global field. It explains why checking just one very large
tame cycle would have been a misleading negative test.

## 7. Global proof and exact scope [proof-review]

Take $h>10^6$ distinct blocks. Choose a prime
$p>\max(23,k,h+1)$, and then $h$ distinct primes $e_j>2p$.
For $N\ge\sum e_j$ require the monic input to be congruent
modulo $p^2$ to
$$
               \prod_j ((X-c_j)^{e_j}-p)
                    (X-c_*)^{N-\sum e_j},
$$
with distinct centers modulo $p$. Only the $h$ prescribed
blocks are used. At each of them substituting $X=c_j+\pi_{e_j}T$
and dividing by $p$ gives reduction a nonzero constant times
$T^{e_j}-1$. Lifting its simple roots over an unramified
extension gives exactly the conjugates in §3 when $e_j\nmid a$.
Use three further large primes of good reduction with cycle
types $(N)$, $(N-1,1)$ and $(2,1,\ldots,1)$ and approximate
a monic polynomial with simple real roots as in
[Sine Generators §6.2](Wall-Sine-Generators.md). Transitivity,
double transitivity and a transposition give $S_N$. Rational
approximation with denominators prime to these moduli gives
infinitely many inputs.

For any number field of definition of the projective generator
tuple, every local ramification index $a$ at $p$ must satisfy
$$
               \#\{j:e_j\nmid a\}<10^6(1+v_p(a)).           \tag{11}
$$
Otherwise (9) fails. For a tower with each relative degree
at most $k$, all prime factors of each ramification index are
at most $k$, since each local factor is at most the relative
degree of that step. Hence $p\nmid a$ and $e_j\nmid a$ for
all $j$. This contradicts (11) and proves the theorem.

Even if the full equation is required only at a single root
with coefficients in this same tower, the input stays
irreducible over it. The Galois closure of the tower has no
prime divisor above $k$ in its group order, by successively
taking the normal closures of all conjugate steps. The
intersection with the input splitting field therefore leaves
at least $A_N$ acting by normality and simplicity. Thus a
nonconstant generator separates all the slots and the equation
holds on them all. The usual tangent half-angle generator
can append $i$ by one quadratic step.

In particular **any** preparation over a number field with
one absolute ramification index at $p$ coprime to $p\prod e_j$
fails, irrespective of the degrees of its other local factors.
A single large radical can violate
that hypothesis. For instance a real root of $X^{\prod e_j}-p$
already absorbs all the specified indices locally. This removes
the obstruction at this place and does not construct the
global generator.

## 8. Repeated sparse steps and the final field [proof-review]

The generator hypothesis in §2 can be relaxed using **one extra
simple slot at the same place**. This gives a different restriction
on whole towers. In this section take $h>10^6$ as before and
$N\ge 1+\sum e_j$. Reserve a rational local root by using a
simple center $c_*$ in §7 and putting any remaining filler roots
at a further distinct center. Choose $p>h+2$. At the simple
center Hensel's lemma gives a degree-one place of $\mathbb Q(\alpha)$.

**Theorem.** Consider any number-field tower
$\mathbb Q=K_0\subset K_1\subset\cdots\subset K_l=L$ that
contains $\alpha$ at the end. At each step allow either relative
degree at most $k$ or adjoining one nonzero root of (1) over
the previous field. There is no bound on the length, on the
frequencies or on the relative degrees of the latter steps.
This includes ordinary trinomial steps of arbitrary degree,
by shifting one exponent to zero. Then at least one of the
following occurs in the extension $L/\mathbb Q(\alpha)$:

1. Some relative ramification index above $p$ is divisible by $p$.
2. All but at most $10^6$ of the $e_j$ occur as divisors of
   relative ramification indices above $p$, possibly at different
   places.

In particular one cannot finish in the target field itself,
or in any extension of it obtainable by a tower of steps of
degree at most $k$. It is the field containing **all intermediate
values** that is being measured. The result does not require
the immediately useful sine root to lie in the target field.

*Proof.* Suppose all relative indices are prime to $p$, and
let $J$ consist of the primes $e_j$ missing from **every**
relative index. Suppose $|J|>10^6$.

We use the following local fact about
[tame ramification](https://stacks.math.columbia.edu/tag/0EXT).
After enlarging the unramified base, a tame extension of
$\mathbb Q_p$ of ramification index $r$ becomes generated by
$p^{1/r}$. Indeed for a uniformizer $\varpi$ take an $r$th
root of the unit $p/\varpi^r$ by lifting its residue after
unramified extension. The degree then proves equality.
Include the $r$th roots of unity unramifiedly. Thus for finitely
many tame extensions all their conjugates have compositum of
ramification index dividing the lcm of their indices.

First, the Galois group fixing $L$ acts on the input roots
through a group containing $A_{N-1}$ fixing $\alpha$. To see
this take the normal closure $L_*$ of $L$ **over**
$\mathbb Q(\alpha)$ and use the degree-one place above.
Every completion in this compositum is tame over $\mathbb Q_p$
with ramification index prime to all members of $J$, by the
local fact. The input splitting field over $\mathbb Q(\alpha)$
has group $S_{N-1}$. It cannot be contained in $L_*$, since
the other slots include totally ramified blocks of degrees in
$J$ at this very place. The image of the group fixing $L_*$
is therefore a nontrivial normal subgroup of $S_{N-1}$.
It contains $A_{N-1}$. This proves the assertion for $L$ too.

Let $i$ be the first index for which $\alpha\in K_i$.
The action fixing $K_{i-1}$ contains $A_{N-1}$ and moves
$\alpha$, so it is transitive. Hence the degree of $\alpha$
over $K_{i-1}$ is still $N$. This step must be
$K_i=K_{i-1}(z)$ with $z$ a root of (1). Choose a local
embedding of $K_{i-1}$ by restricting one of $L$ over the
degree-one place. Its absolute index at $p$ is tame and
prime to all members of $J$.

For each $e_j\in J$, extend this **same** embedding of
$K_{i-1}$ to $L$ sending $\alpha$ to a member of block $j$.
Transitivity just proved makes every such choice possible.
The resulting local field has absolute ramification index
$e_j r_j$, where $r_j$ is prime to $p$ and to every member
of $J$. By the local fact a single common local base $K$
of ramification index dividing the lcm of the $r_j$ and the
index for $K_{i-1}$ can contain the chosen $K_{i-1}$ and
place all these copies of $L$ inside the respective $K(\pi_{e_j})$.
Take enough unramified constants and the indicated roots
of $p$ for this base. Each copy of $z$ is outside $K$, since
$K_{i-1}(z)$ contains its ramified $\alpha$. Thus one and
the same equation (1) over $K$ has whole blocks for each
$e_j\in J$. Formula (9) with $v_p(a)=0$ contradicts $|J|$.
This proves the theorem.

**Limit of this extension.** A large preliminary radical
can already incur the required extra ramification. The proof
does not rule out arbitrary chains that have it. The target
extension itself being tame at the indicated blocks does not
mean that an arbitrary field of settings over it is tame.

## 9. Replay and decision

[WALL_sine_ramification.py](scripts/WALL_sine_ramification.py)
[exact] checks the moment remainders over both residue rings
at 29 and 401. For each multiset the remainders at $p$ and
$3p$ agree, so the recurrence check covers every exponent
from $p$ onward at those primes. The check of (10) expands
the binomial coefficients through the first surviving power.
The two distances are $1/2195456$ and $24389/2195456$.
On $w^2=1+t$ the script checks the first 24 series coefficients
and the change of distance for two slopes, including equal
and deeper radii. This tests the local distance calculation,
not the universal analytic claim. The unsimplified count in
(9) is $249604+51200v_p(a)$.

**Closed in scope.** For a two-frequency crossing on a preserved
orbit prepared by number fields of bounded step degree, the
simultaneous growth escape from [Sine Generators](Wall-Sine-Generators.md)
is closed. Its argument for *arbitrary* five exponents is still
limited by (13) there. Equation (10) shows why it mattered to
use different blocks together. No individual prime block of
that example gives a contradiction.

**Open.** A proof in the full toolkit can spend large-degree
auxiliary steps and incur extra ramification, use operations
outside the sparse tower class, or work on targets with
squarefree field discriminant that do not present these
blocks. One concrete distinction for future positive attempts
is whether the large radical used to absorb the local indices
can also be used to supply a global generator. Merely making
the local fields compatible is already possible and is not
a solution.
