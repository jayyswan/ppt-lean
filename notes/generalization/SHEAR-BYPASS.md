# Rational shears and offset intersections

2026-12-27 UTC · Codex · full $P$

**Results [proof-review, exact, exact mod p].** One offset of the
power graph of exponent $1+1/n$, with initial slope **one**, gives
an inverse of degree $D=2n+2$ with group $S_D$ at every $n\ge3$.
At 23 and 24 one can use the integer offset distance $2^{n+1}$.
For all $n\ge3$ a fixed rational rule gives degree $D^k$ and
**exactly $4^k$ real conjugates** after $k$ intersections on the
original exponent (§3.1). On the preceding exponent another rule
gives **$6^k$** real conjugates at the same degree.
Every real conjugate is drawable. Each last
kernel contains the product of independent alternating groups.
Over a variable target the full iterated wreath product occurs.
For every odd $n\ge3$ there is also a degree-$D$ symmetric
construction by length alone on a different power (§5).

These are alternative inverse problems. They do not evaluate the
particular primitive $Q^{3/2}B_n$ of Power inversion. §6 explains
the difference for the actual Legendre targets.

## Test

Can one get the inverse degree, symmetric action and iterated
extensions of [Power inversion](POWER-INVERSION.md) while omitting
the critical-point preparation? Keep a nonzero rational slope
in the affine image of a power graph. Use one normal offset and a
coordinate line through the origin. A vertical cut should preserve
the original exponent and give a map of degree $2n+2$. A horizontal
cut on the preceding exponent should give the same degree with
as many as six real branches and a single pole. Check the geometric
group, separately check rational settings at $n=23,24$, and test
the degree of the **coordinate read at the crossing**. A sign lost
in squaring, an imprimitive map, a missing real branch or a
collision of readings would defeat the corresponding claim.

For iteration seek one fixed rational rule working at every depth
with independent alternating groups. Force a long cycle from a
denominator and two permutation types on simple returning branches
at different primes. Try to retain all six real choices above
every real parent. Test whether the same effect can be obtained
with the original length operation for at least one missing index
by discarding a known interior solution of the zero-shear integral.
Compare the actual groups and signatures. None of these substitutions
is to be counted as preparing the original critical shear.

For the vertical cut try also the integer distance $2^{n+1}$.
Retaining the full group here would make even the offset
distance rational. Otherwise check if the quadratic extension
from the first distance costs a sign.

**Iteration on the original exponent.** The vertical map has two
poles of orders $D-2$ and 2. Try to replace the long cycle of
[Legendre trees](LEGENDRE-TREES.md) by a cycle of length
$(D-2)^j$ at every depth and rule out a singleton orbit using the
second pole. Check the inertia bound on the other branches and
whether the shorter cycle still prevents two sibling families
from sharing the same alternating group. Require all four real
choices to persist using just this exponent and slope one.

**Two-step readout test.** Build $f(f(t))-h$ directly for both
cuts. Eliminate the final parameter against the readout at
two good primes, testing for degree loss, repeated readings
or points introduced at poles. This checks the full two-step
construction separately from the group proof.

## 1. Two line cuts on one offset [proof-review]

Let $m\ge2$ be an integer and $b>0$ in $P$. Write
\[
  X=t^m,\quad Y=b t^m(1+mt/(m+1)),\quad v=b(1+t),\quad Q=1+v^2 .
\]
The derivative vector is $m t^{m-1}(1,v)$. Use the power graph
$x^{1+1/m}$ and an affine map. For negative $t$ use $|t|$ as
parameter and multiply its two powers by $(-1)^m,(-1)^{m+1}$
before applying the same map. These operations use
[Defs](../../Pptc/Defs.lean) and
[Transforms](../../Pptc/Geometry/Transforms.lean) [Lean].
On a compact interval away from zero we can offset by either sign of
$d>0$ in $P$. This gives
\[
                     (X,Y)+s(-v,1),\qquad s=\pm d/\sqrt Q.
\]

| cut | equation | remaining coordinate |
| --- | --- | --- |
| vertical $x=0$ | $X^2 Q=d^2 v^2$ | $Y+X/v$ |
| horizontal $y=0$ | $Y^2 Q=d^2$ | $X+vY$ |

For a real solution away from zero the corresponding sign always
exists. The vertical equation rules out $v=0$. There are finitely
many candidates, so rational windows isolate a parameter and
rational rectangles isolate a crossing. The input subarc for
the offset is obtained by cropping in $X$ on the chosen branch,
with a sufficiently large height window. The offset only needs
the **base** arc to be regular. Use `inter_x` or `inter_y` and,
if needed, intersect a circle of radius $d$ centered at this
point with the original cropped arc to get the base point. This
is isolated since the squared distance to a fixed point is a
nonconstant polynomial in $t$. The base coordinates give $t$
by division. Thus all real solutions are available, including
at a tangency. Zero levels can be handled by the displayed factors.

### 1.1 Keeping the original exponent

Take $m=n$ and $b=1$. The equation with $h=d^2$ is
\[
             t^{2n}(t^2+2t+2)-h(1+t)^2=0.                     \tag{1}
\]
For $h=4\cdot 2^{2n}$ or $5\cdot 2^{2n}$ its actual support
is $D,D-1,D-2,2,1,0$.
There are exactly four real solutions. Indeed on dividing by
$(1+t)^2$ the left power term becomes
$G=t^{2n}(1+(1+t)^{-2})$. Its derivative is
\[
 2t^{2n-1}\big(n(1+t)^3+(n-1)(1+t)+1\big)/(1+t)^3 .
\]
Left of $-1$ there is a single minimum, below $h$ by $t=-2$.
Between $-1$ and zero and to the right of zero there is one
solution apiece. The two offset distances are $2^{n+1}$ and
$2^n\sqrt5$ respectively.
§4 verifies that the ordinate alone has degree 48 and 50 and
full symmetric group at the two requested indices.

**One slope works at every index.** With $w=1+t$ the three
critical points away from the zero and pole fibres satisfy
\[
                 nw^3+(n-1)w+1=0 .
\]
This cubic is irreducible over $\mathbb Q$. A rational zero
would be $-1/j$ for a positive integer $j$, forcing
$n=j+1-(j+1)/(j^2+1)$, impossible for $n\ge3$.
Its roots have three distinct critical values. Indeed the
equivalence by equality of critical values is Galois invariant,
so a collision would give equality of all three. At any prime
dividing $n$ the cubic has a simple root reducing to 1. This
root is a unit, while at least one other has negative valuation
by the product. The value
$G=(w-1)^{2n}(1+w^{-2})$ has positive valuation at the first
and negative at the latter. None of the three values is zero,
as the two zeros from $w^2+1$ are simple and $w=1$ is not a
root of the cubic.

The group lemma below now gives $S_D$ over $\mathbb C(h)$.
Putting $h=d^2$ preserves it. The resulting subgroup has
index at most two and still has a transposition since this
base change is unramified at each of the three simple branch
values. Thus one can take rational distances with $d^2>G(-2)$
and retain the full group for every $n$ by
[Hilbert irreducibility with real approximation, Serre §§3.3–3.5](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=42).
The ordinate has rational function degree at most $n+2<D$.
In an $S_D$ fibre it cannot be constant by degree and cannot
identify just some points by double transitivity.

**Group lemma.** For a rational map over $\mathbb C$ assume
all branch values outside $0,\infty$ have a single simple
ramification each, and there is at least one simple zero.
The group is symmetric. Indeed the subgroup normally generated
by the corresponding transpositions is generated by all their
conjugates. On its orbits the monodromy is cyclic, generated
by the loop about zero, since the remaining two loops are
inverses in the quotient. This cyclic action is transitive and
the generator fixes an orbit by the simple zero. Thus there is
only one orbit and a transitive group generated by transpositions
is symmetric. For $G_b$ the two roots of $b^2(1+t)^2+1$
are simple zeros.

## 2. Six choices at each crossing [proof-review]

Now take $m=n-1$, $b=8m$, $L=m+1+mt$. The horizontal cut
gives the polynomial
\[
        F(t)=t^{2m}L^2(1+b^2(1+t)^2)=u,\qquad d=b\sqrt u/(m+1).
                                                                 \tag{2}
\]
The support of $F-u$ for $u>0$ is exactly $0,D-4,D-3,D-2,D-1,D$.
Its derivative is
\[
 F'=2t^{2m-1} L (1+t)
      \big(m(m+1)(1+b^2(1+t)^2)+b^2 t L\big).
\]
For $1<u<9/4$ there is one real root between each pair of
consecutive entries of the following list.
\[
      -3,\quad -1-1/m,\quad -1-1/(2m),\quad -1,\quad
      -1+1/m,\quad 0,\quad 1 .
\]
At the second, fourth and sixth entries the values are $0,1,0$.
At the third the value exceeds $17/4$, and at the fifth it is
at least $4\cdot65/16$ since $(1-1/m)^m\ge1/4$. The outside
entries give values above $9/4$. The derivative has room for
only five distinct zeros. The two roots of its quadratic factor
are the simple local maxima on either side of $-1$.

The right maximum is strictly larger. At $0<z<1/m$ the ratio
$F(-1-z)/F(-1+z)$ is
\[
       \left(\frac{1+z}{1-z}\right)^{2m}
       \left(\frac{1-mz}{1+mz}\right)^2 <1
\]
by strict convexity of $\operatorname{artanh}$ on the positive
interval. Compare at the left maximum. Thus the three nonzero
finite critical values are distinct and simple. The group lemma
applies by the simple zeros from $Q$.

For any $0\le a<1$ set
\[
                   f(t)=4(F(t)-2)+a,\qquad I=(-3,1).
\]
Every real target $x\in I$ gives $u=2+(x-a)/4\in(1,9/4)$.
All six real preimages belong to $I$ again. A real child must
have a real parent, so $f^{\circ k}(t)=h$ for $h\in I$ has
exactly $6^k$ distinct real roots. They are all obtained by
iterating the same offset rule. Only the distance depends on
the parent once $m,a$ are fixed.

### 2.1 Full group over a variable target

The geometric monodromy at each depth $k$ is the full iterated
wreath product of $S_D$. Let $c$ be the right maximum point and
$M=f(c)$. Then $M>8$ and $M$ is strictly larger than the
absolute value at every other finite critical point.
For $s\ge M$ we have $f(s)>s$ and $|f(t)|<f(s)$ for
$|t|<s$, by the positive coefficients of $F$ on its support
and the lower bound $f(t)\ge-8$. Hence $f^{\circ k}(c)$
is new at depth $k$, attained by no other critical orbit up
to and including this depth. The chain rule shows that a loop
there transposes just two leaves in one sibling set, with
all higher levels fixed. Indeed the critical point at this
value is just $c$ for the iterate and is simply ramified.
The stabilizer of any parent acts as $S_D$ on its children
since that parent is transcendental and generates a rational
function field containing the original target. Conjugating
this transposition gives all the individual transpositions
in every sibling set, since the parents are transitive.
This proves the claim inductively.

For any preassigned finite depth one may therefore retain the
full group over $\mathbb Q$ at a rational $h\in I$ by Hilbert
irreducibility. Taking $a$ rational and $h=3-\pi$ instead
works at **all** depths over $\mathbb Q(\pi)$ by transcendence.
The latter choice concerns $P$. The next argument keeps the
settings rational at all depths and proves independence of the
alternating groups without assuming independence of signs.

## 3. Fixed rational settings at unbounded depth [proof-review]

Take $a,h$ in $(0,1)$, allowing $a=0$. Find two different
primes $p>D$ and residues $r$ at which $F(t)-F(r)$ is squarefree
of degree $D$. At the first require factor degrees $1,D-1$.
At the other require a single factor of degree two and all others
of odd degree. These primes exist. First specialize $F(t)-u$
to a rational level with group $S_D$ by §2 and Hilbert
irreducibility. Then use [Frobenius density for factorization
types](https://websites.math.leidenuniv.nl/algebra/chebotarev.pdf#page=7),
including the type of a transposition, so there is a linear
factor at both primes. The search itself needs no such level.
Require
\[
        h\equiv r,\qquad a\equiv r-4(F(r)-2)\pmod p .
\]
Take also $q>D$ different from both with $v_q(h)=-1$,
$v_q(a)\ge0$ and the leading coefficient of $f$ a unit.
For example take the product $M_0$ of the two primes and
$q>M_0$ avoiding the leading coefficient. Use denominators $q$
and $M_0+1$ for $h,a$, respectively, lifting numerators by CRT
in $[0,M_0)$. The numerator for $h$ is nonzero since 0 is
critical.

At $q$ every depth-$j$ preimage has valuation $-1/D^j$ by
leading term domination. Even over the maximal unramified
extension the degree is therefore $D^j$. The tree group has
no prime divisors above $D$, so inertia is tame and cyclic.
This gives a single $D^j$-cycle on the leaves. At either $p$,
the inverse branch at $r$ returns to $r$ residually, by the
congruences and the simple root test. Iterate it by Hensel
lifting. At every depth Frobenius at this parent acts by the
indicated pattern on its children. The whole level is transitive
by the long cycle, so the stabilizer of **each** parent acts
transitively on its children and has both types. A $(D-1)$-cycle
gives double transitivity and the second type powers to a
transposition, giving $S_D$.

Consequently the kernel of forgetting level $j$ contains the
direct product of $A_D$ over all $D^{j-1}$ parents, by the
[diagonal argument in Legendre trees §2.1](LEGENDRE-TREES.md).
To recall why it applies to even $D\ge8$, the $D^{j-1}$-st
power of the long cycle gives a $D$-cycle at every parent.
Normality in the local $S_D$ makes the commutator of the
kernel subdirect onto all $A_D$. A proper subdirect product of
these simple factors would identify two of them diagonally.
Inductively, alternating permutations of siblings then force
all factors within a sibling family to be identified. Relabel
using $\operatorname{Aut}(A_D)=S_D$. The normalizer of that
diagonal acts by the same child permutation at each sibling
up to permuting the siblings. But a power of the long cycle
acts as a $D^2$-cycle on the family of children, impossible
since a $D$-th power in $S_D$ cannot be a $D$-cycle.

Finally the actual horizontal reading
\[
             R(t)=t^m\left(1+\frac{b^2}{m+1}(1+t)L\right)
\]
has degree $m+2<D$. It cannot identify all the siblings.
Identifying any two of them would identify all by double
transitivity. Identifying leaves from different parents is
also impossible by moving one leaf within its sibling set
while fixing the other. Thus the reading generates the entire
leaf field, of degree $D^j$, and complex conjugation fixes
exactly $6^j$ readings. One can recover $t$ from the coordinate
by taking the linear gcd of $R(T)-R(t)$ and $f^{\circ j}(T)-h$.
These statements apply as well to the full groups in §2.1.

### 3.1 The two poles on the original exponent [proof-review]

This time use **only** the graph of §1.1 with $b=1$. Write
$M=2n=D-2$, $C=4\cdot2^M$, and
\[
       f(t)=G(t)-C+a,\qquad G(t)=t^M(1+(1+t)^{-2}).
\]
Take $0\le a<1$, $0<h<1$. A parent $x\in(-3,3)$
prescribes $d=\sqrt{C+x-a}$, so $G(t)=d^2$ has four real
roots, all again in $(-3,3)$. Indeed $G(-2)<C-4$ and
$G(-3),G(3)>C+3$. The crossing reads $Y+X/(1+t)$ from
§1, of rational function degree at most $n+2$. No preimage
of a finite target can pass through a pole, since infinity
is fixed.

Choose the two returning primes of §3 using instead the
polynomial obtained by clearing $(1+t)^2$ in $G(t)-G(r)$,
with $r\ne-1$ residually. Again §1.1 and Frobenius density
give the primes. Require $h\equiv r$ and $a\equiv r+C-G(r)$
at them. Also choose $\ell\mid n$ prime and require
$a\equiv C\bmod\ell$. Take a prime $q>D$ at which $a$ is
integral, $v_q(h)=-1$, and the cubic of §1.1 has simple
roots distinct from $w=0,1$ in reduction. CRT as before
works, including $\ell$ in the modulus for $a$. The numerator
and denominator of $G$ are coprime even in reduction at $q$.
The only nontrivial ramification indices there are $M$ and 2
by the derivative of §1.1 and the pole orders.

**Transitivity.** At $q$ continue the branch near infinity.
A parent $x$ at depth $j-1$ on this branch has valuation
$-1/M^{j-1}$. Its field over the maximal unramified local
extension has degree exactly $M^{j-1}$, inductively from $h$.
Indeed there are $M$ children near infinity with valuation
$-1/M^j$ and two near $-1$ with
$v_q(t+1)=1/(2M^{j-1})$. The counts are the pole orders
by reduction of the homogeneous fibre, and the valuations
follow by balancing the pole terms. Thus the parent stabilizer
contains a subgroup transitive on each of these two subsets
by the valuation denominators. In particular it fixes no
individual child. If level $j-1$ is transitive, this same
stabilizer has a $(D-1)$-cycle from the first returning
prime by conjugation. The only possible nontransitive action
containing that cycle would fix one child. This proves
transitivity inductively. As before the second prime now
gives $S_D$ at every parent.

**Inertia and independence.** Tame inertia at $q$ has order
**exactly** $M^j$ on the tree through depth $j$. Here are
details of the upper bound, which cannot be inferred just
from the existence of the long branch. Over the maximal
unramified field group children by their residues. Inertia
fixes residues, and the sizes of these clusters counted
with multiplicities are the indices of the reduced map
over the reduced parent. This follows by factoring the
primitive homogeneous fibre polynomial into primitive linear
factors before reducing, with degree unchanged by good
reduction. If an inertia power fixes a parent, its orbits
within a cluster need not in general have lengths dividing
the cluster size. Here a cluster of size $M$ occurs only
at $0$ or infinity. Near either point the exact local map
in source and target coordinates centered at the point
and its image is $z^M$ times a unit series. Taking an
$M$-th root of the unit over the unramified completion
and changing coordinates gives $z^M$. Thus the inertia
power has order dividing $M$ on this cluster as it fixes
the $M$-th roots of unity. For sizes one and two the same
bound follows immediately since $M$ is even. Inducting
gives the upper bound. Tameness follows from $q>D$ and
the tree group order. The negative-valuation branch gives
the matching $M^j$-cycle by its degree over the unramified
field, so a generator raised to $M^{j-1}$ belongs to the
last kernel and is nontrivial on at least one sibling set.
Hence the local projections of that kernel contain $A_D$.

If a diagonal occurred in the commutator, all $D$ sibling
parents in one family would be identified as in §3. Use the
family over the depth-$(j-2)$ vertex on the branch at infinity.
An inertia generator raised to $M^{j-2}$ rotates $M$ of the
parents and acts as an $M^2$-cycle on their descendants along
the branch near infinity. Here the branch consists of all
successive negative-valuation choices. The diagonal normalizer
would give a permutation $\sigma\in S_D$ whose $M$-th power
contains an $M$-cycle. The originating cycle would have length
$L$ with $L/\gcd(L,M)=M$, forcing $L=M^2>D$. This proves
independence. The reading separates leaves as in §3 and has
degree $D^j$ with $4^j$ real conjugates.

**Full geometric group.** The three simple critical points
from the cubic of §1.1 have pairwise disjoint forward orbits,
with no repetitions, also avoiding the orbits starting at
$0,-1,\infty$. Indeed at $\ell$ one root $w$ reduces to 1
and both others have negative valuation, since reduction
gives a simple linear equation with a unique integral lift.
For $t=w-1$ the first orbit stays in the open unit disc by
$a-C\equiv0\bmod\ell$. For the other two, negative valuations
are multiplied by $M$ at each step. By transitivity on the
three critical points we can choose the valuation putting
any one of the three inside and the other two outside.
This separates the orbits and proves the assertion. The
simple new branch argument of §2.1 applies verbatim, giving
the full wreath product over a variable target.

## 4. Certificates at the first two missing indices [exact, exact mod p]

Run [shear_bypass.py](scripts/shear_bypass.py) from the repository
root with Python, python-flint and SymPy. For the horizontal cut
these rational choices work unchanged for every depth.

| $D$ | $a$ | $h$ | $(p,r)$ for the long cycle fixing one point | $(p,r)$ for the transposition power |
| --- | --- | --- | --- | --- |
|48|$2519/3266$|$1364/9803$|$(101,59)$|$(97,1)$|
|50|$886/1835$|$4534/11027$|$(109,46)$|$(101,5)$|

The last column has patterns $(1,1,2,7,37)$ and
$(1,1,1,2,5,15,25)$. For the **vertical** iteration of §3.1
the data are as follows, with $\ell=23,2$ respectively.

| $D$ | $a$ | $h$ | $(p,r)$ for the long cycle fixing one point | $(p,r)$ for the transposition power |
| --- | --- | --- | --- | --- |
|48|$1131/56333$|$8362/225341$|$(101,8)$|$(97,2)$|
|50|$12584/20807$|$8821/20809$|$(103,22)$|$(101,45)$|

The last patterns here are $(1,1,2,7,37)$ and $(1,2,47)$.
The script checks the derivatives, the
seven strict level tests, the valuations and both returning
conditions. For a separate check of the **first** reading
it forms the matrix of multiplication by the remaining coordinate
in the parameter algebra. For the single vertical cut use
(1) with scale $h/2^{2n}$. For the length use §5. At each
of the first two primes both
parameter and reading polynomials are squarefree irreducible
of degree $D$. Each entry records the prime, trace and norm
of the reading. The last two primes give types $1,D-1$ and
a transposition power on the parameters. Thus all nine
readings have full degree and symmetric group over $\mathbb Q$.

| cut | $D$ | first | second | long | swap |
| --- | --- | --- | --- | --- | --- |
|vertical scale 4|48|229,193,156|457,268,307|239|199|
|vertical scale 4|50|131,29,47|283,56,81|491|163|
|vertical scale 5|48|263,97,64|479,457,288|181|101|
|vertical scale 5|50|2333,421,1844|2459,1508,283|331|281|
|vertical tower|48|281,127,223|349,124,127|101|97|
|vertical tower|50|191,45,61|431,207,34|103|101|
|horizontal|48|283,14,151|719,81,258|101|97|
|horizontal|50|499,457,393|607,78,130|109|101|
|length|48|281,101,140|349,49,31|263|167|

For scale 5, even over $\mathbb Q(\sqrt5)$ the group is
still symmetric. The primes 479 and 2459 split there and
supply odd full cycles. The relative group has index at
most two and therefore cannot be proper.

### 4.1 Two steps, checked without the group argument [exact mod p]

At the two primes below, the script forms the monic numerator
$M$ of $f(f(t))-h$ and checks that no pole occurs. For the
actual coordinate $U/V$ it interpolates
\[
       \operatorname{Res}_t(M,zV-U)/\operatorname{Res}_t(M,V)
\]
at $D^2+1$ nodes with one extra check. Both $M$ and this
polynomial are squarefree of degree $D^2$ in every test. The
entries are the trace and norm of the terminal coordinate.
These are separation tests. Irreducibility over $\mathbb Q$
at this depth follows from §3.

| cut | degree | 1000003 | 1000033 |
| --- | --- | --- | --- |
|vertical|2304|983619,508991|983649,283410|
|vertical|2500|16384,504951|16384,728561|
|horizontal|2304|328494,15189|418579,698450|
|horizontal|2500|536464,100093|479600,72428|

**Why the same magnitude twice [proof-review].** The vertical
traces are exactly $-16384$ and $16384$. In (1) varying $h$
does not change any power sum through $n+1$ by Newton, or the
trace of $1/(1+t)$ by the logarithmic derivative at $-1$.
By division this includes the ordinate $Y+X/(1+t)$.
At $h=0$ it vanishes on the zero at the origin, and at
$\alpha=-1\pm i$ it equals $-\alpha^{n+1}/(n+1)$ since
$1/(1+\alpha)=-(1+\alpha)$. Multiply the sum by $D$ for
two levels. In fact this gives the trace at every depth
by multiplying the first trace by $D^{j-1}$.

## 5. An even degree from a length alone [proof-review]

Take odd $n\ge3$, $m=n+1$ even and $D=2m$. Put
\[
             g(w)=\int_0^w z^2(z^2-1)^{m-1}\,dz.
\]
Use the degree-$D+1$ inverse on the zero-shear graph of
exponent $1+1/(2m)$ in [Legendre trees §1](LEGENDRE-TREES.md).
For $0<a<1$ rational, $g(1)<g(a)<0$. There is a unique
solution of $g(w)=g(a)$ on each of $w>1$ and $w<-1$, and
the only interior solution is known in advance. The two marks
from the origin have rational lengths $2m(\pm g(a)-g(1))$.
The widths are $(w^2-1)^m$. In particular this uses no rule
for inverting on the interior.

The remaining equation is
\[
                     (g(w)-g(a))/(w-a)=0 .                       \tag{3}
\]
Over a variable $a$ its group is $S_D$. For completeness,
$g$ has a single 3-cycle and two $m$-cycles at its three
finite branch values. An $m$-cycle cannot move blocks of
a nontrivial block system because $\gcd(m,2m+1)=1$ and
its support would be a union of blocks. A single block is
too small since its size is at most $(2m+1)/3$. Primitivity
and the 3-cycle give the alternating group by
[Jordan's theorem](https://arxiv.org/pdf/1209.5169#page=1),
and $m$ even gives the full symmetric group. Marking the
one root $a$ passes to the point stabilizer. This proves
the group assertion, including after extension to algebraic
constants. Hilbert irreducibility gives rational $a\in(0,1)$
retaining the group. The width of degree $D$ as a polynomial
in $w$ cannot be constant on the fibre of (3), since its
degree-$(D-1)$ coefficient is zero whereas that of the monic
normalization of (3) is $a\ne0$. Double transitivity again
gives degree $D$ for the reading.

For $n=23$, $a=1/2$ works by §4. All powers $0,\ldots,48$
of (3) occur by the exact division in the script. For even $n$ this same
choice of $m=n+1$ would make $g$ strictly increasing, leaving
no exterior solution at an interior level. This argument
therefore gives no degree-50 length example.

## 6. What survives for the Legendre problem [proof-review]

Every fixed rational tower of §3, every rational §1.1
example with the stated full group, and the full-group
rational length examples of §5 can be added to the initial
pool of [Legendre trees §5](LEGENDRE-TREES.md) without
supplying either critical square. Indeed their only
nonabelian composition factors are $A_D$ for **even** $D$.
In a finite compositum a quotient onto $S_{11}$ would
factor through one constituent by the commuting-kernel
argument there. None of the extra constituents has such a
quotient. The remaining solvable, degree-ten and restricted
odd steps in that result are unchanged. This assertion
concerns the specified towers only. It does not cover
arbitrary real parameters or a reducible specialization
of the equations. In particular the new constructions
recover the growth and groups of the original proposal
without settling $P'_{23}(c)=0$ or $P'_{24}(c)=0$ for $c\ne0$.
