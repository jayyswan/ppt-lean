# Two inertia cycles and a PowerPoint construction by offsets

2027-01-02 UTC · Codex (GPT-6) · Front 5 · Full $P$

## 1. Decision and test

Can the first ordered polynomial cover in [Golden Slice
§8.3](Wall-Golden-Slice-Global.md) supply a second crossing
for an arbitrary prescribed field? [Real Fibre](Wall-Real-Fibre.md)
turns a given adjacent cosine formula into a drawing. The
existence question is earlier. Test **all** frequencies
$q<n$, allowing arbitrary changes of generator and all the
first branches. Use an input with isolated inertia cycles
of lengths 5 and 7. If denominators allow a different cycle
length from a face of the polynomial, identify how to use
it. Otherwise determine which preparations have to absorb
the cycles, including cyclotomic constants of unbounded
conductor. Test also whether extra roots or several steps
can evade the counting argument.

For a positive test, impose those very cycles on an
offset system. Require a **single global polynomial**
with the cycles, full symmetric group and a readout of
the specified label from its coefficients. Matching the
local data of an unrelated field does not suffice. Within
one hour check one chain from Taylor conditions and
modular factorization to coefficient recovery and isolated
crossing. If the residual points ramify too, the single
cycles are unproved. If the extracted settings do not
reproduce the entire polynomial, or the crop fails, the
proposed drawing fails. These checks test the proof, not
an estimate of the prevalence of the family.

As a boundary test try $n=12$, $q=5$ with
$T=1/(29^7\cdot31)$, $b=1/29^8$. At 29 the constant and fifth
degree terms balance at value $-1/5$, the fifth and
twelfth at $-1$. At 31 the latter balance at $-1/7$.
If the initial forms are simple and the example has
group $S_{12}$, the degree cutoff in Theorem A is
sharp. A failure requires checking which equal-width
patterns genuinely give a single cycle.

Paper arguments below are [proof-review]. The general
equality $P_{\rm Alg}=\mathbb R_{\rm alg}$ remains open.

## 2. The obstruction

Let $K=\mathbb Q(\alpha)$ have degree $n>12$, with group
$S_n$. At rational primes $p_r>2n$, for $r=5,7$, suppose
inertia on the $n$ embeddings contains a **single**
$r$-cycle fixing the other $n-r$ slots. Require
$r\nmid p_r-1$. The two primes may be different.

**Theorem A.** Start over any finite abelian extension of
$\mathbb Q$, including arbitrary cyclotomic constants.
One may adjoin every branch of any finite list of monic
polynomials $G_i(X)-t$ over that base, with no degree
bound. Over the resulting function field there is no
generator of the input algebra with characteristic polynomial
$$
                  C_n(X)-T C_q(X)+b,\qquad 0<q<n,             \tag{1}
$$
where $C_j(z+1/z)=z^j+z^{-j}$. The list can be empty.
The coefficients $T,b$ and the generator can use arbitrary
rational functions of **all** the branches. The same
conclusion holds with the powers $X^n,X^q$ in place of
$C_n,C_q$. One may also start with a number field
unramified at both test primes and then adjoin the
abelian constants. In the unramified case alone one
does not need the restrictions on $p_r-1$.

The statement concerns an identity on the moving cover.
Choosing a **particular algebraic level** before building
the second formula can introduce new ramification. This
case is treated separately below. The theorem imposes no
degree bound on the change of generator. It also covers
Dickson normalization over the allowed constants after
adjoining a square root, since the test cycles have odd
prime orders.

### 2.1. Keeping the inertia action on the first cover

At a chosen prime $p=p_r$, take an element of $p$-adic
inertia acting on the input as the single $r$-cycle.
On any finite set of algebraic constants we can take
a power of it of $r$-power order retaining that cycle
up to a nonzero power. In an abelian local extension
the prime-to-$p$ part of the inertia order divides
$p-1$. Indeed tame inertia modulo wild inertia is
conjugated to its $p$th power by arithmetic Frobenius.
Equivalently, for cyclotomic fields the prime-to-$p$
roots of unity are unramified and the $p$-power part
has degree dividing $(p-1)p^j$ for some $j$. Thus
our element fixes all the required constants, even if
the conductor is divisible by $p$. It fixes unramified
constants as well.

For the monic equations take $l$ the least common
multiple of the degrees $l_i$ and $t=u^{-l}$. Putting
$X=W u^{-l/l_i}$ and multiplying by $u^l$ gives
$W^{l_i}=1$ at zero. Formal lifting in characteristic
zero puts **every** root in $E((u))$, with $E$ the
original constants enlarged by $\mu_l$. This is the
expansion of [Golden review §3](Audit-Golden-Slice.md).
The inertia element fixes $E$, hence acts coefficientwise
fixing the first field.

On nonzero Laurent series use the ordered pair
$$
    v(s)=(\operatorname{ord}_u(s),v_p(\operatorname{lc}_u(s)))
$$
in lexicographic order. This is a valuation. Its final
residue field has characteristic $p$, and our element
preserves the valuation and acts trivially on that
residue field. In particular an element of negative
value can have a pole in $u$ **or** a denominator at
$p$. Without the moving cover just use $v_p$.
The $n$ distinct conjugates of a proposed generator
are series in the first field with the corresponding
input labels adjoined. Thus they have exactly the
prescribed permutation. This argument does not require
a good specialization of the proposed second equation.

### 2.2. Counting roots at a valuation

For any polynomial $H$ and nonzero scale $c$, divide
$H(cZ)$ by a coefficient of least value and reduce.
The number of roots of $H$ of value $v(c)$, with
multiplicity, is the highest minus the lowest surviving
exponent. Their ratios to $c$ reduce to the nonzero
roots of the reduction with exactly those multiplicities.
Indeed normalize each linear factor separately.
Factors of roots of smaller value reduce to constants,
those of larger value to multiples of $Z$, and the
others to the indicated linear factors. The product
of the reductions is nonzero. The same argument with
$c=1$ counts all roots of nonnegative value in the
reduction, including those reducing to zero.

At a nonzero argument a polynomial with $s$ surviving
terms with exponents distinct modulo $p$ has multiplicity
at most $s-1$. Apply the first $s$ powers, starting at
zero, of $Z\,d/dZ$ and use the Vandermonde determinant.

### 2.3. Proof of Theorem A, including denominators

All $r$ moved coordinates have the same value. If
it is nonnegative, all reduce to the same point $x_0$.
Divide (1) by a coefficient of least value and reduce.
This gives a nonzero linear combination of $C_n,C_q,1$
in characteristic $p$, since the leading degrees are
distinct and the polynomials are monic. It has a root
of multiplicity at least $r$ at $x_0$. Pulling back by
$X=z+1/z$ and multiplying by $z^n$ gives a nonzero
polynomial supported on
$$
                         0,\ n-q,\ n,\ n+q,\ 2n .
$$
A lift of $x_0$ is nonzero, and its multiplicity is
at least $r$, also at $x_0=\pm2$. This contradicts
§2.2 since $p>2n$ and $r\ge5$.

Thus the common value is **negative**. At this value
only the leading monomial of each $C_j$ can contribute
to the reduction of $H(cZ)$, for $v(c)$ that value.
All lower powers have strictly higher value within that
summand. The surviving support is contained in
$\{0,q,n\}$. A fixed root of this same value would give
a fixed scale $c$, and all $r$ ratios to it would reduce
to one nonzero point. This is impossible by §2.2.
So the entire level consists of exactly the $r$ moved
roots. Its width gives
$$
                          r\in\{q,n-q,n\}.                    \tag{2}
$$
For the ordinary trinomial the argument with a fixed
scale applies at **every** value directly. Zero roots,
if present, are fixed. Both 5 and 7 must occur in (2)
for the same $q$. This would force $n=12$, proving
the assertion. In particular one 5-cycle already
excludes the adjacent slice for $n>6$.

A useful refinement is that at least one of the two
cycle primes must be absorbed **at every place above
its test prime** by a successful number-field preparation.
More precisely, if at a place of the preparation the
absolute index is prime to $r$, the local inertia subgroup
has index prime to $r$ in absolute inertia and still
contains an element inducing the cycle up to conjugacy.
Indeed work in a finite Galois closure. An $r$-subgroup
generated by an $r$-primary lift of the cycle acts on the
cosets of that inertia subgroup. The coset count is
prime to $r$, so some coset is fixed. Conjugating into
the subgroup preserves cycle type. Adjoining cyclotomic
constants costs no factor of $r$ here. This applies to
presentations of the full input algebra, even if the
preparation is nonnormal. In particular, if (2) fails
for $r$, the sum of local degrees shows that $r$ divides
the degree of the preparation.

### 2.4. Sharpness at twelve [proof-review, exact]

The test in §1 succeeds with the integral multiple
$$
          g=29^8\cdot31\,C_{12}-29\, C_5+31 .
$$
The [replay](scripts/WALL_inertia_cycles.py) checks the
initial forms at the following values, retaining the
zero root for the integral reduction. The left column
identifies the prime and $v_p(X)$, with the last row
covering all nonnegative values.

| Place and value | Reduction used, up to scalar |
|---|---|
| $29,-1/5$ | $31-Y^5$ |
| $29,-1$ | $31Y^7-1$ |
| $31,-1/7$ | $29^8Y^7-29$ |
| $31,\ge0$ | $C_5(Y)$ |

All roots of the displayed polynomials are simple in
the residue closure. At 31 the root zero of $C_5$ is
also simple and lifts to an unramified integral root.
Indeed at value $-1/e$ substitute $X=Y/p^{1/e}$,
clear the least valuation, and remove powers of $Y$
in the reduction. The simple roots lift over the
unramified field with $p^{1/e}$ adjoined. The denominator
of the valuation forces orbit size at least $e$ under
inertia. Thus each prime has exactly the claimed single
cycle and all remaining roots are unramified.
Both primes meet the conditions on $p_r$.

At 23, 13 and 5 the squarefree factor degrees are
$(12)$, $(1,11)$ and $(1,2,9)$ respectively. These
give double transitivity and a transposition, so the
group is $S_{12}$. The nonzero degrees are
$0,1,2,3,4,5,6,8,10,12$. With the $T,b$ of §1,
$2|T|+|b|<2$. Draw $2\cos(12\theta)$ and
$2T\cos(5\theta)-b$. The signs alternate at
$j\pi/12$, so each successive interval contains one
crossing by degree. The corresponding $2\cos\theta$
are the twelve roots in decreasing order. This uses
the [sine, scaling, translation and crop primitives](../../Pptc/Defs.lean#L270)
and [cosine evaluation](../../Pptc/Elementary/SineCosine.lean#L214)
[Lean]. The bound $n>12$ cannot be weakened to
$n\ge12$ for the two specified cycles.

## 3. Leaving roots unused and allowing several steps

Here is a version that does not require any formula for
the readout. It is a lower bound on the exponents used
in a whole calculation. It works with **arbitrarily
many rounds**, and makes no bound on the intermediate
degrees obtained from the sparse equations.

**Local lemma.** Let a valuation with residue characteristic
$p$ be preserved by an automorphism $\sigma$ acting trivially
on the residue field. Suppose it fixes the coefficients of
a nonzero Laurent polynomial supported on $S$ and acts by
a permutation of $r$-power order on the nonzero roots,
$r$ prime, $r\ge |S|$. If any root moves, some positive
difference between exponents in $S$ is divisible by $p$
or by $r$.

Suppose no difference is divisible by $p$. A moved
root and a fixed root cannot have the same value. Indeed
normalize by the fixed root, as before. The orbit provides
at least $r$ roots with the same nonzero reduction, too
many by §2.2. The entire level of the moved root thus
consists of nontrivial $r$-power orbits. Its width is
divisible by $r$. This proves the lemma with no simplicity
assumption, counting repeated roots with their multiplicities.

**Theorem B.** For $k\ge1$ let $\mathcal R$ be any set
of primes $r\le n$ with $r>\max(4,k)$. Suppose a rational
irreducible input of degree $n$ has a single $r$-cycle in
inertia at $p_r>2n$ with $r\nmid p_r-1$ for each $r$.
Use **distinct** $p_r$. Begin over arbitrary abelian
constants. Allow field operations, any finite number of
adjunctions of degree at most $k$ and any number of
equations supported on $0,\pm m_j,\pm q_j$, $m_j>q_j>0$,
with coefficients using everything previously obtained.
Allow even the whole splitting field of each equation.
Write
$$
                 D_j=m_jq_j(m_j-q_j)(m_j+q_j).
$$
If a prescribed input root belongs to the result, then
$$
       \boxed{\quad \prod_{r\in\mathcal R}r\ \le\
                         \prod_j D_j\ <\ \prod_j m_j^4 \quad} \tag{3}
$$
when there is at least one equation. More precisely,
for each $r$ either $r$ or $p_r$ divides some $D_j$.
The conclusion on divisibility applies also with no
equations, in which case nonempty $\mathcal R$ excludes
the construction. Binomials and trinomials are included
by translation of exponents or insertion of zero
coefficients. For arbitrary five-term supports replace
$D_j$ by the product of all the positive pair differences.

*Proof.* Fix an embedding into the local algebraic closure
putting the prescribed root on the moved cycle. Such an
embedding exists by irreducibility. Take the $r$-primary
part of a lift of that inertia element on a finite normal
closure containing the calculation. This fixes all the
abelian constants by §2.1. At any step of degree smaller
than $r$ over a fixed field of previous values, an
$r$-power orbit must be trivial. At the first sparse
step on which the automorphism moves any root, apply
the local lemma. The positive differences are among
$m_j,q_j,m_j-q_j,m_j+q_j,2m_j,2q_j$. Both primes are
odd. This proves the divisibility. The primes charged
for different $r$ are distinct since $p_r>2n$.
The proof also allows a finite base unramified at the
test primes. Here the tower consists of algebraic
operations. It does not model arbitrary transcendental
intermediate steps in $P$.

One can insert the symbolic first cover of §2 before
the tower. Embed its field in $\overline{\mathbb Q}_p((u))$
as there. Extend the coefficientwise inertia automorphism
to an algebraic closure of this series field. The complete
$u$-adic valuation extends uniquely, with residue field
$\overline{\mathbb Q}_p$, so the extended automorphism
preserves the composite valuation and fixes its final
residue field. Take the $r$-primary power on the finite
normal closure of the calculation over the first field,
including the input. This leaves a nontrivial power of the
cycle. The prescribed label can be chosen on that cycle
if the input stays irreducible there, automatic for
$S_n$ over the abelian starting field by the embedding
in §2.1. Otherwise one may require recovery of all labels.

**Extra roots and a short consistency test.** For a
single equation of width $2n$ supported as above with
$m=n$, suppose all its roots are paired in $n$ disjoint
pairs permuted as the input labels. No hypothesis on
the products of the pairs is needed. An $r$-primary
lift moves exactly two $r$-cycles upstairs since $r$
is odd. The level of a moved root then has width $r$
or $2r$. For $n\ge25$ this forces one of $q,n-q$ to
be in $\{r,2r\}$ by the difference list. The sets
for 5 and 7 are disjoint and $10+14<25$. Thus the
same two cycles even exclude arbitrary full pairings
in these degrees. This also works after the first
symbolic cover by the preceding paragraph. Unused
roots break the exact-width test but retain (3).

### 3.1. Existence of the inputs and relation to earlier bounds

One may impose **all** primes $\max(4,k)<r\le n$ at
once. For each $r$ choose a fresh prime $p_r>2n$ not
1 modulo $r$. There are infinitely many, since a number
equal to minus one modulo $r$ and every prime on a given
finite list has a prime factor not 1 modulo $r$ outside
that list. At $p_r$ require the monic input modulo $p_r^2$
to equal
$$
                 (X^r-p_r)\prod_{j=1}^{n-r}(X-j).
$$
The residual linear factors lift separately. The cluster
at zero is Eisenstein of degree $r$, by the constant
term, and is tame. Equivalently substitute $X=p_r^{1/r}Y$,
divide by $p_r$ and lift the $r$ simple roots of
$Y^r-1$ over the maximal unramified extension with
$p_r^{1/r}$ adjoined. Thus inertia is one $r$-cycle.
At three fresh large primes impose squarefree factor
degrees $(n)$, $(n-1,1)$ and $(2,1,\ldots,1)$.
Frobenius then gives transitivity, double transitivity
and a transposition, hence $S_n$. Approximate a monic
polynomial with $n$ distinct real roots at the real
place, using rational coefficients with allowed
denominators. These are simultaneous open conditions.
Fresh ramified primes give infinitely many different
fields.

In particular the right hand product of frequencies
in (3), before taking fourth powers, must be at least
$(\prod_{4<r\le n,\ r>k}r)^{1/4}$ for these inputs.
This grows exponentially for fixed $k$. Indeed for
$2h\le n$ the central binomial coefficient is at least
$4^h/(2h+1)$. The factorial valuation formula gives
each prime at most one contribution per power up to
$2h$, so the coefficient is bounded above by the
primorial through $2h$ times $(2h)^{\sqrt{2h}}$.
Take $h=\lfloor n/2\rfloor$. For one crossing
one may use the more precise divisibility test even if
the unused roots are never read.

[Sine Generators §6](Wall-Sine-Generators.md) and
[Sine Ramification](Wall-Sine-Ramification.md) impose
many blocks at **one** prime. [Wild Sine](Wall-Wild-Sine.md)
excludes bounded rounds with unbounded frequencies over
rational starting data. Here different primes allow one
cycle at a time, the input degree need only fit the
largest cycle, arbitrary cyclotomic constants are free,
and the result counts the product of the frequencies
over any number of steps. It does not exclude arbitrarily
large frequencies or free access to all real solvable
numbers.

## 4. Preparing the first crossing deliberately

For the inputs of §3.1 all the specified tame cycles
can be absorbed by **one real radical**. Set
$$
         R=\prod_{r\in\mathcal R} r,\qquad
         a=\prod_{r\in\mathcal R}p_r^{R/r},\qquad
         \eta=a^{1/R}>0 .
$$
At every place over $p_r$, $v_{p_r}(\eta)=1/r$.
Thus every ramification index there is divisible by
$r$, so $[\mathbb Q(\eta):\mathbb Q]=R$ by the degree
sum and the equation. This is the minimum degree to
absorb **all** these indices. Over unramified constants
locally the extension contains $p_r^{1/r}$, since the
other factors are roots of units of order prime to
$p_r$. The Taylor clusters just constructed therefore
split after unramified extension. For 5 and 7 use
$(p_5^7p_7^5)^{1/35}$. In particular, for the
**adjacent** full slice with $n>12$, neither cycle
length occurs in $\{1,n-1,n\}$. By §2.3 any
number-field preparation for this slice must have
degree divisible by 35. The radical meets this
divisibility requirement exactly.

The power graph and a horizontal line give this positive
root in $P$ [Lean, [Defs](../../Pptc/Defs.lean#L238)].
For a translation $X^{R}-a-t$ the formal first cover
would still fail Theorem A. **Setting $t=0$ first**
really does change the available arithmetic. Nevertheless
the normal closure of the radical is solvable, so the
input still has at least $A_n$ acting on it. This gives
no input root by itself. Rather than stop at local
absorption we now construct a global family passing the
same test with a different PowerPoint operation.

## 5. A family that offsets can actually read

**Theorem C [proof-review].** For each $k\ge13$ put
$n=k2^{k-1}$. There are infinitely many totally real
$S_n$ fields meeting the two-cycle hypotheses of
Theorem A for which **every label is drawable in $P$**.
The inputs are monic rational polynomials. In the
presentation below the settings can be recovered from
the coefficients. More generally impose any finite list
of single cycles of lengths $2\le r\le(k+1)/2$ at
different sufficiently large primes. For prime lengths
$r\ge5$ one can impose $r\nmid p_r-1$ as well.

Use $b_i=1296^i$, $0\le i<k$, and the curve
$w_i^2=X+b_i$. On it take a rational section
$c+\sum_i a_i/w_i$, normalizing $c=1$. Write
$$
 G_a(X)=\prod_i(X+b_i)^{2^{k-1}}
         \prod_{\epsilon\in\{\pm1\}^k}
         \left(1+\sum_i\frac{\epsilon_i a_i}{\sqrt{X+b_i}}\right).
                                                               \tag{4}
$$
This is the offset system of [Local Sections §§2–4](Wall-Local-Sections.md).
The new point for the obstruction is to obtain **one
isolated inertia cycle**, with no other ramification
on the other sheets at that prime. A local direct
factor alone need not give this. Here is the argument.

### 5.1. Isolate an order-$r$ zero

The curve is geometrically integral by the private
branch values of the radicals. Take its smooth projective
model. Write $y_i=\sqrt{b_i}/w_i$, $z_i=1/b_i$ and
append the constant coordinate 1 with node 0.
At $P=(0,(\sqrt{b_i})_i)$ the order-$j$ Taylor row
of these functions is the row of $j$th powers of the
nodes times $\binom{-1/2}{j}$, including the constant
row at $j=0$. Thus imposing vanishing through order
$r-1$ gives $r$ independent conditions. Denote the
resulting system by $V_r$. The next row is independent
too.

We claim that after removing $rP$ there is **no base
point**. At an ordinary point $Q$ over $X=x$ in the
base locus, the evaluation row belongs to the span of
the first $r$ Taylor rows. Thus $y_i(Q)=D(z_i)$ for
a polynomial of degree $<r$ with $D(0)=1$. But
$$
                       (1+xZ)D(Z)^2-1
$$
vanishes on all $k+1$ nodes. Its degree is at most
$2r-1\le k$. It must be zero identically. This forces
$x=0$, $D=1$ and $Q=P$. There the next Taylor row
already prevents a base point after subtraction.
At infinity the evaluation row consists only of the
constant coordinate. At a pole of one of the $y_i$,
in the trivialization clearing that simple pole, only
the corresponding coordinate survives. No coordinate
vector lies in the row span since $D$ would have to
vanish at the other $k$ nodes. This proves the claim.

Consequently a rational section in this system can
be chosen with $c\prod a_i\ne0$, exact order $r$ at
$P$ and all other zeros simple. Indeed two sections
after subtraction can be chosen without common zeros,
by avoiding the finite zeros of the first with the
second. Their ratio has only finitely many branch
values in characteristic zero. Avoid those values,
the coordinate hyperplanes and the extra Taylor row
in making the choice. The section has degree $n$
because each pole set consists of $2^{k-1}$ distinct
simple poles. The section has no zero at infinity.

Outside finitely many primes the isolated jet and the
remaining simple points have good reduction. Concretely
keep the $b_i$ distinct and nonzero, the leading Taylor
coefficient a unit, and the other zeros distinct as
**points of the curve**, with nonzero derivative and
unit $w_i$. These are finitely many nonvanishing
conditions over a fixed number field. Now perturb the
constant coefficient by $p$ at such a prime $p>2n$.
Using $X=p^{1/r}Y$ at $P$ and dividing the section by
$p$ gives $1+uY^r$ modulo the maximal ideal, $u$ a
unit. Its simple roots lift. Tame inertia acts in a
single $r$-cycle there. The other $n-r$ points lift
over unramified extensions by simplicity. These
properties persist on a $p$-adic open set, also after
normalizing $c$. The global choice will separate the
abscissae, so the action on points then gives the
action on the roots of (4).

### 5.2. Make one global input

On the ordinary open of the curve the map given by
the constant and the $1/w_i$ separates points. For
distinct points the two conditions on a hyperplane
are independent. The space of ordered pairs of
distinct points together with a hyperplane through
both is therefore a projective bundle over an open
of the square of the curve and is geometrically
integral. A general cut has simple zeros by the
pencil argument for the full system. Two distinct
lifts of the same abscissa move in dimension one,
hence impose a proper exceptional set by the same
two independent conditions. The generic cut has
$n$ distinct abscissae. The ordered pair incidence
over this good open is a finite cover of degree
$n(n-1)$.

Impose also the local condition of §5.1 for $r=2$
at a fresh prime. By Hilbert irreducibility with weak
approximation on the hyperplane parameters we can
keep the ordered pair fibre irreducible while meeting
all the prescribed open sets. In detail the exceptional
set is thin by taking the finitely many intransitive
subgroups of the generic action on ordered pairs and
their quotient covers, working on the étale open.
[Serre, *Topics in Galois Theory*, §3.5, Theorem 3.5.3](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
allows avoidance at fresh places, then ordinary weak
approximation applies. Equivalently one can impose
the Hilbert condition directly on a primitive polynomial
for the ordered pair cover. The action is doubly
transitive and contains a transposition, hence is
$S_n$. A new ramified prime outside those of previously
chosen fields gives infinitely many different fields.

For the real open, put $a_i=M6^i$ with $M>100\cdot6^{k-1}$.
At $X=b_i$ multiply the signed factor of (4) by $6^i/M$.
The $i$th summand has magnitude $1/\sqrt2$. Earlier
and later terms each cost at most $\sum_{j\ge1}6^{-j}=1/5$,
and the constant costs less than $1/100$. These strict
inequalities persist under small perturbations. Between
successive knots exactly half the sign choices force
a zero, as they do after the last knot where the factors
eventually tend to 1. This accounts for $k2^{k-1}$
points. On the good open all the abscissae are distinct
and positive. Formula (4) is monic of degree $n$ by
sign invariance and its leading term, so this is the
entire input. The abscissa has characteristic polynomial
(4) in its field. All degrees $0,\ldots,n$ occur since
the roots are strictly positive.

### 5.3. Recover settings before drawing

At $-b_i$ only the pure $i$th term survives after
clearing the denominators. Since $2^{k-1}$ is even,
$$
         a_i^{2^k}=\frac{G_a(-b_i)}
                          {\prod_{j\ne i}(b_j-b_i)^{2^{k-1}}}.
                                                               \tag{5}
$$
Given the monic polynomial and the fixed shift rule,
recover $k$ from its degree and the positive weights
from these values. Signs merely relabel sheets. For
rational weights use exact rational power tests.
**Require equality of every coefficient in (4).**
For an arbitrary prescribed root isolate its abscissa
and select the signs using real algebraic comparisons
on the input interval. With a simple root exactly one
factor vanishes, so interval refinement excluding the
others suffices. Only signs and rational endpoints
are used as settings.

The general readout is [Local Sections §2](Wall-Local-Sections.md)
[proof-review]. For clarity, after the substitution
of §6 on a rational interval $[L,U]$ enclosing the
desired root, the signed factor divided by $\sqrt{1+t^2}$
is a sum $\sum_j\lambda_j/\sqrt{t^2+q_j^2}$ including
the constant term at $q_0=1$. Use the additions of
§6 with $d_j=-\lambda_j/q_j^2$. Signed additions are
allowed by starting with the circle arc
$R(t,-1)/\sqrt{1+t^2}$, for $R$ large enough that
all partial sums have positive first derivative in
the first coordinate on a compact $t$-interval.
Remove that circle by a final offset of $+R$.
The resulting ordinate has a simple zero, so on a
smaller rational window about it the derivative of
the final curve is a nonvanishing scalar times
$(1,t)$. The circle recovery proof of §6 works also
with a negative scalar, reversing the two derivative
signs. This gives all prescribed labels.

## 6. Explicit drawing of the largest root

For positive weights write $S=\sum a_i$, $b=\max b_i$.
Suppose $S^2>2b$, as in the examples. The largest root
of (4) is the unique zero of
$$
         F(x)=1-\sum_i a_i/\sqrt{x+b_i}
               \quad\text{in }(S^2-b,S^2).
$$
The endpoint signs are strict by distinct shifts, and
$F$ is strictly increasing. Above this zero all sign
choices give positive values. One can use the **same
crop** in every such construction. Set
$$
 \begin{aligned}
       L&=S^2-2b,\qquad U=S^2+2b,\qquad
       x(t)=(L+Ut^2)/(1+t^2),\qquad 1/2\le t\le1,\\
       q_i^2&=(L+b_i)/(U+b_i),\qquad
       d_i=a_i\sqrt{U+b_i}/(L+b_i).
 \end{aligned}
$$
Take positive square roots. Then $x(1/2)=S^2-6b/5$
and $x(1)=S^2$. Construct
$$
 W(t)=\sum_i d_i\,\frac{(t,-q_i^2)}{\sqrt{t^2+q_i^2}},
 \qquad
 Z(t)=W(t)+\frac{(-t,1)}{\sqrt{1+t^2}}.
$$

**Drawing the sum.** The first summand is an ellipse
arc obtained by stretching the second coordinate of
a radius-$d_i$ lower circle arc by $q_i$. Crop that arc
using the first coordinates at $1/2$ and $1$ and the
lower half-plane. Every summand has derivative
$d_i q_i^2(1,t)/(t^2+q_i^2)^{3/2}$. For each addition
scale the partial sum vertically by $1/q_i$, offset
by $-d_i$, and scale vertically by $q_i$. Indeed the
unit left normal after scaling is
$(-t,q_i)/\sqrt{t^2+q_i^2}$. Every partial sum is
regular and injective on the **whole** closed arc,
with distinct endpoints. The last operation from $W$
to $Z$ is a unit offset. No guard circle is needed
for these signs.

**First intersection.** The ordinate of $Z$ is
$F(x(t))/\sqrt{1+t^2}$. The horizontal axis therefore
gives a singleton $D=Z(t_*)$. We have $Z'(t)=s(t)(1,t)$
with $s(t)>0$ throughout. Indeed
$$
 F'(x)\ge S/(2(S^2+b)^{3/2})>1/(6S^2),\qquad
 F(x)\le F(S^2)\le b/(2S^2)
$$
on this crop, by $(1+v)^{-1/2}\ge1-v/2$ for $v\ge0$.
Differentiate the ordinate and use
$x'=8bt/(1+t^2)^2$, $t>0$ and $1+t^2\le2$.

**Second intersection.** The circle about $D$ of
radius 1 meets $W$ only at $Q=W(t_*)$. In fact the
derivative of $\lVert W(t)-D\rVert^2$ has the sign of
$(Z(t)-D)\cdot(1,t)$ by normality and positivity of
the derivative factor of $W$. This last expression is
$\int_{t_*}^{t}s(v)(1+vt)\,dv$, negative before and
positive after the contact. The minimum squared
distance is 1. The two readings give
$$
        t_*=-\frac{Q_x-D_x}{Q_y-D_y},\qquad
        \boxed{\alpha=\frac{L+Ut_*^2}{1+t_*^2}}.
$$
The integral only proves uniqueness. The program uses
[coordinate readings](../../Pptc/Defs.lean#L112),
[circles](../../Pptc/Defs.lean#L200),
[scaling and cropping](../../Pptc/Defs.lean#L321),
[whole-arc offsets](../../Pptc/Defs.lean#L438), arithmetic
and [square roots](../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
[Lean primitives]. The new assembly is a paper proof.

## 7. Complete arithmetic replay [exact]

Run the [script](scripts/WALL_inertia_cycles.py) from
the repository root with Python and python-flint.
It constructs one test polynomial by CRT and passes
**only the polynomial** to the recovery routine.
The fixed rule $b_i=1296^i$ is public. The smaller
value $k=7$ is outside §5.1's sufficient bound. The
following certificates replace both the generic jet
argument and Hilbert irreducibility for this input.

Take the monic polynomial (4) with weights
$$
 (102495273,\ 613552983,\ 3680278908,\ 22078680033,\
 132466506115,\ 794798288278,\ 4768789418044).
$$
These are reproducible from the barycentric null vector
of the Taylor rows at 1009 and 1013, followed by CRT.
The code computes (4) in the algebra $w_i^2=X+b_i$
by taking one conjugate product at a time, starting
with $\prod w_i+\sum_i a_i\prod_{j\ne i}w_j$.
Its norm is (4) since $k\ge2$. All 449 coefficients
in degrees $0$ through $448$ are nonzero. For
$M=100\cdot1009\cdot1013$ each weight lies between
$M6^i$ and $1.01 M6^i$. The sign argument in §5.2
still works since $2(1.01)/5+0.01<1/\sqrt2$.

| Prime $p$ | Order $r$ at zero modulo $p$ | Coefficient of $X^r$ mod $p$ | $G_a(0)/p$ mod $p$ |
|---:|---:|---:|---:|
| 1009 | 5 | 210 | 617 |
| 1013 | 7 | 628 | 806 |

After division by $X^r$ the reductions are squarefree
and nonzero at zero. Thus the same elementary lifting
as in §3.1 gives one isolated cycle at each prime.
Both residue primes exceed $2\cdot448$ and neither
$p-1$ is divisible by the corresponding $r$.

| Prime | Degrees of the squarefree factors |
|---:|---|
| 1021 | 1, 3, 3, 4, 7, 430 |
| 1033 | 4, 6, 9, 13, 28, 41, 64, 84, 199 |
| 1217 | 1, 2, 67, 153, 225 |
| 1277 | 2, 2, 25, 40, 379 |

The first three rows have no common nonempty proper
subset sum. Indeed up to complementation the first
requires at most 18, the third then at most 3, and the
second at least 4. This proves irreducibility. A power
of the last Frobenius gives a 379-cycle. This prime
exceeds 224, excluding imprimitivity since neither
the number nor size of nontrivial blocks could admit
an element of that prime order. An odd power of the
third Frobenius gives a transposition. The graph of
its conjugates must be connected by primitivity, so
the group is $S_{448}$. These checks concern the
**same** polynomial as the drawing.

Equation (5) recovers all seven displayed weights and
the full norm matches. Adding $\prod_i(X+b_i)$ keeps
all the samples unchanged but fails that final check.
The script prints the squared drawing settings from
§6, with $S=5722529219634$. We chose the largest
root for the test. It lies between $32747335931183578689477060$ and
$32747340669564917011093956$. One may also pass
an integral multiple of another input as whitespace
separated coefficients in increasing order with
`--input FILE`. That mode tests rational weights with
the fixed shift rule and prints the largest-root
settings when $S^2>2b$. It does not test the Galois
group of arbitrary inputs.

## 8. Decision

The proposed two-cycle test succeeds. The universal
full-degree moving cosine construction over abelian
constants is **excluded** even with all first branches.
Allowing algebraic specialization before the next step
changes the problem. A radical can supply the exact
local indices, so adding further such local tests
cannot by itself prove an obstruction over $L$.

The offset construction exhibits an unbounded family
inside $P_{\rm Alg}$ outside that cosine prescription.
It gives a global identity and an inverse test for
coefficients in that presentation. It neither recovers
every generator of those fields nor matches the
arithmetic of an arbitrary prescribed field. In particular
it does not produce the positive setting of [Local
Sections §10](Wall-Local-Sections.md) for arbitrary input.
The real closedness question is unchanged.
