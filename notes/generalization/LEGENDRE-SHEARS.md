# Constructing the nonzero critical shears

2026-12-27 UTC · Codex · Full $P$ · research tests

**Main result [proof-review, exact].** [§5](#5-let-the-four-directions-move)
reduces **every** separable input of degree eleven or twelve with
a real root to one equation of degree 35 with exactly one real
root, after steps of degrees at most $3,6,4,4,3$. Then a cubic
Bézier against a sextic recovers all real roots. This covers
the nonzero critical squares of $P_{23},P_{24},P_{25},P_{26}$.
Drawing the auxiliary root is open. §6 proves the group can be
$S_{35}$ [proof-review, exact mod p].

For a different reduction at **all indices** see
[Shear offsets](SHEAR-OFFSETS.md). For actual rational graphs
approximating all the shears at 23 and 24 with certified error
below $10^{-100}$ see [Mutual graphs §4](MUTUAL-GRAPHS.md).
The approximations do not cancel the logarithm exactly.

## Plan

For $n=23,24$ let $f(y)$ be monic with $f(c^2)$ proportional to
$P'_n(c)$ after removing the possible factor $c$. In
$K=\mathbb Q[y]/f$, use the endpoint and critical-value functions
of the Legendre equation as coordinates. At a critical point the
Legendre equation identifies $(1-y)f'(y)$ up to powers of $c$ and
constants with $P_n(c)$. Its inverse gives Lagrange weights, which
annihilate low powers. Test whether the resulting coordinates or
their linear spans annihilate four odd traces, possibly including
one extra slot. If they do, read all roots by a cubic Bézier and
sextic. If the traces fail, use the first surviving term to seek a
different crossing. A modular full-rank test excludes a particular
span only. The goal is the shears themselves and a mechanism
applicable across indices. A negative test of these spans alone
does not settle that goal.

## A test with no frequency cutoff

Write $y=c^2$, $z=c+i\sqrt{1-c^2}$. Try to acquire a shear by
crossing two affine images of sine at its natural angle, with
arbitrary integer frequencies and phases. A successful relation
would have five Laurent monomials. Test whether conjugates on
the circle can be clustered at one finite place so the normalized
alternant on five rows is nonzero for *all* distinct exponents.
Success would obstruct an entire mechanism, including arbitrary
choices of signs in descending to $y$. If the cluster is too
shallow, keep the residue classes of the frequencies that survive
and test for actual identities. Include rational changes of angle
where possible. This is a test about an acquisition from a base
over which the eleven squares are still conjugate.

**Extension of the test.** Repeat for rational powers of $y$
itself and roots of the unit complex number $t=z^2$. To treat
unbounded denominators test the Kummer relations using the places
41 and 43, and a zero of $y$ at 17 or 19. Success would allow
arbitrary rational rescalings and give a term-count lower bound
over the actual coefficient field. A surviving relation between
radicals would require tracking its branch separately.

## 1. Results and limits [proof-review, exact, exact mod p]

Take $n=23$ or 24 and any nonzero critical point $c=\cos\theta$.
Write $y=c^2$ and $t=\exp(2i\theta)$, so
$4y=2+t+t^{-1}$. The following term bounds hold for *arbitrarily
large exponents and denominators*. Count nonzero terms after
combining equal exponents.

* Over any characteristic-zero coefficient field $B\subset\mathbb C$
  over which $f$ remains irreducible, a nonzero linear combination
  of distinct rational powers of $y$ that vanishes needs **at least
  twelve terms**. This is sharp, by $f$. The same lower bound holds
  for $t$, including either orientation and any consistent determination
  of its rational powers.
* Over a Galois extension of $\mathbb Q$ where $f$ stays irreducible,
  the sharp answer for $t$ is **23 terms**. The upper bound is
  $(4t)^{11} f((t+1)^2/(4t))$. All 23 coefficients are nonzero.
* In particular a direct two-sine crossing at rational multiples
  of the critical angle, with arbitrary available phases and
  amplitudes, cannot give the first shear. It would give at most
  five terms after exponentiation. A power law against a sextic
  in the coordinate $y$ or a rational power of $y$, with the power
  law centered at zero, would give at most eight.

For the application suppose even one such square is outside $P$.
Then $f$ is irreducible over $P$ since a proper factor containing
that root would have degree at most ten, covered by
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean].
It stays irreducible over $P(i)$ by coprimality of degrees 11 and
2. Thus the twelve-term bound applies even with earlier
transcendental preparations. An arbitrary angle shift in a sine
is absorbed into its coefficients since sine and cosine values
at $P$ inputs are available. This argument does not exclude
nonlinear changes of the input, a translated argument of a power
law, or general intersections. See the alternative
[two-graph construction](MUTUAL-GRAPHS.md).

### 1.1 The small coordinate test [exact mod p]

Let $x$ be the class of $y$ modulo $f$, $w=1/f'(x)$,
$a=(1-x)f'(x)$ and $b=1/a$. The Legendre equation at $c$
gives $P_n(c)$ proportional to $c^{1+\epsilon}a$, where
$P'_n(c)$ is proportional to $c^\epsilon f(c^2)$.
As expected $\operatorname{Tr}(w x^j)=0$ for $0\le j<10$
by Lagrange interpolation. But $\operatorname{Tr}(w^3)$ is
nonzero at both indices. Test each of the triples
\[
 (x,x^2,x^3),\quad (w,xw,x^2w),\quad(a,xa,x^2a),\quad
 (b,xb,x^2b),\quad(x,a,b).
\]
For a general linear combination $v$ either center its eleven
values or append the spare $-\operatorname{Tr}(v)$. The three
remaining odd traces of degrees 3, 5, 7 have Macaulay rank 105
at degree 13 in **all ten tests at both indices** modulo 1000003
and 1000033. A nonzero projective solution would give a right
kernel vector by evaluation. Thus the
[four-odd-trace endpoint](../beyond-octics/Odd-traces-11-12.md)
cannot be obtained from these spans even over complex parameters.

## 2. A determinant for arbitrary exponents [proof-review]

The integral-exponent part works across indices. Use a valuation
above 2 normalized by $v(2)=1$. For $k=5,11,22$ let $a_1,\dots,a_k$
be distinct with $v(a_i-1)>3/2$. For any distinct integers $e_j$,
\[
                       \det(a_i^{e_j})\ne0.                       \tag{1}
\]
Subtract the least exponent and put $u_i=a_i-1$. Expand by
Cauchy–Binet on the columns $u_i^r$, using coefficients
$\binom{e_j}{r}$. The term $r=0,\ldots,k-1$ is the product of
the two Vandermondes in $u$ and $e$ divided by
$\prod_{j=0}^{k-1}j!$, up to sign. For any other term
$0\le r_1<\cdots<r_k$ put $l=\sum_j(r_j-j+1)>0$.
After removing the Vandermonde in $u$ its power determinant is an
integral homogeneous polynomial of degree $l$. After multiplying
the binomial determinant by $\prod r_j!$ and removing the
Vandermonde in $e$, the result is again an integer polynomial.
Both assertions follow by divisibility of alternants over
$\mathbb Z$. The valuation gain over the initial term is at least
\[
       l\min_i v(u_i)-v_2\left(\prod_j r_j!/(j-1)!\right).
\]
For the partition $\lambda_i=r_{k+1-i}-(k-i)$ the factorial ratio
is $\prod_{(i,j)\in\lambda}(k+j-i)$. Split the diagram into
diagonal hooks. Each hook contributes the consecutive integers
$k-b,\dots,k+a$, $0\le b<k$. For $a\ge2k$ their total valuation
is at most $k+a-1<3(a+1)/2$. For $0\le a<2k$ the maximum average
valuation is respectively $6/5,11/9,4/3$ [exact] by
[hooks](scripts/legendre_shears.py). Thus the initial term
strictly dominates, proving (1). A rectangular matrix with fewer
columns also has full column rank by adjoining extra exponents.

### 2.1 Why Legendre points cluster at 2

Let $n=2m+1+\epsilon$, $\epsilon\in\{0,1\}$. For the monic
degree-$m$ square polynomial $f$, the coefficients of $f(1+X)$
before monic normalization, up to a common scalar, are
\[
     [X^j]\ \propto\ {m\choose j}
           \frac{(m+3/2+\epsilon)_j}{(j+1)!}.                     \tag{2}
\]
Here $(a)_j$ is rising. Differentiate the Legendre equation to
get $(1-c^2)D''-4cD'+(n-1)(n+2)D=0$ for $D=P'_n$.
Substitute $D=c^\epsilon f(c^2)$ and compare coefficients about
$c^2=1$ to get (2). After normalization the coefficient in degree
$m-h$ has valuation
\[
       h+v_2((m+1)!/(m+1-h)!)+v_2{m\choose h}.                     \tag{3}
\]
This is at least $3h/2$. For $h\ge4$ use $v_2(h!)\ge h/2$
(direct for $4\le h\le7$, then induct by blocks of four).
For $h=1,2,3$ use consecutive factors. In the third case if the
three consecutive factors contain only a single factor of 2,
then $m\equiv2\bmod4$ and $\binom m3$ is even. The first case
uses $m(m+1)$.

Consequently $v(y-1)\ge3/2$ at every square by leading term
domination. The circle equation makes $t$ a unit with
$(t-1)^2=4t(y-1)$, so $v(t-1)\ge7/4$. Thus **at every index**
any eleven distinct choices from the circle lifts already
satisfy (1) for eleven exponents. For $n=23,24$ the list in (3)
starting at the leading term is
\[
               0,3,4,6,8,12,13,15,15,18,19,21.
\]
The minimum slope $15/8>3/2$ gives (1) on the squares too.

## 3. Dividing angles and taking radicals [proof-review, exact mod p]

For either index, label the eleven roots $y_i$ and choose one
$t_i$ above each. Let $K$ be the splitting field of $f$, with
group $S_{11}$ by [Legendre trees §5](LEGENDRE-TREES.md).
Put $L=K(t_1,\ldots,t_{11})$. The quadratic discriminants, up
to squares, are $y_i(y_i-1)$. The following local facts are
checked in [local](scripts/legendre_shears.py). Use the primitive
integral polynomial.

| $n$ | prime | exceptional cluster | degrees on the remaining simple part |
|---:|---:|---|---|
| 23 | 19 | 10 zeros | 1 |
| 24 | 17 | 8 zeros | 1,1,1 |
| 23 | 41 | 3 poles | 2,6 |
| 23 | 43 | 2 poles | 1,2,2,4 |
| 24 | 41 | 4 poles | 7 |
| 24 | 43 | 3 poles | 2,3,3 |

For poles reverse the form so the cluster is at zero. Its size
$r$ is the multiplicity of zero modulo the prime, with constant
term divisible exactly once. The other roots avoid 0 and 1 and
are simple. Hensel factorization gives one Eisenstein factor
of degree $r$ and an unramified part. In the splitting field
the ramification index is exactly $r$. Indeed inertia acts
transitively on these $r$ roots by the valuation $1/r$ over
the maximal unramified field, fixes the rest and is cyclic since
the prime exceeds 11
([tame inertia](https://stacks.math.columbia.edu/tag/09E3)).

At the zero place, in the integral normalization of $K$ the
cluster discriminants have valuation 1 and all others 0. Hence
over the unramified closure one square root of a uniformizer
accounts for exactly these flips $t_i\leftrightarrow t_i^{-1}$.
All permutations of this subset occur by conjugation. Subsets
of one fixed even size strictly between zero and eleven span
all even subsets over $\mathbb F_2$ by exchanging one member.
Thus the group over $K$ contains every even combination of flips.
At either pole place $L/K$ is unramified since the discriminants
have even valuation at an odd prime. The valuations of $t_i$
are $\pm1$ on the cluster in the integral normalization and zero
elsewhere, by $t_i+t_i^{-1}=4y_i-2$. Every choice of these
signs occurs, using an unused index to balance parity.

### 3.1 Translations of roots

Use either $a_i=y_i$, $D=K$, or $a_i=t_i$, $D=L$. For every
prime $\ell$ the $a_i$ are multiplicatively independent modulo
$\ell$th powers in $D$. For $y_i$ any relation would make each
subset sum of its exponents vanish modulo $\ell$ for both cluster
sizes at 41 and 43. Exchanging members makes the exponents equal,
and the sizes are consecutive. For $t_i$, independently reversing
one cluster sign gives twice its exponent zero, and for $\ell=2$
the same subset argument applies. Independence persists over
$D(\mu_\ell)$ since the degree divides $\ell-1$ and one can
take norms.

For $M\ge1$ choose $b_i^M=a_i$ and a primitive root $\zeta_M$.
The group over $D(\mu_M)$ on the $b_i$ acts by translations
$b_i\mapsto\zeta_M^{v_i} b_i$. Write $V_M\subset(\mathbb Z/M)^{11}$
for its image. We claim

1. $V_M$ contains all differences of coordinate vectors.
2. Modulo every odd $\ell\mid M$ it surjects onto the whole space.

First $V_\ell$ itself is full. Otherwise a nonzero linear
functional annihilating it would make a corresponding product
of the radicals fixed, contrary to independence. To pass to
$M$, use the field $D(\mu_M,b_1,\ldots,b_{11})$, Galois over
$\mathbb Q$. It includes all the inverse radicals when relevant.
An arbitrary translation in $V_\ell$ lifts to an element $u$
fixing $D(\mu_\ell)$, possibly moving $\mu_M$.
For any element $g$ of the full group, $[g,u]$ fixes $D$ and
$\mu_M$ by normality and cyclotomic commutativity. Its reduction
modulo $\ell$ is $(\rho(g)-1)\bar u$, with $\rho$ the signed
permutation of indices multiplied by the cyclotomic scalar.
Here signs mean inversion and are absent for the $y_i$.

Pure even permutations can be realized fixing $\mu_M$.
Indeed the commutator group maps onto $A_{11}$ and fixes roots
of unity. For the circle it has even flip parity, and contains
all even flips by commuting permutations with flips of pairs.
Thus all differences occur modulo $\ell$. For odd $\ell$ in
the circle case use a flip of a pair on one basis vector to get
$-2$ times that vector. In the square case use complex conjugation
on $K(\mu_\ell)$ since $K$ is real. This proves assertion 2.

To lift differences, project $V_M$ to each prime-power modulus
$\ell^j$ exactly dividing $M$. It is stable under even
permutations. Differences $v-\sigma v$ have sum zero and their
reductions span the entire sum-zero space. Indeed one can start
modulo $\ell$ with $e_i-e_k$ and move $i$ to $j'$ fixing $k$.
Hence they generate the sum-zero module over $\mathbb Z/\ell^j$
by successive lifting modulo powers of $\ell$. CRT idempotents
separate the primary parts. This proves assertion 1.

### 3.2 Why a denominator cannot save a short equation

Take any eleven distinct integer exponents $e_j$. We claim
$\det(b_i^{e_j})\ne0$ for every choice of the $b_i$. If it
vanished, applying $V_M$ would give a vanishing sum of characters
for all translations. Two determinant summands have the same
character only if the exponent assignments agree modulo $M$ in
every row. Indeed the difference has to be constant by assertion
1, and its sum is zero. A nonzero such constant would have order
11. Assertion 2 at 11 rules this out.

By character independence, the sum for each individual assignment
of residues to rows must vanish. Group its columns by residue $r$
of $e_j\bmod M$. Up to a sign and the nonzero row factors $b_i^r$,
the sum is a product of square minors
$\det(a_i^{(e_j-r)/M})$ on the corresponding rows. Each is nonzero.
For a full-size block this is (1). For a smaller block the
eleven-row matrix has full column rank by (1), and permutations
take any chosen subset of rows to any other. In the circle case
an unused index permits arbitrary orientation corrections by
even flips. Thus *every* such minor is nonzero. This contradiction
establishes the claim.

Now take an equation over $B$ with at most eleven terms. Clear
frequency denominators into one $M$. If $f$ remains irreducible,
embeddings over $B$ give a row above every $y_i$, with possibly
different radical choices or orientations. Complete the list
of exponents to eleven if necessary. The determinant just proved
excludes the equation. This argument does not require $B$ to
be algebraic over $\mathbb Q$, since the determinant itself has
algebraic entries.

### 3.3 Sharp bound on the circle over a normal base

Suppose $B/\mathbb Q$ is Galois with $f$ irreducible over $B$.
The image $J$ of its absolute group on the Galois field in §3.1
is normal in the full group and acts transitively on the eleven
indices. For any index $i$, choose $g\in J$ moving it to $j$.
Commuting $g$ with a flip of $i$ and a third index $k$ gives
an element of $J$ flipping $i$ if $k\ne g^{-1}i$. Hence both
orientations are reachable over each index. Commuting $g$ with
a translation $e_i-e_k$ for the same $k$ gives a translation
in $J$ with component $-1$ at $i$. Thus all $M$ lifts are
reachable at that index as well.

A Laurent polynomial killing one lift must then kill them all.
Separating residues modulo $M$ by the ordinary roots-of-unity
filter gives an equation for each nonempty group of columns
on all 22 distinct $t_i^{\pm1}$. By (1) each such group has at
least 23 terms. The polynomial in §1 attains this bound.

## 4. Returning to the cubic Bézier with an extra parameter

**Test.** Instead of using a power, angle, or pair of mutually
inverse graphs, allow a quartic change or a cubic with an independent
twelfth entry. Also use a four-dimensional space of Lagrange
weights. In all three cases the three odd forms on projective
three-space should have 105 geometric solutions. Look for a small
orbit on these specific inputs, which could allow exact preparation
by the degree-ten theorem. If the action contains $A_{105}$,
check whether the sections can be used together, or with earlier
power inversions, to supply the shear. This test is about the
actual orbit of possible changes, independently of which real
branch is chosen. A large orbit need not block full $P$.

**Can higher inverse lengths then supply a change?** Check the
prime 107, where the degree-105 fixed tree of
[Legendre trees](LEGENDRE-TREES.md) is totally ramified at its
first level. Check for at least five real choices in the sections.
This would exclude direct substitution of the variable zero-shear
degree-105 inverse even over auxiliary extensions retaining the
alternating action. If fewer real choices are found, do not infer
the signature without an upper bound.

### 4.1 The six exact systems [proof-review, exact mod p, exact]

For each input take the coordinates of $v$ in one of these bases,
with $x,w$ as in §1.1.

| name | four directions | extra entry |
|---|---|---|
| quartic | $11x^k-\operatorname{Tr}(x^k)$ for $k=1,\ldots,4$ | 0 |
| padded | $x,x^2,x^3,1$ | $-\operatorname{Tr}(v)$ |
| weights | $w,xw,x^2w,x^3w$ | 0 |

On the twelve values set the remaining odd traces of degrees
3, 5 and 7 to zero. A projective solution cannot have $v$ constant.
For padding this follows from $11-11^3\ne0$, and otherwise by
trace zero and independence of the directions. A real solution
whose normalized coefficients are available in $P$ would give
a genuine crossing. Newton's identities put the polynomial on
the twelve slots in degrees $12,10,8,6,4,3,2,1,0$. Thus use
$E(T^2)=aT^3+bT$ with a sextic $E$ against the cubic Bézier
$(T^2,aT^3+bT)$, as in
[Odd traces §1.1](../beyond-octics/Odd-traces-11-12.md).
For inversion reduce $v$ modulo $f$ first. Even for the weights
it has degree at most ten, so every real preimage is available
by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean].

**Result.** Each system has 105 distinct projective solutions
forming one $S_{105}$ orbit over $\mathbb Q$. At least six are
real, hence at least seven by parity. The six splitting fields
are pairwise different.

[shear_sections.py](scripts/shear_sections.py) builds the odd
forms directly in the shear algebra. The degree-13 Macaulay
matrix has rank 455 on 560 columns and the quotient has a basis
of 105 monomials divisible by the chart variable. This pivot
test also eliminates all points at infinity because every
degree-13 monomial on the chart hyperplane reduces to zero there.
Thus the three forms give a zero-dimensional complete intersection
of length 105 by Bézout. Multiplication by the first coordinate
divided by the chart variable is read on this basis by replacing
one factor and reducing. The script verifies the reduction against
the original matrix. Squarefreeness of the characteristic polynomial
separates all points. Equivalently each point of the reduced
system lifts over the unramified local field by the invertible
Jacobian, giving all 105 points in characteristic zero.

| index | section | primes witnessing one orbit, a long prime cycle and odd sign | factor degrees at 107 |
|---|---|---|---|
| 23 | quartic | 5003,5009,5011 | 1,1,3,7,31,62 |
| 23 | padded | 5003,5009,5011,5039 | 1,5,5,8,41,45 |
| 23 | weights | 5003,5009,5011,5021,5023,5039 | 1,104 |
| 24 | quartic | 5003,5009,5011,5021 | 1,1,4,6,93 |
| 24 | padded | 5003,5009,5023,5171 | 1,1,1,1,1,20,29,51 |
| 24 | weights | 5003,5009,5011,5021,5081 | 1,1,1,1,8,14,18,61 |

At 107 for the padded section at 24 use the third chart
coordinate instead of the fourth. The only common subset sums
of the cycle lengths at the witness primes in each row are
0 and 105. A cycle of prime length between 53 and 102 gives
primitivity, then the alternating group by Jordan's theorem.
An odd sign gives the symmetric group. The six different
patterns at 107 distinguish the splitting fields since
automorphisms of $S_{105}$ preserve cycle type. For example
transpositions are characterized among involutions by the
smallest nontrivial conjugacy class, then the stars of the
complete graph on the letters are recovered as the largest
families of pairwise noncommuting transpositions.

[shear_real.py](scripts/shear_real.py) first finds numerical
seeds in an orthogonal basis, then rebuilds each form from the
exact rational multiplication matrix of $x$. In the chart
with last coefficient 1, at each rational center $z$ take
$A=J(z)^{-1}$ and radius $\rho=10^{-42}$. For the three forms
$F_j$ of degrees $d_j$ bound the Hessian sums by
\[
 L_j=\sum_e |[X^e]F_j|d_j(d_j-1)(1+\|z\|_\infty)^{d_j-2},
\]
using the homogeneous coefficients. The exact checks are
$\|AF(z)\|_\infty<\rho/2$ and
$\rho\max_i\sum_j|A_{ij}|L_j<1/2$, with pairwise disjoint
boxes. Thus $X-AF(X)$ contracts on each box. Only the discovery
of centers uses floating-point arithmetic.

### 4.2 What can be pooled before preparing a change? [proof-review]

Start with the real part of the compositum of all the fixed trees
from [Legendre trees §§1–3](LEGENDRE-TREES.md). Even include
all the rational approximant splitting fields from
[Mutual graphs §4](MUTUAL-GRAPHS.md) before taking the real part.
None of the six changes is available there. This persists under
any sequence of the following steps over the current real field.

* Arbitrary solvable steps and steps of degree through 104.
* Real adjunctions of degree below 210 having fewer than seven
  real embeddings over the current field.
* Real adjunctions of arbitrary **odd** degree having fewer than
  seven such embeddings.

In particular this allows arbitrary adaptive instances of the
polynomial length inverses of [Power inversion §2](POWER-INVERSION.md)
through index 103 whenever their shear is available. Indeed their
degrees are at most 208 and their number of real roots at most
four by monotonicity of the unsquared primitive on each ray.
For zero shear at even index use the smaller polynomial of degree
$n+1$ from [Legendre trees §1](LEGENDRE-TREES.md), with at most
three real roots. The same exclusion covers all those through
$n=208$, and every higher instance with an odd-degree real factor
for the chosen branch. This is an obstruction to preparing the
**six changes**, not to obtaining the shear by other means.

**Pooling.** A quotient $S_{105}$ of a subgroup of a finite product
must factor through one coordinate by the commuting-kernel
argument of [Legendre trees §4.1](LEGENDRE-TREES.md). Apply this
to the Galois group of a finite subcompositum, whose projections
are surjective. The degree-36 groups and the nonzero-shear trees
have no such quotient. For the fixed odd trees only $d=105$
can supply it by the simple factors of the layers. It must
factor through the first level. The independent alternating
groups of any deeper last kernel have commuting conjugate images
in $S_{105}$ and so all die, and the remaining kernel image is
abelian normal. At the first level, the construction of that tree
uses $q=107$ as denominator prime, giving a 105-cycle in inertia.
Every section in the table is unramified there. Thus none of
their splitting fields is contained in the pool. This proof permits
all choices in (2) of Legendre trees using that specific denominator
prime for $d=105$. Each remaining relative action contains $A_{105}$
because the intersection with the full Galois pool is Galois and
proper. The assertion follows also for its real part.

**A real-embedding lemma.** Let $N$ be odd and $A_N\le J\le S_N$.
Suppose an involution or the identity $z$ has $r\ge5$ fixed letters.
Let $H\le J$ contain $z$ but not $A_N$, and suppose $[J:H]$
is odd or strictly less than $2N$. Then at least $r$ cosets
of $H$ are fixed by $z$ on $J/H$.

Otherwise the $A_r$ permuting the fixed letters acts trivially on
the fixed cosets, by simplicity and order. Thus $H$ contains
$A_r$. If $H$ is primitive it contains $A_N$ by Jordan's theorem
using a 3-cycle for $N\ge7$, and the $N=5$ case is immediate.
If intransitive, $H$ preserves a nonempty proper subset of size
$k\le N/2$. If transitive and imprimitive, $H$ preserves a
partition of the letters into equal-sized nontrivial blocks.
For either case the following detail matters. One cannot assume
that every invariant subset or partition lifts to a fixed coset
of $H$. For the use below where the index is odd, it does lift.
The stabilizer $J_0$ of the subset or partition contains $H$
and $[J_0:H]$ is odd. Every fixed fibre therefore has a fixed
coset. For the second use below with index below $2N$, the
intransitive case can only be a point stabilizer, by the binomial
index, and the imprimitive case is impossible by the partition
index.

In the odd-index case take a $z$-stable $k$-subset containing
some but not all fixed letters. For $k<r$ take fixed letters.
Otherwise take $r-1$ or $r-2$ of them to match parity and fill
with pairs. In the partition case $A_r$ forces the fixed letters
to be in one block, since its 3-cycles cannot permute blocks of
size at least three nontrivially. Block count and size are both
odd. Make another invariant partition with three fixed blocks
containing $r-2,1,1$ of the fixed letters. Fill them with pairs,
then arrange the other blocks in interchanged pairs. These new
objects are in the $J$-orbit since their full symmetric stabilizers
contain odd permutations. They are moved by $A_r$, contrary to
triviality on fixed cosets. For the small-index assertion one
can also use the elementary bound on partitions with $b\ge3$
blocks of size $a\ge3$. The block containing a particular letter
can be chosen in $\binom{N-1}{a-1}\ge\binom{N-1}2\ge2N$ ways.

**First drop.** Take a real field $B$ at which the action on a
section still contains $A_{105}$ and write $E$ for its splitting
field over $\mathbb Q$. In a real step $B'/B$ let
$I=B'\cap BE$. If the new image loses $A_{105}$ then
$[I:B]\ge105$ by order and the coset action. A solvable step
cannot do this. If $[B':B]<210$ then $B'=I$ and the small-index
case applies. If $[B':B]$ is odd, both $[I:B]$ and $[B':I]$ are
odd. In either case at least seven real embeddings of $I$ over
$B$ are forced by the lemma applied to complex conjugation.
Every one extends to a real embedding of $B'$ by odd relative
degree. This proves persistence under the listed operations.

## 5. Let the four directions move

**Test.** Seek a whole plane in the cubic trace on the twelve
slots. It must be obtainable over $P$, with no input roots as
data. The other two traces cut out a quintic and septic on that
plane. Try to get exactly one simple real intersection. This
would replace all 105 choices, and the separate large auxiliary
of [Mutual graphs §5](MUTUAL-GRAPHS.md), by one real auxiliary
root of degree at most 35. It could also give a new way to
prepare this root by varying the plane. Test near six opposite
pairs of linear forms, using first variations to keep the
cubic identically zero and track both higher traces. Check
that the plane can be constructed by the actual small degree
steps, since real existence alone would be insufficient.

**Extension test.** Change some opposite pairs to imaginary
opposites, retaining real first variations. If all signs work
and all transformed slots are distinct, the same construction
would cover every signature of degree twelve with real roots
and the remaining nine-real signature of degree eleven as well.

### 5.1 Result [proof-review, exact]

**Theorem.** Every separable polynomial of degree eleven or twelve
over a real field $F\subseteq P$ with a real root admits the
following construction.

1. By field operations and real adjunctions of degrees at most
   **3, 6, 4, 4, 3**, in that order, construct a plane on which
   the first and third traces vanish identically. The fifth and
   seventh traces cut it in 35 simple points, **exactly one real**.
   Compute a squarefree polynomial of degree 35 with that same
   real count over the resulting field.
2. **Unresolved step.** Acquire its unique real root.
3. A cubic Bézier, a sextic graph, square roots and field
   operations then supply **every real input root**. The actual
   degrees of the crossing polynomial can be required to be
   $12,10,8,6,4,3,2,1,0$, with no zero coefficients on this list.

The theorem is an unconditional reduction. It would give full
degree twelve over $P$ if this class of one-real-root equations
were available in $P$. The inputs for $n=23,24$ are the totally
real case of the theorem, followed by square roots and either
choice of sign. Algebraic inputs need only algebraic auxiliary data.
The [degree-ten theorem](../../Pptc/Algebraic/Decic/AllDecics.lean)
[Lean] already covers all the preparatory steps. No general degree
bound on roots in $P$ changes here.

### 5.2 Constructing a plane by small extensions [proof-review]

Take the input algebra $A=F[X]/f$, appending a factor $F$ in
degree eleven. Denote its trace by $T$. After extension to
$\mathbb R$ there are $12-2k$ real slots and $k$ conjugate pairs,
$0\le k\le5$. Use these slots only to find **open conditions** on
real solutions. All actual equations use the multiplication table
of $A$. In particular no approximation to an input root is taken
as an exact root.

We give a criterion for constructing an arbitrarily close plane
to a real template with independent columns $x,y,z$ spanning
a vector space on which $T(u)=T(u^3)=0$. Require independence of
the six vectors
\[
                       1,x^2,xy,y^2,xz,yz.                         \tag{4}
\]
Define the vector space of dimension six
\[
 W=\langle 1,x^2,xy,y^2\rangle^\perp/\langle x,y\rangle
\]
using the nondegenerate trace pairing. On it put
$Q_x(u)=T(xu^2)$, $Q_y(u)=T(yu^2)$ and $C(u)=T(u^3)$.
They descend since all the mixed terms with $x,y$ vanish for
the quadrics, and **the cubic is used only on their common zero
set**, where its value is invariant under adding $x,y$.

At the class of $z$ the two quadrics meet transversely by (4).
Seek a common projective line through $[z]$. Its directions are
the common zeros of two ternary quadrics on
\[
 D=\langle 1,x^2,xy,y^2,xz,yz\rangle^\perp/\langle x,y,z\rangle .
\]
Require a simple real common point $[v]$ of the direction
quadrics, with $T(z^2v)\ne0$. This last test makes $[z]$ a
simple root of $C$ on the line.

Here is why these real conditions suffice. At a transverse real
solution of a system of degrees $d_i$, add general affine linear
cuts through it to isolate it transversely. Nearby cuts defined
over the current field still give a nearby real simple point
by the implicit function theorem. Its coordinate field has
degree at most $\prod d_i$, by counting the conjugates among
isolated simple points using Bézout. We may use this in affine
charts and with previously selected data sufficiently close.

* First obtain $x$ from $T(x)=T(x^3)=0$. Then obtain $y$ from
  $T(y)=T(x^2 y)=T(x y^2)=T(y^3)=0$. The gradients have full
  rank by (4), giving costs 3 and 6.
* In the resulting $W$ obtain a nearby point $[z_0]$ on the
  two quadrics at cost 4. The cubic condition is omitted here.
* Solve the direction equations at $[z_0]$ at cost 4. Use the
  line from this direction, then the simple cubic root on it
  at cost 3. This gives the third column close to $z$.

All these operations on subspaces use ordinary linear algebra
on charts with nonvanishing pivots. The resulting plane satisfies
the two trace identities exactly. In particular there is no
joint degree-twelve step for the third column.

### 5.3 Real templates and an exact replay [proof-review, exact]

Pair the real slots and keep each conjugate pair together. Put
$s_i=1$ on each real pair, $s_i=-1$ on each conjugate pair, with
$d_i=1,i_{\mathbb C}$ respectively, where $i_{\mathbb C}^2=-1$.
Use six rows of linear forms $\ell_i$ in three variables and six
more $m_i$. The real plane template has paired rows
\[
               \pm d_i\ell_i+\epsilon m_i+O(\epsilon^2).
\]
Here and below the rows give the values of a general combination
of the three columns at the respective slots. The tangent equations
are
\[
                   \sum m_i=0,\qquad\sum s_i\ell_i^2 m_i=0.         \tag{5}
\]
The [replay](scripts/shear_planes.py) gives integer matrices
$L,M$ for the rows, all six signatures, satisfying (5) with
rank 13 in the 18 entries of $M$. Consequently the full trace
identities have a real analytic solution with this first variation,
by the implicit function theorem applied to the six common shifts.
For the fifth and seventh traces, divide by $10\epsilon$ and
$14\epsilon$ respectively. The limits are
\[
                  F_5=\sum \ell_i^4 m_i,\qquad
                  F_7=\sum s_i\ell_i^6 m_i.                        \tag{6}
\]
In the chart $(U,V,1)$ the leading coefficients in $V$ are
nonzero constants. The resultant in $V$ has degree 35, is
squarefree and has exactly one real zero by the rational Sturm
test in the script. Each zero gives at least one intersection.
Bézout gives exactly one there, simple, and none at infinity.
Reality follows by conjugation. Restricting both forms to each
possible real collision line $\ell_i=0$ or $\ell_i=\pm\ell_j$
within one sign group gives no common affine zero. Cross-group
collisions at real arguments would require zero. Thus the twelve
slots at the real solution are distinct.

For completeness the direction test degenerates at $\epsilon=0$
and requires its **own** first-order calculation. Now write
$x,y,z$ for the three columns of $L$, each of length six,
and $a,b,c$ for the corresponding columns of $M$.
Write $S=\operatorname{diag}(s_i)$ and products entrywise. Form
\[
 \begin{aligned}
 B&=[1,Sx^2,Sxy,Sy^2,Sxz,Syz],\\
 J&=[0,2Sax,S(ay+bx),2Sby,S(az+cx),S(bz+cy)].
 \end{aligned}
\]
At zero the six constraints in (4) have equal paired rows $B$.
The first derivatives of the five products before multiplication
by $d_i$ are the ordinary product rules. A direction can therefore
be represented by paired rows $\pm d_i v_i+\epsilon w_i+O(\epsilon^2)$,
with $v$ in a fixed complement to $x,y,z$. Solving the six linear
equations gives $w=-B^{-t}J^t v$. This is valid at small $\epsilon$
because $B$ is invertible. Divide the direction quadrics and the
test $T(z^2 v)$ in twelve slots by $2\epsilon$. Their limits are
\[
 a^t S v^2+2x^t S(vw),\quad b^t S v^2+2y^t S(vw),\qquad
 w^t S z^2+2v^t S(zc).
\]
The two quadrics have a squarefree degree-four resultant separating
all points. The linear test is nonzero there by a resultant gcd.
These are the rational checks, with sample numbers for the
reproducible search from seed 236.

| conjugate pairs | sample | $\det B$ | real directions | real points of (6) |
|---:|---:|---:|---:|---:|
| 0 | 654 | $-3675$ | 4 | 1 |
| 1 | 72 | $-21840$ | 2 | 1 |
| 2 | 61 | $-174752$ | 4 | 1 |
| 3 | 67 | $-1224$ | 2 | 1 |
| 4 | 57 | $-720$ | 2 | 1 |
| 5 | 6 | $-30375$ | 2 | 1 |

All needed conditions now persist first for sufficiently small
positive $\epsilon$, then for the nearby constructed planes of
§5.2. Simplicity and the full degree prevent any additional
intersections from appearing. One can enumerate rational cuts and
simple real choices until the resultant and crossing checks pass.
For number field input these tests require only arithmetic and
real root isolation. The limiting split model is never used as
the coefficient field.

### 5.4 Recovering the roots [proof-review, exact]

On the constructed plane use the same resultant of the two
actual higher traces. Given the unique real root, the fibre gcd
is linear, so recover the other coordinate by field operations.
For the resulting element $u$ the characteristic polynomial is
\[
 t^{12}+e_2t^{10}+e_4t^8+e_6t^6+e_8t^4-e_9t^3
                  +e_{10}t^2-e_{11}t+e_{12}.                       \tag{7}
\]
Here $e_j$ are elementary symmetric functions. Newton's identities
give the zeros at indices $1,3,5,7$. To check actual support,
at the paired limit the even coefficients are those of
$\prod(t^2-s_i\ell_i^2)$. The first variations of $e_9,e_{11}$
along the moving solution, divided by two, are respectively
\[
 H=\sum\ell_i^8m_i,\qquad e_2 H+\sum s_i\ell_i^{10}m_i
\]
by the identities at indices 9 and 11. The direction of the
solution in the plane adds nothing to an odd trace at zero
because the rows are paired there. For each of these expressions
and each even coefficient through $e_{10}$ the resultant against
$F_5$ is coprime to the degree-35 resultant. The script tests
these gcds by exact interpolation (degrees at most 55).
The constant term is nonzero by the collision check. Thus the
listed support persists on our open set.

Use the even part of (7) as a sextic in the abscissa and the
cubic Bézier $(t^2,e_9t^3+e_{11}t)$ from §4.1. Distinct slots
make $1,u,\ldots,u^{11}$ a basis after the auxiliary adjunction.
Express the original generator (with spare component zero, if
needed) in this basis by field operations. Evaluating it on
the real crossing parameters gives every real input root.
Filter the spare and any extraneous signs by the input equation.
This argument works for reducible separable inputs too.

### 5.5 A test against the degree-35 length inverse

Try the zero-shear inverse with $m=17$. Can a fractional linear
change of the resultant variable turn the entire 35-point set into
a fibre? A directional derivative of its binary form would then
have two zeros of order 16. This forces multiple zeros in the
binary Hessian. Test squarefreeness of the Hessian in the six
limits. A successful match could solve the remaining equation
when its real point is exterior. Failure excludes this direct
identification locally and motivates a different all-index
approach with several independent auxiliaries.

**Result [proof-review, exact].** In each of the six open sets
above we can insist that no fractional linear change, even over
$\mathbb C$, identifies the entire resultant with a degree-35
zero-shear fibre. Indeed for a binary form $R$ dehomogenized
to $r$ of degree 35 its Hessian determinant is proportional to
$35rr''-34(r')^2$. The chain rule under a linear change
preserves its zero multiplicities. For $r=g-h$ from
[Legendre trees §1](LEGENDRE-TREES.md),
$g'=w^2(w^2-1)^{16}$ gives zeros of order at least fifteen
in the Hessian at both $1$ and $-1$. For all six (6) resultants
[the replay](scripts/shear_planes.py) checks a squarefree Hessian
of full degree 66. This is an open condition, unaffected by scalar
normalization. The test concerns the chosen projection, the
complete set of 35 roots and this change of variable only.
See [independent offset equations](SHEAR-OFFSETS.md) for the
other construction.

## 6. Can the two methods reuse the same auxiliary fields?

**Test.** On each plane component used in §5, take two independent
directions of approach to the same split plane. Check whether the
two degree-35 limits have different symmetric splitting fields.
If so, use specialization to control the geometric group and then
the arithmetic group at actual planes built by the small steps.
This tests whether a small-group assumption could work for all
these planes, and whether a full group can survive adjoining every
offset helper. A small factor on the component would instead
suggest a way to shorten the chain. No assertion about all special
planes follows from a generic group.

### 6.1 Result [proof-review, exact mod p]

For **any number field input** in §5 one can require the
degree-35 polynomial to have group $S_{35}$ over the real
preparatory field and retain at least $A_{35}$ after composing
with **any preassigned finite extension** of the input field.
The real count is still one, and all the small steps and the
endpoint are unchanged. In particular the auxiliary can be
irreducible even after adjoining both shear splitting fields
and all eighteen [offset splitting fields](SHEAR-OFFSETS.md).
This is an existence result on the choice of the cuts. It
does not exclude a favorable exceptional choice.

**Two limits at the same point.** Take the 36 entries of the
three ordered columns as coordinates over $\mathbb Q(i)$ in the
split model. Vanishing of the first and third traces gives 13
equations. At each of the six paired planes in §5.3 the tangent
test gives full rank. Work on the unique geometric component
through the plane, defined over $\mathbb Q(i)$ by uniqueness.
It has dimension 23. The [group replay](scripts/shear_plane_groups.py)
uses the original tangent $M$ and another vector of the kernel
of (5). On both, the two limiting forms (6) give an $S_{35}$
resultant, even over $\mathbb Q(i)$. The two splitting fields
are different. The table lists one prime and the isolated prime
cycle length in each of the two checks.

| $k$ | first | second | different patterns at |
|---:|---:|---:|---:|
|0|1069,29|1009,19|1009|
|1|1009,29|1009,23|1009|
|2|1297,19|1009,23|1009|
|3|1013,19|1021,19|1009|
|4|1093,23|1117,19|1009|
|5|1049,29|1013,31|1009|

All primes used split in $\mathbb Q(i)$. The common subset sums
of the squarefree factor patterns are exactly 0 and 35, proving
transitivity. A prime cycle above 17 excludes blocks and gives
$A_{35}$ by [Jordan's theorem](https://arxiv.org/pdf/1209.5169#page=1).
An odd permutation gives $S_{35}$. Distinct patterns at a common
prime separate the fields by the same automorphism argument
as in §4.1.

**Passing to the generic plane.** At the paired plane choose 23
free local coordinates $q$ vanishing there, solving for the
others by the invertible Jacobian. For either tangent vector
with free part $m$, put
$q=\epsilon m+\epsilon^2 t$ with 23 independent indeterminates
$t$. This embeds the component's function field in
$\mathbb Q(i)(t)((\epsilon))$. Indeed substitution is injective
on the completed power series ring since the highest polynomial
degree in $t$ at order $2h$ detects the first nonzero homogeneous
term of degree $h$. The normalized fifth and seventh traces
reduce to (6), and the resultant has unit leading coefficient
and separable reduction. Its splitting field over the Laurent
series field is exactly the constant extension by the limiting
splitting field, by simple-root lifting and reduction.

It follows that the arithmetic group of the generic plane is
$S_{35}$. Its geometric subgroup is normal. If trivial, the
generic splitting field would be constant. Indeed after extension
to algebraic constants every root would be rational in the
component's function field, so the splitting extension would lie
in a finite constant Galois extension and would itself be constant
by regularity. The two Laurent series tests would then give the
same constant field, a contradiction. Thus the geometric group
contains $A_{35}$. This argument applies to the input algebra
after algebraic base change by identifying the twelve slots.

**Keeping the allowed preparation.** Include as parameters the
affine cuts of §5.2 for $x,y,[z_0]$, on fixed open charts.
After the cubic step include three free scalars for rescaling
the last column and adding the first two. This removes any
normalization of the output basis. Near the real choices the
incidence of cuts and choices projects onto the parameter space
by a local isomorphism in the real analytic topology since all
the steps were transverse. It is generically finite there.

In the reverse description start at a general ordered triple
near the real template on its component. Choose the line through
$[z]$ by the two direction quadrics. This costs at most four
geometrically by the simple direction calculation. On the line
choose $[z_0]$ freely near $[z]$. The direction through $[z_0]$
on this same line is then specified. Choose the cuts freely
through the designated points, an open subset of affine spaces.
The final normalization scalars are determined. This describes
the same incidence near our real choice, including when we start
at $[z_0]=[z]$. Thus the geometric component selected by the
real branch is dominant over the ordered triples and its
function field adds an extension of degree at most four and
purely transcendental coordinates. The $A_{35}$ action survives
since a coset action of degree at most four kills $A_{35}$.

Take the Galois closure over the rational parameter space of
the finite extension given by the choices and the resultant
roots, including the prescribed finite extension among the
constants. Here use the component over the input field containing
the real branch, allowing its geometric components to be conjugate.
The relative group over the choices and prescribed constants
contains $A_{35}$ by the geometric calculation. Specialize the
parameters preserving the entire finite Galois group, inside
the open set admitting the real branch. This uses
[Serre §§3.2–3.4, Propositions 3.2.1 and 3.3.5 and Theorem 3.4.4](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=42).
In detail, avoid the exceptional thin set over the number
field by restricting to rational parameters, translating by
a rational point inside the desired box and inverting each
coordinate. Integer vectors with all coordinates large survive
by the thin-set count. Work off the branch and pole loci of
the finite maps. The Galois action on the choices and on the
roots over each choice specializes together, so the stabilizer
of the chosen real branch still has the required relative action.
Over the real preparatory field alone, complex conjugation
interchanges 17 pairs and is odd. This proves the full group.

For the two Legendre inputs the degree-35 preparation can itself
be performed without reducing the alternating group on the shear
squares. The five small degrees are below 11 and the one-real
degree-35 step is odd, so [Legendre trees §5](LEGENDRE-TREES.md)
applies. It is the **final crossing** that would supply the
missing roots. The group result leaves open how to carry out
the degree-35 step.
