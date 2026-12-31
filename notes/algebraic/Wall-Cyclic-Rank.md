# How many products are needed for a cyclic square witness?

2026-12-31 UTC · Codex (GPT-6) · Front 4 · [proof-review]

## 0. Mechanism and failure tests

Try to solve [Global Factors (10)](Wall-Global-Factors.md#L852)
by choosing both fields' elements adaptively and mixing them by
a fixed rational formula. This includes arbitrary pure-field
preparations before mixing. A successful orbit gives the prescribed
root by the signed offsets of [Relative Offsets §3](Wall-Relative-Offsets.md).
The [torsion test](Wall-Cyclic-Torsion.md) leaves infinite-order
points open. Here there is no torsion hypothesis.

Test whether a quotient of two bounded sums of products can
possibly work, even on isolated arithmetic inputs. An unbounded
lower bound excludes all such recipes together. A failure of
the local normalization, or of the rank bound when the reduced
generator has small degree, would leave the corresponding
recipes open. Check the coefficient minors, a nonprimitive
reduction and a nonuniformizing parameter by exact arithmetic
within an hour. A vanishing required minor or a failed dimension
bound invalidates that proof step.

## 1. Statement [proof-review]

Suppose $K/\mathbb Q$ has odd degree $n>1$, $J/\mathbb Q$ has
degree $m>1$, and some prime $q>2m$ is unramified and inert in
$K$ and totally ramified in $J$. These hypotheses include every
single cyclic helper of [Global Factors §8.3](Wall-Global-Factors.md#L852)
since $2m\mid q-1$. The two local fields are linearly disjoint,
so also the global fields. Choose **any** generators $a$ of $K$
and $z$ of $J$. Suppose
$$
              W^2=\gamma(z-a),\qquad \gamma\in J^\times,\quad
              W\in KJ.                                        \tag{1}
$$
Use the rank of a tensor in $K\otimes_\mathbb Q J$, the least
number of products $k_i j_i$ in a sum representing it.

**Theorem.**

1. Every square minor of the rectangular matrix of values of
   $W$ on the $n$ by $m$ pairs of embeddings is nonzero. This
   also holds for $1/W$. In particular both ranks are
   $N=\min(n,m)$.
2. Write $W=A/B$ with tensor ranks $r,s$ of $A,B$, ordered
   $r\ge s$ by interchanging them and taking the reciprocal if
   needed. Then
   $$
                        N\ \le\ s^2\big(r+(s-1)/2\big).          \tag{2}
   $$
   In particular $\max(r,s)\ge(2N/3)^{1/3}$.

For the assignment take $a=-1/t^2$, $z=u$, $W=w/t$.
Odd degree ensures $a$ still generates. Pure-field multiplication
preserves rank. Thus a bounded rational expression using arbitrary
elements of $K$ and $J$ as inputs, with only $+,-,\times,/$
after mixing, **cannot** give these witnesses in unbounded
degrees with $m\ge n-2$. Indeed product ranks multiply at most,
sum ranks add at most, and each gate on quotients with both ranks
at most $R$ costs at most $2R^2$ in each new rank. Starting from
1 gives the bound $2^{2^d-1}$ at depth $d$. The choices of the
inputs and the shape at each degree can depend on both fields.

This obstruction includes the projective witnesses (1) obtained
from the square numerator test in a single such helper. Part 1
also says that any $n$ of the direct reciprocal columns at $t$
are independent if $m\ge n$. It does not exclude the intended
dependence among $n+1$, other drawings, or even the stated square
identity using unrestricted arithmetic. A mixed square-root
extraction is not a rational gate. The larger towers of Relative
Offsets need not have such a prime.

## 2. One small parameter at the ramified prime

Use $F=K_q$, $H=J_q$ and $v(q)=1$. Pick $c\in\mathbb Q_q$
and the largest integer $h$ with $v(a-c)\ge h$. For instance
expand $a$ in an integral basis starting with 1 and take the
minimum valuation of the other coefficients. Then
$y=(a-c)/q^h$ has residue outside $\mathbb F_q$ but the degree
of that residue may be less than $n$. Put $u=(z-c)/q^h$.

* For integral $u$ lift its residue to $e\in\mathbb Z_q$.
  Write $u-y=(e-y)(1+x\delta)$ with $x=1/(e-y)$,
  $\delta=u-e$.
* For a pole use $u-y=u(1+x\delta)$ with $x=-y$ and
  $\delta=1/u$.

In either case $x\in\mathcal O_F$ generates $F$ and
$\delta$ in the maximal ideal generates $H$. The binomial
series with exponents $\alpha=\pm1/2$ have integral coefficients
over $\mathbb Z_q$ (approximate $\alpha$ by nonnegative integers)
and converge at $x\delta$. Divide $W$ by the series with
exponent $1/2$. The square of the quotient has the form
$C D$ for $C\in F^\times,D\in H^\times$. This quotient itself
is a product of pure factors. In fact $N_{F/\mathbb Q_q}(C)D^n$
is a square in $H$ by taking norm to $H$, so $D$ is a rational
local scalar times a square there. After removing that square
root we have a square root of an element of $F$ in $FH$.

For completeness, that last square root also separates.
Write its square as $q^k e'$ with $e'$ a unit of $F$.
The quotient of $e'$ by a rational unit of matching residue
square class is square in $F$, since $n$ is odd. **In the case
at hand** the remaining rational scalar has a square root in
$FH$, hence already in $H$ by $[FH:H]=n$ odd. Thus row and
column multiplication reduce the two assertions to
$$
       U_\alpha=(1+x\delta)^\alpha
                  =\sum_{i\ge0} c_i x^i\delta^i,\qquad
                    c_i=\binom{\alpha}{i}.                     \tag{3}
$$
All ranks of tensors over $\mathbb Q$ persist after extension
to $\mathbb Q_q$. The embedding matrices are obtained using
invertible evaluation matrices for the two fields, and a
pure factor multiplies rows or columns by nonzero scalars.

**Minors.** For $k$ chosen rows $x_i$ and columns $\delta_j$,
divide the determinant of (3) by both Vandermondes. Expansion
of a finite truncation gives a sum indexed by
$0\le l_1<\cdots<l_k$ of $\prod c_{l_i}$ times two alternant
quotients. Each quotient is an integral homogeneous polynomial
of degree $\sum l_i-\binom k2$, by divisibility by the pairwise
differences. Thus the sum converges and, modulo the maximal
ideal, only $l_i=i-1$ contributes. Its value $\prod_{i<k}c_i$
(indices starting at zero) is a unit since $q>2m$. Both
Vandermondes are nonzero in characteristic zero. This proof
allows arbitrary collisions in reduction on either side.

## 3. Reducing a quotient to truncated series

After the pure scalings and possible reciprocal let
$U_\alpha B=A$, where $A,B$ have ranks $r,s$ respectively.
There are subspaces $V,D\subset F$ of dimensions $r,s$ over
$\mathbb Q_q$ with $A\in V H$ and $B\in D H$. Put
$$
                          k=\lceil N/s\rceil .
$$
We can multiply both spaces by one nonzero element of $F$
so that **every** element of $D$ has polynomial degree at
most $n-k$ in $x$. Indeed require the top $k-1$ coefficients
of the products of a multiplier with a basis of $D$ to vanish.
These are $s(k-1)<N\le n$ linear equations on $F$. A nonzero
solution acts invertibly since $F$ is a field.

Use the lattices cut out by the order $\mathbb Z_q[x]$ in
$V,D$ and a complementary basis to the lattice of $V$.
These direct summands exist by saturation over $\mathbb Z_q$.
Use **the order**, even when its reduction is nonreduced.
Let $P$ be the minimal polynomial of $\delta$. The order
$\mathbb Z_q[\delta]$ is free of rank $m$ and
$\bar P(Z)=Z^m$, since every conjugate has positive valuation.
This holds even for $\delta$ of valuation much larger than
$1/m$. In the tensor of the two orders (3) converges integrally,
since $\delta^m\in q\mathbb Z_q[\delta]$.

Multiply the lattice of $D$ tensored with $\mathbb Z_q[\delta]$
by (3) and project modulo the extended lattice of $V$.
Over $\mathbb Q_q$ the kernel contains the whole $H$-line
through $B$, of dimension $m$. Reduction of this integral
matrix modulo $q$ can only decrease rank, so the reduced
kernel has dimension at least $m$ over $\mathbb F_q$.

The vectors divisible by $Z^{m-k+1}$ in the domain have
dimension $s(k-1)<m$. Choose a kernel vector of order at
most $m-k$, divide out its initial power of $Z$ and truncate
to length $k$. We obtain polynomials $b_i(X)$ in the reduced
denominator space, $b_0\ne0$, with
$$
               a_j(X)=\sum_{i=0}^j c_{j-i}X^{j-i} b_i(X),
                              \qquad 0\le j<k,                 \tag{4}
$$
all in the reduced numerator space. Indeed the projection
is coefficientwise, and the reduced $x$-order is the polynomial
ring modulo the reduced monic degree-$n$ equation. No product
in (4) reaches degree $n$ by the multiplier choice. Thus (4)
holds in the **polynomial ring**. The two spans have dimensions
at most $s,r$. No assumption on the residue degree of $x$
was used.

## 4. A bound on consecutive cancellations

For distinct offsets $i_1,\ldots,i_d<j$ and $j+d-1<k$ the
matrix
$$
                  (c_{j+h-i_l})_{0\le h<d,\ 1\le l\le d}        \tag{5}
$$
is invertible over $\mathbb F_q$. Put $t_l=j-i_l$. Divide
out $c_{t_l}$ and clear the denominators
$\prod_{v=1}^{d-1}(t_l+v)$ columnwise. Up to row signs the
polynomials being evaluated are
$$
     \prod_{v=0}^{h-1}(T+v-\alpha)
                \prod_{v=h+1}^{d-1}(T+v).
$$
They form a basis through degree $d-1$. Evaluation at
$T=\alpha-e$, $0\le e<d$, is triangular with nonzero diagonal,
since $q>2m$ and $d\le m$. Thus evaluation on the distinct
$t_l$ is invertible too.

Put $D_j=\max_{i\le j}(\deg b_i-i)$, ignoring zeros, and
$h_j=j+D_j$. These heights increase strictly. Mark an index
when $b_j$ reaches degree $h_j$, or when $a_j$ does. There
are at most $s$ marks of the first kind and $r$ of the second
by independence of distinct leading degrees. Index 0 has both.

At a mark suppose $p$ marks of the first kind have occurred,
including the current one if applicable. There cannot be $p$
consecutive unmarked indices immediately following it. Through
such a gap the maximum $D_j$ stays fixed. Its earlier achievers
are a nonempty set of $d\le p$ first-kind marks. In each of
the first $d$ positions of the gap the leading coefficient
in (4) at height $h_j$ is zero. This gives precisely (5)
times the nonzero vector of the earlier leading coefficients,
a contradiction.

Charge each mark and the following gap at most $p$ positions.
The charges at first-kind marks sum to at most $s(s+1)/2$.
The at most $r-1$ other marks cost at most $s$ each. Hence
$k\le sr+s(s-1)/2$, proving (2). The argument uses consecutive
rows only. Arbitrary minors of the coefficient array are not
assumed invertible.

## 5. Arbitrary disjoint helpers [proof-review]

There is also a weaker uniform obstruction with **no** assumption
at any prime. Let the normal group of $K$ be $S_n$ or $A_n$,
$n\ge5$, and let $J$ have degree $m$ and be linearly disjoint
from $K$. For (1) write $W=A/B$ with numerator rank $r$ and
denominator rank $s$ **without reordering**. Either $r+s>n$ or
$$
                        m\le s\,2^{r+s-2}.                      \tag{6}
$$
Thus changing to the multiquadratic fields in Relative Offsets
does not rescue bounded rational formulas.

Take bases in $K$ for the two coefficient spaces of dimensions
$r,s$. Call their
embedding matrices $V,D$. Every maximal minor of either matrix
is nonzero. At least one is nonzero by separability, and the
normal group is transitive on subsets of each given size.
Fix $l=r+s\le n$ rows and consider the determinant
$$
          \det[\,V\mid \operatorname{diag}(\sqrt{Z-a_i})D\,]
$$
on those rows. Each term of the expansion by column blocks
has a nonzero coefficient and a different subset of radicals.
Take the product over all signs, modulo simultaneous reversal
(fix the first sign). It is invariant under every sign flip,
including the first since $2^{l-1}$ is even. It is a polynomial
in $Z$ of degree at most $s\,2^{l-2}$, nonzero since the linear
polynomials have independent square classes over the algebraic
closure of the constants by their distinct zeros.

Every conjugate of $z$ is a root. Indeed specialize (1) and
$A=WB$ at that column in all rows. After absorbing the common
square root of the scalar, the two column blocks give a
dependence for some signs. The denominator vector is nonzero
because it evaluates a nonzero field element. The polynomial
therefore has at least $m$ distinct roots. Unlike (2), this
bound uses the denominator rank in the original orientation.

## 6. Checks [exact]

The [shared replay](scripts/WALL_relative_offsets.mjs) verifies
all 8,326 instances of (5) with $j+d\le16$, both signs of the
exponent and $q=37$. For $n=15,m=16$ it works in the orders
modulo 37 with relations $(X^3+X+3)^5=0$ and $Z^{16}=0$.
The cubic has no root in the residue field. Such a reduction
occurs by adding 37 times a generator of the unramified
degree-15 field to a lifted cubic root in its degree-three
subfield, choosing the added generator integral with residue
degree 15. Any automorphism fixing the sum first fixes the
cubic root by reduction and then fixes the generator.
One can take $\delta=\pi^3$ with $\pi^{16}=37$ since
$3\cdot11=2\cdot16+1$.

Both truncated series have rank 15 and the projected
multiplication matrix of §3 with $D=V=\langle1,X\rangle$
has nullity four for each, below the required 16.
For (6) the three slots $1,3,4$ with blocks $(1,X)$ and
$X^2$ give a quadratic sign product, with value 168516 at
5 by direct multiplication in $\mathbb Q(\sqrt2)$. These
are controls of the algebra, not a proof by sampling.
