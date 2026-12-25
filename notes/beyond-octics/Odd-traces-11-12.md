# Four odd traces in degrees eleven and twelve

2026-12-25 UTC · Codex · Beyond octics · full $P$

## Tests

Use a generator $y$ of the input algebra with $p_1=p_3=p_5=p_7=0$,
where $p_j=\operatorname{Tr}(y^j)$. The last step will be one sextic
graph against a cubic Bézier. Test the following ways of obtaining
the generator **before** that crossing.

* Allow $y$ to be a quotient of two quadratics in the original root
  $x$. After removing translation and scale the parameter count is
  exact. If the valid fibre is a single orbit whose size has a prime
  factor above ten, this method cannot give a generic formula using
  arbitrary towers of degree at most ten for the preparation. Excess
  points where a pole coincides with an input slot have to be removed.
* Allow $y$ to be a polynomial of degree at most three in $x$. Test
  whether a successful presentation can be recovered over the input
  field without the coefficients of the change. More than one solution
  at the generic successful input would defeat the proposed linear
  recovery. Require real inputs in every signature, including both
  totally real signatures.
* For degree eleven also allow a free twelfth entry. See if varying it
  and changing the original coordinate by a fractional linear map can
  supply the missing trace. Dimension and descent both matter.
* To make the cubic test square, allow the fourth power too, or in
  degree eleven keep the cubic and add the spare slot. Test the
  anticipated 105 choices for low-degree branches on **totally real**
  rational inputs. A large alternating group would exclude preparation
  of these changes by small steps there. A small orbit would instead
  give a candidate route to actual acquisition.

## 1. A coefficient test that constructs all the real roots [proof-review]

**Result.** For each of $n=11,12$ there is an irreducible hypersurface
in the space of monic polynomials on which a generic input admits a
unique centered cubic change up to scale. A rank test on the original
coefficients suffices, even at nongeneric inputs. It works on real
open pieces *of the hypersurface* in every signature, including the
totally real ones. It does not settle either all-input question.

Let $f$ be monic of degree $n$ over a real subfield $F\subseteq P$,
$x$ the class of $X$ in $F[X]/f$, $T$ the trace, $s_j=T(x^j)$.
All these data can be computed before knowing any root. Form
$$
 w=a(nx-s_1)+b(nx^2-s_2)+c(nx^3-s_3),\qquad
 g_j(a,b,c)=T(w^j),\quad j=3,5,7.
$$
Make a matrix $A$ with the 105 monomials of degree 13 in $a,b,c$
as columns. Its rows are the coefficients of $m g_j$ as $m$ runs
over the monomials of degree $13-j$. Only $s_0,\ldots,s_{21}$ enter.

* Rank 105 rules out every such change, over any extension.
* **Rank 104 constructs all real roots of $f$ in $P$.** Take a
  nonzero right kernel vector $v$. With $Z=(a,b,c)$ choose $i$
  such that $v_{Z_i^{13}}\ne0$. Use
  $Z_j=v_{Z_i^{12}Z_j}/v_{Z_i^{13}}$ for all three coordinates.
* More generally, for ranks 95 through 104, **one real projective
  solution is sufficient**, even if given only by a real existence
  argument. This range uses the degree-ten result of
  [D9–D10](D9-D10-quintic-graphs.md) [proof-review].

Indeed every geometric common zero gives a kernel vector by evaluation.
Conversely, with no common projective zero the three forms are a regular
sequence in the polynomial ring in three variables. Their quotient has
Hilbert series $\prod_{j=3,5,7}(1+t+\dots+t^{j-1})$, of top degree 12.
Thus any deficiency gives a point. Any $k\le14$ distinct projective
points give $k$ independent evaluations in degree 13. For each point
multiply linear forms vanishing at the other points and nonzero there,
then fill the degree using another such nonvanishing form. This proves
the ratio formula in corank one. In corank at most ten there are at
most ten geometric points, so the normalized coordinates of any real
point have degree at most ten over $F$. They lie in $P$. Nothing
about the reality of a lone evaluation needs to be assumed in corank one.

### 1.1. Crossing and inversion [proof-review]

Write $e_j$ for the elementary symmetric functions of the $n$ slots
of $w$, with $e_{12}=0$ in degree eleven. Newton's identities give
$e_1=e_3=e_5=e_7=0$. For $\chi_w$ the characteristic polynomial,
$$
 \begin{aligned}
 X^{12-n}\chi_w(X)&=E(X^2)-e_9X^3-e_{11}X,\\
 E(U)&=U^6+e_2U^5+e_4U^4+e_6U^3+e_8U^2+e_{10}U+e_{12}.
 \end{aligned}
$$
Cross the graph of $E$ with $(t^2,e_9t^3+e_{11}t)$, on successively
large intervals with rational endpoints if needed. An affine change to
$[0,1]$ gives cubic Bernstein coefficients in $P$. There are only
finitely many crossing points, so isolate each by a rational box
even at a tangency. The abscissa and its two signed square roots
give all candidates for $t$. If the ordinate vanishes identically,
one can also just solve $E$. These are the rules
[poly_graph, cubic_bezier, restrict and inter_x](../../Pptc/Defs.lean)
and [degree eight](../../Pptc/Algebraic/AllOctics.lean) [Lean].

For each real input root $\alpha$, $w(\alpha)$ is among these $t$.
Solve $w(X)-t=0$ and retain just the real roots satisfying $f$.
This is always a nonconstant polynomial of degree at most three.
The argument requires neither distinct transformed values nor an
irreducible input. It also works for a nonconstant rational change
of degree at most eight with no poles at the slots, by clearing its
denominator on inversion. For an extra twelfth entry at $n=11$ use
the characteristic polynomial on the product with $F$ and omit the
factor $X^{12-n}$, now allowing $e_{12}\ne0$. The spurious candidate
is harmless. Algebraic input gives output in $P_{\rm Alg}$.

### 1.2. Why the test has codimension one [proof-review]

Work over $\mathbb C$ with ordered roots. Set
$W_n=V(\sum y_i,\sum y_i^3,\sum y_i^5,\sum y_i^7)\subset\mathbb A^n$.
It is an integral complete intersection of dimension $n-4$.
The finite map to elementary symmetric coordinates identifies its
equations with four coordinate equations by Newton. The Jacobian
has rank four whenever there are four distinct squares, by Vandermonde.
The remaining set has dimension at most three. Thus the cone is
generically reduced, Cohen–Macaulay and regular in codimension one,
hence normal. All components contain the vertex, proving irreducibility.

Use the incidence $R(x_i)=y_i$ with $y\in W_n$ and $R$ monic cubic
with three free coefficients. Monicity fixes the simultaneous scale.
It is finite free over $W_n\times\mathbb A^3$ and has dimension $n-1$.
It is irreducible. To see this, fix generic distinct $y_i$ and the
nonconstant coefficients of $R$, and vary its constant term. The
two simple finite branch values for each inverse cubic are disjoint
from all the others, since the coincidences impose proper equations.
Their loops act by transpositions on that factor alone. For each
factor these generate a transitive group, since the cover is connected
and the loop at infinity is the inverse product of the finite loops.
The product action is transitive on all tuples of choices. Equivalently
the finite étale cover on the complement of the discriminants is
connected already on this line. Freeness excludes extra vertical
components.

The rank-104 open condition on this incidence is nonempty by §1.3.
Translation in $R$ is forced by the mean, so the ratio formula recovers
the monic $R$ on that open set and then all $y_i$. Projection to the
ordered $x_i$ is generically one-to-one. Passing to unordered
coefficients preserves dimension and irreducibility, and the same
recovery works there. The image closure is an irreducible hypersurface.
Degree one and two changes alone have image dimension at most $n-2$
by the same parameter count. Rank 104 therefore detects genuine cubic
changes beyond the originally supported polynomials.

### 1.3. Nonemptiness, signatures and exact tests [proof-review, exact]

Use the two seeds
$$
 Y\prod_{j=1}^5(Y^2-j^2)+Y^2+1,\qquad
 \prod_{j=1}^6(Y^2-j^2)+Y^3+Y .
$$
[odd_traces.py](scripts/odd_traces.py) checks alternating signs at
rational separators and rank 104 modulo $1000003$. The direction
$[1:0:0]$ gives an exact kernel over $\mathbb Q$, proving equality
in characteristic zero. The actual degrees after padding are
$12,10,8,6,4,3,2,1$ and $12,10,8,6,4,3,2,1,0$, respectively.

Among supported monic polynomials the nonvanishing minor is open dense
in the free coefficients. Every feasible real signature contains an
open set in this space. Start at
$Y^{n\bmod 2}\prod(Y^2-A_j)$ with distinct nonzero real $A_j$ of the
required signs. Choose a nearby rank-104 polynomial with simple roots
$y_i$ and $e_9e_{11}\ne0$. Take the inverse branches near $x_i=y_i$ of
$x_i+\delta x_i^2+\epsilon x_i^3=y_i$ for small real $\delta,\epsilon$
with $\epsilon\ne0$. They respect conjugation, preserve the signature
and preserve the minor. They give a kernel, so the rank is still 104.
The inverse function theorem in the individual slots, followed by the
rational recovery, gives real pieces of dimension $(n-4)+3=n-1$
when the constant coefficient of the change is varied too. Rational
choices of the supported polynomial and of the change give coefficients
of the resulting input in $P_{\rm Alg}$ by §1.1 and cubic inversion.
This last observation checks availability of examples. The algorithm
in §1 starts with **only the input coefficients**.

For an independent recovery check the script uses $u^2+uv+v^2=3$.
Taking the second intersection with lines through $(1,1)$ of successive
integer slopes starting at four produces slots $u,-v$ and also zero
in degree eleven. The raw trace is nonzero. The script reconstructs
$[-3:0:1]$ from the coefficients modulo the prime, and the rational
identity $u^3-3u=v^3-3v$ gives the exact upper rank bound and the
characteristic polynomial check over $\mathbb Q$. The surviving
degrees are $12,10,8,6,4,2$ and $12,10,8,6,4,2,0$. These split
examples test recovery. The seeds above test the nonzero cubic ordinate.

## 2. Three finite systems with full symmetric group [proof-review, exact mod p]

**Theorem.** There are totally real rational inputs with Galois group
$S_n$ for which the following projective systems of changes have 105
distinct geometric solutions and Galois group **$S_{105}$**.

| Input degree | The four directions for the first $n$ slots | Additional slot |
|---|---|---|
| 11 or 12 | $n x^j-s_j$ for $j=1,2,3,4$ | none |
| 11 | $x,x^2,x^3,1$ | minus the sum of the first eleven entries |

In each case $p_1$ vanishes automatically. In the four coefficients
up to scale impose $p_3=p_5=p_7=0$. For degree eleven **the same input**
works for both systems. A real solution always exists for these examples,
by conjugation and odd cardinality. No solution can be prepared over
$\mathbb Q$ by a tower of extensions of individual degrees at most
104, even interspersed with arbitrary finite solvable Galois extensions.
In particular the fourth direction cannot be handled uniformly by
degree-ten steps. These examples also exclude a centered cubic, since
its solutions would lie at infinity in the first system.

**This is a restriction on the change of variable.** The original roots
themselves are accessible by degree-$n$ steps. $P$ has unbounded
operations, including unbounded trinomial degrees. This test does
not rule out $P$-valued solutions, larger spaces of directions,
or a different construction. No conclusion about closure of $M$ or
$M_8$ follows.

### 2.1. Certificates

Use the seeds of §1.3, adding $7X^5-5X^4+10X^3+5X^2$ to each.
[odd_sections.py](scripts/odd_sections.py) verifies $n$ distinct real
roots by exact real-root counting, and the following squarefree
input factorizations, listed by degrees.

| $n$ | Transitivity | Cycle fixing one point | A power giving a transposition |
|---|---|---|---|
| 11 | $23:(11)$ | $37:(1,10)$ | $17:(2,9)$ |
| 12 | $43:(12)$ | $109:(1,11)$ | $19:(1,1,2,3,5)$ |

The first two columns give double transitivity, and conjugating the
transposition gives $S_n$. The output certificates for the projective
systems are as follows.

| $n$ | Change | Prime | Squarefree cycle degrees |
|---|---|---|---|
| 11 | Quartic | 1013 | 1,6,98 |
| 11 | Quartic | 1039 | 2,11,25,67 |
| 11 | Cubic with extra entry | 1009 | 1,1,12,91 |
| 11 | Cubic with extra entry | 1013 | 3,17,22,63 |
| 11 | Cubic with extra entry | 1069 | 1,4,7,15,19,59 |
| 12 | Quartic | 1019 | 3,33,69 |
| 12 | Quartic | 1033 | 1,20,23,61 |

**Verifying the schemes.** Write the projective coordinates as
$a,b,c,z$. Take all monomial multiples of the three equations in
degree 13. In each reduction the matrix has rank 455 with 560
columns. Every column of $z$-exponent zero is a pivot when placed
first. Modulo $z$ the whole degree-13 space therefore vanishes in
the quotient, so no geometric point lies on $z=0$. A positive
dimensional projective component would meet that plane. The three
equations form a complete intersection of length $3\cdot5\cdot7=105$.
Its homogeneous quotient has Hilbert series
$\prod_{j=3,5,7}(1+t+\dots+t^{j-1})/(1-t)$, constant Hilbert function
105 from degree 12 on. The parameter $z$ is a nonzerodivisor by
Cohen–Macaulayness.

Hence the 105 free monomials divided by $z^{13}$ give a basis in
the affine chart. All have a factor $z$ before division. Replacing
one such factor by $a$ and reducing computes multiplication by $a/z$.
The code checks the relations on this basis, evaluates the
characteristic polynomial by two independent methods, and checks
squarefreeness and distinct-degree factors using Frobenius and gcd.
Squarefreeness of this polynomial of degree 105 gives 105 simple
points separated by $a/z$. For each prime, the pivot minor excluding
infinity also works in characteristic zero. Each simple point lifts
uniquely by Hensel over the corresponding unramified extension.
Bézout exhausts the characteristic-zero points, so Frobenius acts with
exactly the stated cycle lengths.

**From the table to the group.** The size of an invariant subset
must be a subset sum in every row for that system. The script checks
that the common possibilities are just 0 and 105. Each last row
has an isolated prime cycle of length 67, 59 or 61 after powering
away the smaller cycles. In a transitive imprimitive action both
block size and number of blocks are at most 52, incompatible with
this prime order. Apply Jordan's theorem as stated in
[Jones, Theorem 1.1](https://arxiv.org/abs/1209.5169) to obtain
$A_{105}$. The last row in each group also has an even number of
cycles, hence odd sign in degree 105. This proves $S_{105}$.

**Tower consequence.** The field of any one projective solution
has normal closure with group $S_{105}$, since the intersection of
the conjugate point stabilizers is trivial. For a tower as in the
theorem, pass to successive normal closures over $\mathbb Q$. Above
each preceding normal closure the new group embeds in a product of
groups of order at most $104!$ or in a product of solvable groups,
by adjoining all conjugate steps. The successive projection kernels
for a subgroup of such a product have factors inside the individual
groups. None has a composition factor $A_{105}$, whose order exceeds
$104!$. The whole normal closure cannot surject onto $S_{105}$.

**Size of the obstruction.** The modular assertions hold on a
Euclidean dense set of rational inputs in every signature. Choose
monic coefficients congruent to the example at the finite list of
primes. With $B$ their product, adding $B k_i/D$ to each coefficient
with $D$ arbitrarily large and coprime to $B$ gives arbitrarily good
real approximations. The root signatures of separable real polynomials
are open. In particular the same obstruction is possible in degree
eleven when [Sextic reach §1](Sextic-reach.md) already gives all real
roots in $P$ by a different route.

## 3. A quotient of quadratics [proof-review]

**Theorem.** For a generic input with independent **labelled** slots
$x_1,\ldots,x_n$ over $\mathbb C$, consider nonconstant
$$
 y_i=R(x_i),\qquad R=N/q,\qquad \deg N,\deg q\le 2
$$
without padding, poles at slots, or a specified numerator. Up to
overall scale there are precisely **2115** changes in degree eleven
and **2790** in degree twelve with the four odd traces zero. Each set
forms one orbit over $\mathbb C(x_1,\ldots,x_n)$. In particular this
generic preparation cannot be done by a tower of degrees at most ten.
The statement concerns algebraic formulas over a function field,
even granting the labelled slots in that field. It does not
exclude pointwise constructions in $P$.

### 3.1. Compactification and transitivity

Let $[q]\in\mathbb P^2$ and $[y]\in\mathbb P^{n-2}$, the latter in
the trace-zero hyperplane. Require
$$
 (q(x_i)y_i)_i\in\langle 1,x,x^2\rangle .
$$
These are $n-3$ bilinear equations. Add three homogeneous equations
of degrees $3,5,7$ on the second factor. If the scheme is finite,
the intersection number on the product is
$$
 [H^2 L^{n-2}](H+L)^{n-3}\,105L^3=105\binom{n-3}{2}.
$$
Here $H,L$ are the two hyperplane classes. Each solution has a
unique numerator for chosen representatives of $q,y$.

On the valid open set of degree exactly two, consider first the
incidence with $x$ varying. Pick $y\in W_n$, a rational map $R$ of
degree two (five parameters), and a choice of inverse for each
$y_i$. Overall scaling of $y,R$ costs one. This has dimension $n$
and at most one component dominating $x$-space. In detail, on the
generic parameters the inverse choices give a connected cover by
the argument of §1.2. Vary the additive constant in the target.
The two finite simple branch values of a general degree-two map
give disjoint pairs of branch values for the different $y_i$,
and the loops interchange the two choices independently. The
exceptional parameters have smaller dimension, since the choices
are always finite. This open incidence is generically reduced by
étaleness and §1.2. On the no-pole, coprime open set its equations
are exactly the bilinear construction with the numerator eliminated
by linear interpolation. A dominating component thus has a reduced
finite generic fibre in characteristic zero, consisting of one
Galois orbit.

If the map has reduced degree one, there are only three map parameters.
Even allowing one exceptional index where both $q,N$ vanish gives
dimension at most $(n-4)+3+1-1=n-1$. The extra parameter is the
unconstrained $x_i$ at that index. If the remaining entries are
constant, there are at most two exceptional indices. Odd moments
through five force cancellation within each nonzero square class
by the Vandermonde matrix on at most three squares, weighting by
the entries themselves. The repeated constant must be zero. Thus
the only residual points are
$$
 [y]=[\mathbf e_i-\mathbf e_j],\qquad
 [q]=[(X-x_i)(X-x_j)]\qquad (i<j).
$$
Here $\mathbf e_i$ are coordinate vectors. This proves generic
finiteness including the boundary.

### 3.2. Each excluded point costs fifteen

Near one such point write $y_i=1+\delta$, $y_j=-1+\delta$,
with remaining $m=n-2$ entries $r_k$ and $U_d=\sum r_k^d$.
For monic $q$ nearby use $q(x_i),q(x_j)$ as coordinates. For
given $\delta$ and $q$ the numerator is the linear interpolant with
values $(1+\delta)q(x_i),(-1+\delta)q(x_j)$ plus a multiple of
$(X-x_i)(X-x_j)$. Solve for this multiple by $2\delta+U_1=0$,
since its coefficient is $m$ at the boundary. Thus the bilinear
incidence is smooth there with three local coordinates.

Now $p_3=6\delta+2\delta^3+U_3$ eliminates $\delta$, of order
at least three. The linear parts of $r_k$ form the two-parameter
family
$$
 A/(x_k-x_i)+B/(x_k-x_j)+C,
$$
where $C$ makes the sum zero. Indeed the two interpolated values
vary independently to first order, yielding the two partial fractions.
Write $U_d^{(d)}$ for the sum of the $d$th powers of these linear parts.
The leading forms of $p_7$ and $p_5-(10/14)p_7$ are respectively
$-(14/6)U_3^{(3)}$ and $U_5^{(5)}$, since the terms linear in
$\delta$ have coefficients $14$ and $10$ and the next powers
of $\delta$ have order at least nine.

These binary forms have no common projective zero for generic slots.
Otherwise set $z_k=(x_k-x_i)/(x_k-x_j)$ and write the tail as
$a z_k+b/z_k+c$ with $(a,b)\ne(0,0)$. Its moments of degrees
$1,3,5$ vanish. Such tails have dimension $m-3$ by Newton and
finiteness of symmetric coordinates. The three parameters modulo
simultaneous scaling with the tail add two, and the inverse choices
for the $z_k$ are finite. This gives dimension at most $m-1$ for
the $m$ independent $z_k$, a contradiction. Coprime leading forms
give local length $3\cdot5=15$ by the plane intersection formula
(equivalently their initial forms are a regular sequence).

Consequently the valid length is
$$
 105\binom{n-3}{2}-15\binom n2
 =\begin{cases}2115=45\cdot47,&n=11,\\
                2790=90\cdot31,&n=12.\end{cases}
$$
It is positive, forcing dominance in §3.1. A field giving a point
must have degree divisible by the orbit size, impossible for a
tower of degrees at most ten by the displayed prime divisors.
In degree eleven odd cardinality ensures a real change on the good
real locus by conjugation. Descent to the input field does not follow.

## 4. Testing a free twelfth entry with a fractional linear change

The padded degree-eleven fractional linear family has dimension at
most $8+3-1=10$. Test whether the normal to its image recovers
the pole. Under the inverse change its components should be a sextic
divided by the eighth power of a linear form. A zero normal, a
non-hypersurface image, or identically zero equations on the pole
would defeat this test. If the pole can be obtained in degree eight
then $p_3$ should recover the translation.

### 4.1. A second hypersurface theorem [proof-review]

Let $\mathcal H$ be the closure in monic degree-eleven coefficient
space of
$$
 x_i=M(y_i),\quad 1\le i\le11,\qquad y\in W_{12},\quad
 M\in\operatorname{PGL}_2 .
$$
This is an irreducible hypersurface over $\mathbb Q$. Generically
the inverse fractional linear change and extra entry are **rational**
in the coefficients up to scale. At **every smooth real point** of
$\mathcal H$ with distinct roots and coefficients in $P$, all real
roots are in $P$, even if a real presentation is not supplied.
This includes real open pieces of $\mathcal H$ in every signature
of degree eleven. One can define its equation by eliminating the
displayed parameters on the open set of distinct slots and valid
invertible maps. The proof does not require writing out that
equation.

**Dimension and normal.** Use ordered slots away from collisions,
where the map to coefficients is étale. Irreducibility follows from
§1.2 and the parametrization. At $M$ the identity, a normal covector
to the image of the differential has components $h(y_i^2)$ for
$i\le11$, for a polynomial $h$ of degree at most three. In fact,
extend the covector by zero at slot twelve and annihilate the tangent
space of $W_{12}$, whose defining gradients are independent there.
Annihilating the three infinitesimal projective transformations
$1,y,y^2$ thus requires
$$
 h(y_{12}^2)=0,\qquad
 \sum_{i=1}^{12} h(y_i^2)=\sum_{i=1}^{12}y_i^2 h(y_i^2)=0.
$$
The omitted middle sum vanishes by the four odd moments. At the
tuple $\pm1,\ldots,\pm6$ with last entry $6$, there is no nonzero
solution of degree at most two. Such an $h$ would have the form
$(U-36)\ell(U)$ for linear $\ell$, giving
$\sum (y_i^2-36)\ell(y_i^2)^2=0$, impossible over the reals
unless $\ell=0$ (and the matrix is real). Thus the normal space
has dimension one and the image has dimension ten. Since scaling
$y$ is redundant, this is also the upper bound.

For general $M$ write $\phi=M^{-1}=(aX+b)/q(X)$ and
$q=uX+v$. The normal at a generic point has components
$$
 g(x_i)=\phi'(x_i)\,h(\phi(x_i)^2).
$$
This is the covector transformation rule, since $d y_i=\phi'(x_i)d x_i$
for fixed $M$. At any smooth separable input over $F\subseteq P$,
take the gradient of a defining equation in the monic coefficients
and pull it back to the ordered roots. Its entries are values of
a **nonzero polynomial $g\in F[X]$ of degree at most ten**.
Indeed the differential in slot $i$ differentiates $f$ to
$-f(X)/(X-x_i)$, whose coefficients are polynomials in $x_i$ over
$F$ by synthetic division.

**Recovering the pole.** The denominator in the normal formula
is $q^8$, the numerator has degree at most six. Consequently
$$
 [X^j]\big(g(X)(uX+v)^8\bmod f(X)\big)=0,\qquad j=7,8,9,10. \tag{4}
$$
These four binary octics cannot all vanish identically. Otherwise
$g X^k\bmod f$ has degree at most six for $0\le k\le8$. First
$\deg g\le6$, then $k=7-\deg g$ gives a contradiction.
Hence every real candidate for $[q]$ is obtainable in $P$ by
[degree eight](../../Pptc/Algebraic/AllOctics.lean) [Lean].

In fact (4) generically determines a single pole. On the parameter
space use the normal to the differential wherever this has dimension
one, whether or not the image point is smooth. At the test tuple
and $M=1$ the [exact check](scripts/odd_poles.py) gives
$$
 163g=163X^6-9695X^4+149212X^2-411840,\qquad
 \gcd\big((4)\big)=u
$$
up to units, with the gcd taken **homogeneously**. After dividing
by the known linear factor corresponding to $q$ on parameter space,
absence of further common zeros is open by projectivity. Thus the
generic gcd is linear, computed over the input field.

To see rationality of the remaining translation, choose a fractional
linear $B$ with denominator $q$ over that field. Up to scale
$\phi=B+d$. The polynomial of degree at most six in $B$ interpolating
$g(x_i)/B'(x_i)$ is proportional to $h((B+d)^2)$ after absorbing
scale in $h$. Its top coefficient is generically nonzero by the
test tuple. The degree-five coefficient divided by six times the
degree-six coefficient is $d$. Interpolation is over $F$ by
reduction in $F[X]/f$. The twelfth entry is then forced. This proves
the generic assertion.

### 4.2. Smooth real points, including limits [proof-review]

At a smooth real point with simple slots, approximate inside the
real hypersurface by points in the generic open set just proved.
This is possible since a proper algebraic subset of the irreducible
hypersurface cannot contain a real smooth open patch. Real data there
give real changes by the rational recovery. Label the continuously
varying slots compatibly with conjugation. Normalize the real
denominators to unit norm and the twelve-entry tuples separately
to unit norm. Pass to a convergent subsequence. Only the existence
of a real limiting presentation is used. No closure of $P$ under
limits is assumed.

The limiting $q$ satisfies (4), using the continuous gradient.
If it vanishes at a slot, that slot is real and in $P$ by (4).
Division leaves degree ten, settled by [D9–D10](D9-D10-quintic-graphs.md)
[proof-review]. Otherwise the limiting $q(x_i)y_i$ are the values
of a real linear polynomial, by interpolation at two distinct slots.
The resulting change cannot be constant. Eleven equal entries $c$
with the last $-11c$ give $p_3=(11-11^3)c^3$, forcing the zero
tuple, contrary to normalization.

Now choose $B$ over $P$ with denominator $q$ as above and scale the
real change to $B+d$. The cubic
$$
 \sum_{i=1}^{11}(B(x_i)+d)^3-
 \left(\sum_{i=1}^{11}B(x_i)+11d\right)^3=0
$$
has coefficients in $P$ and leading coefficient $11-11^3\ne0$.
Therefore the required real $d$ lies in $P$. Apply §1.1 on the
padded tuple, then invert the fractional linear change.

For the signature assertion, choose a supported separable degree-twelve
polynomial with the required number of real slots plus one, as in §1.3,
and designate one real slot as the spare. The finite symmetric map is
étale at such tuples. They form a real smooth patch of full dimension
on $W_{12}$ for the corresponding conjugation pattern. Vary the map
over the reals too. The generic open conditions above therefore occur
in each signature. One may take the supported coefficients and map
rational, since the conditions persist locally. The input coefficients
then belong to $P_{\rm Alg}$ by the supported crossing and the
removal of the real spare slot.

### 4.3. A totally real $S_{11}$ input separating the methods [exact, proof-review]

Take
$$
 G(Y)=\prod_{j=1}^6(Y^2-j^2)+Y^3+Y-2,\qquad
 D(Y)=G(Y)/(Y-1),\qquad f(X)=X^{11}D(1/X)/D(0).
$$
The script [odd_sections.py](scripts/odd_sections.py) checks that
$D$ has eleven distinct real roots, $D(0)\ne0$, and its reductions
at $37,19,79$ have cycle types $(11),(1,10),(1,1,2,7)$, respectively.
Thus $f$ is totally real with group $S_{11}$ as in §2.1. Its
centered cubic matrix has rank 105 modulo $1000003$, so **no**
centered cubic change exists even over $\mathbb C$. Yet $1/x$ with
spare entry $1$ works. The actual degrees of $G$ are
$12,10,8,6,4,3,2,1,0$. This verifies that padding and a pole can
recover an input missed by §1. The same script checks that the
original two supported seeds of §1.3 have group $S_n$ over
$\mathbb Q$.

## 5. Specialization without an analytic limit operation [proof-review]

**Theorem.** On **either** the cubic hypersurface of §1 or the
padded fractional linear hypersurface of §4, every separable input
over $P$ of local hypersurface multiplicity $1,3,5,7$ or $9$ has all
its real roots in $P$. In particular the cubic result covers every
smooth point even if the rank test degenerates. At any smooth point
over $F\subseteq P$ the specialization below can be taken over $F$
itself. Multiplicity here refers to a reduced defining equation,
not the order of any chosen determinant.

**Slice.** Let $H$ be an irreducible defining equation and $c$ the
input coefficient vector in $\mathbb A^n$. Let $Z$ be a proper
closed subset of $H=0$ off which the rational recovery is defined.
Choose $b$ so that the initial homogeneous part at $c$ of degree $m$
and the highest homogeneous part of $H$ are both nonzero at $b$.
Project parallel to $b$. The closure of the projection of $Z$ has
dimension at most $n-2$ in $\mathbb A^{n-1}$. Choose $a$ so the
projected line through $c$ in direction $a$ is not contained in it.
These choices require only a nonempty Zariski open over an infinite
field. Up to a constant,
$$
 H(c+t a+z b)
$$
is monic in $z$, reducing at $t=0$ to $z^m$ times a polynomial
nonvanishing at zero. By [Hensel factorization over a complete local
ring](https://stacks.math.columbia.edu/tag/04GE) it has a monic factor
of degree $m$ over $P[[t]]$ reducing to $z^m$.

Order $P((t))$ by positive infinitesimal $t$. For odd $m$, choose
a root of this factor in a real closure. The resulting ordered
extension has degree at most $m$. Its finite elements modulo the
infinitesimals have residue field of degree at most $m$ over $P$.
Indeed lift linearly independent residues. In any proposed relation
over $P((t))$, divide the coefficients by their lowest power of $t$
and reduce to contradict independence. The residue field is
Archimedean, so embeds in $\mathbb R$ fixing $P$. By
[D9–D10](D9-D10-quintic-graphs.md) [proof-review] it equals $P$ for
the listed $m$. The chosen root is finite by the monic equation
with finite coefficients, and has residue zero. For $m=1$ one can
work throughout with $F[[t]]$ and $F((t))$, so the residues lie
in $F$.

**Recover and reduce.** The slice now gives a point outside $Z$
specializing to $c$. Use the generic rational recovery. In the
cubic case normalize $[a:b:c]$ of §1 by the coordinate of greatest
absolute value, independently of the slice notation. The residual
triple is nonzero and solves all three forms, which are polynomial
in the input. In the padded case similarly normalize the two
coefficients of $q$. If the residual denominator has a zero at a
slot then it gives a root in the residue field, leaving degree ten.
Otherwise its value is invertible in the specialized quotient algebra.
Normalize the generic numerator of $\phi$ independently. The four
moments are homogeneous in its scale, so still vanish after reduction
in the quotient with the extra entry. A constant residual map is
impossible by the $11-11^3$ argument and the nonzero numerator.
In both cases §1.1 concludes. All field operations on Laurent series
are used only to prove existence of coefficients in the original
field. There is no new PowerPoint rule.

## 6. What is left

The two hypersurface arguments detect input families. The finite
obstructions in `2–3 leave open **both** all-input problems. For
a hypothetical irreducible input over $P$, it would suffice to find
any nonzero trace-zero $w$ in the input field with the three remaining
odd traces zero. Its real image would be in $P$ by §1.1 and trace
zero would then force $w=0$. In degree eleven only the signatures
with nine and eleven real roots still need such a construction or
another endpoint, by [Sextic reach](Sextic-reach.md). In degree twelve
one must also allow a reducible input with a degree-eleven factor.
The uniform bound for all signatures, including rational inputs with
output in $P_{\rm Alg}$, stays at ten [proof-review].
