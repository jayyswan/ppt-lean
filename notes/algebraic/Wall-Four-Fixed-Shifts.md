# Varying the generator with four fixed shifts, including all twists

2026-12-28 UTC · Codex · full $P$ · [proof-review]

## 0. Relevance and test before computation

Test [Infinite Bases §4](Wall-Infinite-Bases.md), the question
after Proposition 4.1(e). Can varying the generator and all
projective scalars supply an infinite family with a prescribed
list of shifts, usable in [Nearby Poles](Wall-Nearby-Poles.md)?
Try the contact count from
[Orientation Search §4](../generalization/ORIENTATION-SEARCH.md)
in the reverse direction. Work at fixed number fields, in all
degrees $n\ge7$, with at least four distinct shifts. If a
low-genus family survives, test whether it supplies actual new
generators rather than diagonal points. Otherwise use
non-density on the two-coordinate surface to reduce an infinite
set to such a curve. This would decide the fixed-field
twist-union question in the stated range. At equality check
all cross ratios, then the two zeros and poles of a moving
projective change. A failed equality argument would leave
four shifts open even if five work. One hour of compute for
checks of the proof. No search over fields.

## 1. Statement [proof-review]

**Theorem.** Let $K/F$ be a number field extension of degree
$n\ge7$. Fix any four distinct nonzero $t_j\in F$. There are
only finitely many $s\in K$ with $F(s^2)=K$ and
\[
                     s^2+t_j\in F^\times K^{\times2}
                       \qquad (1\le j\le4).                       \tag{1}
\]
One may even just require that $s^2$ have at least seven distinct
conjugates over $F$. All four scalar classes can vary. The
arithmetic argument uses external non-density on a surface (§3).
The geometric theorem in §2 has no such dependency.

For a field with action containing $A_n$ every $s\in K\setminus F$
has $F(s^2)=K$, by primitivity and $n>2$. Thus this gives
off-diagonal finiteness for the variety of
[Infinite Bases §4](Wall-Infinite-Bases.md) for $m\ge4$ in
the indicated degree range. It applies separately over every
fixed number field of data with the same degree condition. It
does not assert finiteness over their union or a bound independent
of the field. Three shifts remain open here.

## 2. The borderline geometric argument [proof-review]

Work over an algebraically closed field of characteristic zero.
Let $C$ be smooth projective of genus at most one. Suppose
there are $n\ge7$ pairwise distinct rational functions $Y_i$
on $C$, all nonzero squares, at least one nonconstant, with
each $Y_i+t_j$ nonzero and
\[
                   (Y_i+t_j)/(Y_k+t_j)\text{ square}            \tag{2}
\]
for all $i,k,j$. We show that this is impossible.

Choose a map $Y_i:C\to\mathbb P^1$ of maximum degree $H>0$.
Above $0,\infty$ all its multiplicities are even, accounting
for at least $H$ ramification. For each $j$ let $B_j$ be the
points where $Y_i+t_j$ has odd valuation. Poles are even and
(2) makes the four sets independent of $i$. They are disjoint.
Above $-t_j$, the ramification is at least $(H-|B_j|)/2$,
since an odd multiplicity costs at least half its excess over
one, and an even multiplicity at least half itself. Thus
\[
  2H+2g(C)-2\ \ge\ H+(4H-R)/2,\qquad R=\sum_j |B_j|.
\]
In particular $R\ge2H$.

At each of those $R$ places, **every map has the same value**.
For any $k\ne i$, pull back the diagonal of
$\mathbb P^1\times\mathbb P^1$ under $(Y_i,Y_k)$.
It is an effective divisor of degree $H+\deg Y_k\le 2H$.
So $g(C)=1$, $R=2H$, all degrees equal $H$, and **each**
pairwise diagonal divisor is precisely the same reduced
divisor $B=\sum_j\sum_{p\in B_j}p$. This last conclusion holds
for pairs omitting the maximal map as well.

Consequently every four-point cross ratio is constant. Write it
as a quotient of products of two determinants of homogeneous
coordinate pairs. The line bundles cancel and both divisors
are $2B$. Choose distinct constants $a_i\in\mathbb P^1$ by
evaluating at one point off $B$. The unique moving projectivity
sending the first three $a_i$ to the first three $Y_i$ sends
**all** $a_i$ to $Y_i$. In homogeneous coordinates write
\[
                       Y_i=L(a_i)/M(a_i).
\]
Here $L,M$ are independent linear forms over the function
field. Thus $L(a_i)M(a_i)$ are squares. In particular the
degree-two form $LM$ has values of one square class on seven
or more constant slots.

For clarity the genus-one version of
[Orientation Search, Lemma 3](../generalization/ORIENTATION-SEARCH.md)
is as follows. The two roots of $LM$ are distinct maps $p,q$
to the line. If one moves, say $p$ has maximum degree $h>0$,
then the $n$ fibres of $p$ contain at least $(n-2)h$ distinct
points by Riemann–Hurwitz. Wherever $p$ meets one of the
$a_i$ simply, $q$ must meet the same $a_i$. Indeed the
projective local valuations are equal modulo two in all
slots and at least one slot is missed, so they are even.
This costs a coincidence of $p,q$. Counting twice gives
\[
                2(n-2)h\le nh+\deg p+\deg q\le(n+2)h,
\]
contradicting $n\ge7$. Therefore both roots are fixed, and
$Y_i=\lambda b_i$ for distinct nonzero constants $b_i$ and
a common nonconstant function $\lambda$. These maps can
coincide only at zero or infinity. This contradicts their
simultaneous finite nonzero values on $B$.

## 3. From arbitrary twists to a curve [proof-review, external input]

Let $\Gamma$ be the smooth compactification of the cover
$w_j^2=s^2+t_j$, with independent sign group
$V=(\mathbb Z/2)^4$. The disjoint simple branch pairs give
genus $1+2^3(4-2)=17$. The surface
$\Sigma=(\Gamma\times\Gamma)/V$ for the **diagonal** action
has a smooth projective model of general type. Indeed the only
stabilizers off the free locus are single sign changes at
pairs of branch points of the same colour. They give ordinary
double points. The quotient is étale in codimension one and
resolution of those points is crepant. Equivalently use
[Infinite Bases Prop. 4.1](Wall-Infinite-Bases.md). On the
unbranched affine open it records the two parameters $s_i,s_k$
and the four ratios $w_j(s_i)/w_j(s_k)$.

Take the normal closure $N$ of $K/F$. For each successful
generator choose $v_j\in K^\times$ and $c_j\in F^\times$ with
$s^2+t_j=c_j v_j^2$. For *every* two embeddings into $N$
we have an $N$-point of this surface, with ratios
$v_j^{(i)}/v_j^{(k)}$. No extension for the varying square
roots of the $c_j$ is needed. By non-density on general-type
varieties over number fields the images in the plane of
$(s_i,s_k)$ lie in a proper closed set after taking closure,
since the map to the plane is generically finite. This invokes
the [OpenAI manuscript](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)
with the [stated formal scope](https://github.com/openai/math/blob/main/lean/docs/383.md),
as in [Elliptic Multiples §4](Wall-Elliptic-Multiples.md).
No local Lean verification or audit of that external proof.

Use the open variety of tuples $(s_i)$ with $Y_i=s_i^2$
distinct and all shifts nonzero, adjoining the four ratios
for each $i$ relative to the first slot. This is finite over
the open of tuples. The closure there of the indicated
$N$-points has dimension at most one. On each irreducible
component any two coordinates $s_i,s_k$ are algebraically
dependent and the remaining coordinates are algebraic over
the $s_i$. A transcendence basis taken from the $s_i$ therefore
has size at most one. Every curve component has genus at least
two by §2 on its projective normalization. Faltings now gives
finiteness, adding back the finitely many singular points.
For the version with repeated conjugates, partition the
embeddings by equality of their squares and keep one per
class. The omitted coordinates have at most two choices each.

With the external **effective** truncated inequality, even the
finite set can in principle be computed. Apply it to the fixed
resolved surface with empty boundary, degree one over $N$,
error bundle the big canonical bundle and $\varepsilon=1/2$,
using the same height on both sides. Use the
[prescribed-constant version](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean).
Off a proper computable closed set a Weil height for $K_X$
is bounded below by a computable constant. For example choose
a nonzero section of a positive multiple by enumerating multiples
and computing their sections, and omit its zero locus. To see
effectivity, represent the bundle by a difference of two
very ample bundles $A,B$, with height $h_A-h_B$ from generating
sections. Multiply the sections of the corresponding power of
$B$ by the chosen section. Express the products in the sections
of the same power of $A$ (use sufficiently high further powers
for projective normality). The coefficient bounds give
$h_B\le h_A+O(1)$ there. Choose the prescribed constant
sufficiently negative to contradict this lower bound after
including the fixed discriminant. Add the omitted set to the
computed exception, eliminate to get the proper planar loci,
then repeat on the curves. This refinement is not needed for
the finiteness claim.

## 4. What survives with three shifts

With three shifts the count is only $R\ge H+4-4g(C)$.
The common diagonal divisor need no longer exhaust the pair
intersections. The [replay](scripts/WALL_four_fixed_shifts.py)
[exact] checks the determinant, cross ratio, projective square
identity and the different margins at three and four.

There is a weaker consequence for a **fixed triple** $T$ of
distinct nonzero algebraic shifts [proof-review, external
geometric Lang as stated in the
[formal scope](https://github.com/openai/math/blob/main/lean/docs/383.md)].
For that triple there is a bound $b(T)$ such that finiteness
holds in each fixed number field problem with more than $b(T)$
distinct squared conjugates. Indeed the pair surface in §3
still has general type, now with $g(\Gamma)=5$. The geometric
Lang statement confines its curves of genus at most one to a
proper closed subset on a smooth projective model. Hence only
finitely many such curves meet the unbranched open. Project
these to the plane of the two squared coordinates. Let $b(T)$
be one plus the sum of the degrees of the first projections
of all resulting curves dominant over the first line. On a
putative curve of genus at most one in the tuple space choose
a moving first squared coordinate. Each other squared
coordinate is one of these finitely many values above the
generic first coordinate, and they are pairwise distinct.
This proves the bound. Apply §3's two-coordinate argument to
finish. No explicit value for $b(T)$, or bound independent
of the triple, follows here. The four-shift proof avoids this
geometric Lang input altogether.
