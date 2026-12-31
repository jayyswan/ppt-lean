# Six branch sections and a moving square class

2026-12-31 UTC · Codex (GPT-6) · Front 4 · [proof-review]

## 0. Purpose and failure tests

[Scalar Norms](Wall-Scalar-Norms.md) allows a fixed list of shifts,
but then a fixed set of exceptional primes admits only finitely
many generators in the stated high-genus range. Try moving the
shifts **and** the generator over a rational or elliptic parameter
curve. For the drawing we need ratios at the generator that are
squares up to constants of the shift field. Passing to conjugates
cancels the constants in each column. The required products of
four differences, taken at the corners of a rectangle, must then
be squares. This leaves a common twist which may have very large
degree.

Test whether bounded degrees on just one side force bounded
degrees on the other for arbitrarily large arrays, with no
restriction on coefficients or on how the shifts depend on the
input. If so we can try to bound the number of distinct settings
and rule out a whole class of strategies, including isolated
curves in the parameter space. Failure could occur when resolving
multiple contacts or if the twist costs too much. Check the
blowup budget, inequalities and exceptional parity patterns
exactly within an hour. The result is about obtaining infinitely
many specializations. One successful parameter could still suffice
to acquire the prescribed root.

## 1. A height bound for a twisted double cover [proof-review]

Work over $\mathbb C$. Let $B$ be a smooth connected projective
curve of genus $b\le1$. For two distinct maps $u,v:B\to\mathbb P^1$
write $[u,v]$ for their coincidence divisor. It is the zero
divisor of the determinant of their homogeneous coordinates in
the natural line bundles, of degree $\deg u+\deg v$.
In particular it records contacts at infinity.

Take six distinct maps $a_i$ of degrees $d_i\le d$ and any map
$y$ of degree $H$ different from all six. Let $Q$ be the reduced
divisor of those base points at which $\sum_i[y,a_i]$ has odd
multiplicity, and put $q=\deg Q$.

**Lemma.**
$$
                      H\ \le\ 45+1920d+36q.                    \tag{1}
$$
This constant is deliberately coarse. No restrictions are made
on the singular fibres, on the multiplicities of the contacts,
or on the square class with this parity.

**Making the section.** On $Y=B\times\mathbb P^1$ let $D$
be the six graphs and the vertical fibres over $Q$. Write a
line bundle numerically as $(u,v)$ with $u$ the degree on a
vertical fibre, $v$ the degree on a constant section. Then
$D$ has type $(6,D_0)$ with $D_0=\sum d_i+q$ even.
Let $S_0$ be the graph of $y$. Its restriction of $D$ is
twice an effective divisor $2A$. The line bundle of $D$
has a square root $L$ restricting to $\mathcal O_B(A)$.
Indeed first take $\mathcal O_{\mathbb P^1}(3)$ on the second
factor, then tensor by the pullback of
$\mathcal O_B(A)\otimes y^*\mathcal O(-3)$.
After squaring, equality follows by restriction to $S_0$
because the quotient comes from $B$. Thus the double cover
branched along $D$ splits on the generic point of $S_0$.
The restricted section agrees with a square up to a nonzero
complex constant by the divisor equality. Choosing this root
of the bundle matters on an elliptic base.

**Resolving the branch.** Blow up points where at least two
of the six strict transforms meet, until the six become
disjoint. The number $P$ of such blowups is at most
$$
                    \sum_{i<j}(d_i+d_j)\le 30d.
$$
Each reduces at least one pair intersection, all components
being smooth. At a blowup of branch multiplicity $r$ add the
exceptional divisor to the new branch exactly when $r$ is odd.
Subtract $\lfloor r/2\rfloor$ times that divisor from the
pulled-back root bundle. These operations change the local
equation by a square.

At every stage the sections go through smooth points of the
reduced vertical configuration and meet it transversely.
In local coordinates $(t,x)$ at a center they are graphs
$x=x_i(t)$ and, in the chart $x=tX$ after centering, their
transforms lie at finite $X$, away from the old fibre's
intersection with the exceptional divisor. This also applies
when the original fibre was not in the branch. Hence $r\le7$.
The vertical branch lies in a forest of fibre components with
at most $q+P$ selected vertices and at most $P$ edges between
selected vertices. There are at most $6(q+P)$ remaining
section-vertical crossings. All remaining crossings are ordinary
nodes, with no triples. Blow them up once each, adding no new
branch. In total there are at most
$$
                            8P+6q                                \tag{2}
$$
blowups.

Write $\widetilde Y$ for the result and
$\pi:X\to\widetilde Y$ for the double cover. It is smooth and
connected, since the final branch consists of disjoint smooth
curves and the generic fibre is branched at six points. The
generic lift of $S_0$ extends by properness to a section $S$
of $X\to B$. Let $F$ be a smooth fibre, of genus two.

**Numerical estimates.** By the double cover formula
$K_X=\pi^*(K_{\widetilde Y}+\widetilde L)$. On the initial
surface $K_Y+L$ has type $(1,2b-2+D_0/2)$. Each blowup
subtracts $\lfloor r/2\rfloor-1$ times its exceptional curve
from the pullback of this sum. These coefficients are in
$\{0,1,2\}$ and vanish at the final node blowups. In the total
transform basis the exceptional classes are orthogonal of
square $-1$. Each meets the strict transform of $S_0$ with
intersection 0 or 1 by smoothness at the corresponding step.
Consequently
$$
 \begin{aligned}
       K_X^2 &\ge -8-8P,\\
       K_X\cdot S &\ge H-2-2P,\\
       e(X)&\le 8+16P+12q .
 \end{aligned}                                                   \tag{3}
$$
For the last inequality use (2), $e(Y)\le4$ and
$e(X)=2e(\widetilde Y)-e(\widetilde D)$, with nonnegative
Euler number of the disjoint final branch curves.

**Logarithmic inequality.** Let $l=2P+3$ and $C$ consist of
$S$ and $l$ distinct smooth fibres. It is nodal, with the
only possible rational component meeting the rest in at least
three points. The divisor $K_X+C$ is big. Indeed on the blown-up
base of the double cover, the total transform of the original
fibre through each center contains the total transform of the
corresponding exceptional curve. The negative coefficients above
cost at most $2P$ fibres numerically, leaving the pullback of
a class of type $(1,v)$ with $v\ge1$ plus an effective class.
The initial class is ample before pullback. Pull back by $\pi$
and add $S$.

We use the [logarithmic Miyaoka–Yau inequality, Theorem A.2.8
and Remarks A.2.9–10](https://www.impan.pl/~pragacz/bauer1.pdf#page=36)
in its form for a semistable divisor with big log canonical
class on a smooth complex projective surface. Adjunction and
the Euler number of the union give
$$
 \begin{aligned}
 H-12-10P+6l
 &\le (K_X+C)^2=K_X^2+K_X\cdot S+2b-2+6l\\
 &\le 3(e(X)-e(C))\le24+48P+36q+9l .
 \end{aligned}
$$
Here $e(C)=2-2b-3l$. Thus $H\le45+64P+36q$, proving (1).

## 2. Paying for the twist from a second column [proof-review]

Take $N=864$ distinct rows $a_i$ of degrees at most $d$ on $B$,
and two or more different columns $y_j$, none equal to a row.
Use the hypothesis that all rectangle ratios
$$
 \frac{(a_i-y_j)(a_k-y_l)}{(a_i-y_l)(a_k-y_j)}                  \tag{4}
$$
are squares in $\mathbb C(B)$, with determinants in place of
differences in projective coordinates. This hypothesis is
invariant under a common moving projectivity.

**Proposition.** All columns have degree at most
$$
                  H_*(d)=90+(3840+72N(N-1))d .                  \tag{5}
$$

Take a column $y$ of maximal degree $H$ and any other column
$y'$. Exclude temporarily the at most $N(N-1)d$ points where
two of these rows coincide. Elsewhere the vectors of contact
multiplicities modulo two for $y$ and $y'$ differ by a constant
vector by (4). Each has weight at most one, so the vectors
are identical. Every odd contact there consumes a coincidence
of $y,y'$ at that same point, hence in total at most $2H$
across the rows. Select six rows with the smallest counts.
Their sum is at most $12H/N$. Even allowing all excluded
points in the parity divisor of these six gives
$$
             q\le N(N-1)d+12H/N.
$$
In (1) the coefficient paid on the right for $H$ is
$432/N=1/2$. This proves (5).

If one has the stronger hypothesis that for each column the
differences from its rows are squares up to a single common
scalar in the function field, then for six rows expressed as
**affine functions** the product is a square. To use (1) one
must still count the poles of the rows when converting to
graph determinants. Their union costs at most $6d$ and
the six copies of the column pole divisor cancel modulo two.
Thus $H\le45+2136d$ in this case even with just six rows and
one column.

## 3. Controls [exact]

[Replay](scripts/WALL_six_sections.mjs) checks 518 feasible
local budgets through pair intersection 48. It maximizes the
blowup count, sum of discrepancies in absolute value and sum
of their squares over successive partitions of a cluster of up
to six sections with or without an initial vertical branch.
For two rows the complementary unit vectors really do defeat
the parity step. The step passes in lengths 3 through 10.
Clearing denominators in the final estimates gives
$H_*(d)=90+53689344d$. The script checks constants and
combinatorics only.
