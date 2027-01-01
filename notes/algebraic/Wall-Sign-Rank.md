# Full canonical rank with every column a helper

2026-12-31 UTC · Codex (GPT-6) · Front 4 · full $P$ · [proof-review]
with finite checks as marked

## 0. Target and test

To recover one prescribed root by the offset method one needs
a generator and enough square witnesses at its shifts. The
[31 December review](Wall-Review-2026-12-31.md) asks whether
varying all the shifts can put such witnesses in a **covering**
family of rational or elliptic curves. The remaining uniform
question [R0-C2](Wall-Joint-No-Rational-Columns.md) is generic
finiteness of the circuit map with no distinguished columns.
A proof excludes such covering families for all $n\ge6$, even
after retaining fewer column symmetries. A rank defect at our
chosen point would leave the question open.

Try a point where all squared coordinates are equal, with a
different negative sign in every column. Two tests can fail.
The complementary minors may all vanish, or the derivatives in
the column directions may be indistinguishable from the row
directions. Check the three small base cases by direct determinant
expansion and check the uniform construction at its lower
boundary, within an hour. No extension of a rank
table would settle the question.

**Theorem [proof-review, base checks in §5].** For $n\ge6$,
$m=n-2$, the alternating circuit forms give a generically
finite map for
$$
                    X_{n,m}/(N_h\rtimes S_m).
$$
In particular the quotient is of general type. This proves
(R0-C2) and the generic finiteness needed for (RU-C2) for any
number of distinguished columns. No restriction on a proper
subvariety of possible solutions follows.

## 1. Why these top forms suffice [proof-review]

Here is a direct extension proof to make the dependence on
[Canonical Forms §3](Wall-Canonical-Forms.md) explicit. It uses
only the sufficient direction and avoids discrepancies of
quotient singularities.

Take $n+m$ labelled points on the affine line, at coordinates
$Y_i$ and $-z_j$, modulo translation and common dilation.
Write $V$ for the vector space modulo translation and
$r=\dim V=n+m-1$. Over $\mathbb P(V)$ take the projective cover
$X$ with $w_{ij}^2=Y_i+z_j$, as in
[Joint Variety §1](Wall-Joint-Variety.md). It is generically
connected by independence modulo squares of the ratios of the
distinct edge linear forms to a fixed one, detected at their
own zeros. Off all edge hyperplanes the cover is étale.

Use a bipartite graph $G$ with $2r$ edges and even column
degrees, satisfying
$$
     e_G(W)\le 2|W|-3\qquad(2\le |W|<n+m).                     \tag{1}
$$
Contract a volume form of $V$ with the Euler field to obtain
$\Omega$. The rational form
$$
             \frac{\Omega}{\prod_{ij\in G}w_{ij}}
$$
is homogeneous of weight zero, with $w$ of weight $1/2$,
and horizontal, so defines a top form upstairs. Even column
degrees give invariance under column signs. The action on
$\Omega$ of a column permutation is its sign. Summing the
pullbacks over all permutations therefore gives the invariant
form
$$
  \frac{\Omega}{\prod_{ij}w_{ij}}P_G,\qquad
  P_G=\det M,\quad M_{a l}=\prod_{i\notin N_G(a)}w_{il}.       \tag{2}
$$
Here $a$ indexes graph columns, $l$ actual columns. This is the
circuit determinant of Canonical Forms §7. We will use only
forms whose determinants are nonzero at the point of the test.

For each summand the absolute square integral upstairs is
locally a finite multiple of a Euclidean integral downstairs
with one factor $|Y_i+z_j|^{-1}$ for each edge. Indeed, fix two
distinct point values at 0 and 1 using the two affine freedoms.
In this chart $\Omega$ is a constant volume form. The cover
degree accounts for the multiplicity off the branch locus.
It suffices to check local integrability around every
configuration in this compact projective base.

Group points coincident at the configuration into clusters.
Edges between clusters have bounded factors locally. In each
nonsingleton cluster choose a minimum spanning tree for the
nearby complex distances on the **complete** graph. Partition
by the finitely many trees and orderings of the lengths.
For a cluster of size $h$, its $h-1$ complex tree differences
are linear coordinates along with one translation if neither
fixed point is in the cluster. No cluster contains both fixed
points. If the lengths are $t_1\le\cdots\le t_{h-1}$, charge
each internal graph edge to the last tree edge on its tree
path. The distance between its endpoints is at least the
length charged, by minimality of the tree. Let $b_i$ count
these charges. The first $k$ tree edges form a forest. By (1)
on its nonsingleton components,
$$
               b_1+\cdots+b_k\le2k-1\qquad(k\ge1).
$$
All components are proper since the cluster is proper.
The radial integral is bounded by a constant times the
integral of $\prod t_i^{1-b_i}\,dt_i$ on the ordered simplex.
Integrating from the smallest upward converges by the strict
inequalities $\sum_{i\le k}b_i<2k$. This proves local
integrability and hence finite total mass.

The invariant sum has finite mass too. On the dense open of
free effective action away from branching it descends, with
mass divided by the degree. Pull this descended form to any
smooth projective model of the quotient. On the common open
the integral is unchanged. A polar divisor would give infinite
mass already near a general smooth point of that divisor,
since $\int_0^\epsilon t^{-1}\,dt$ diverges. Thus the descended
rational top form is holomorphic. This argument is specific
to ordinary top forms. It makes no claim on pluriforms.

## 2. The differential at a sign matrix [proof-review]

Label $m$ of the rows by the columns. Call these rows marked
and leave two rows unmarked. At the point
$$
 Y_i=1,\quad z_l=0,\qquad
 w_{il}=\begin{cases}-1&i=l\text{ marked},\\1&\text{otherwise},\end{cases}
$$
the cone is smooth modulo translation, and the matrix in (2)
has entries $+1$ for a marked neighbour of graph column $a$,
$-1$ otherwise. The actual columns are distinct even up to
sign. We can test ratios upstairs regardless of stabilizers.

Suppose one graph column $L$ has degree 6 and all the others
degree 4. Assume $M$ invertible and set
$$
        \lambda_l=M_{Ll}(M^{-1})_{lL},\qquad\sum_l\lambda_l=1 .
$$
In the coordinates $(Y_i,z_l)$ twice the logarithmic gradient
of $P_G$ is
$$
             \big((m-\deg_G i)_i,\ (n-4-2\lambda_l)_l\big).    \tag{3}
$$
Indeed $2\,dw_{il}/w_{il}=dY_i+dz_l$ here. Each term uses
exactly $m-\deg_G i$ entries of row $i$. In column $l$ each
entry of $M$ has twice logarithmic derivative $n-4$ except
for row $L$ where it is $n-6$. Cofactor expansion proves (3).

In differences of (3) each of the two blocks sums to zero.
The two zero-sum spaces together have dimension $n+m-2$,
the dimension of $X$. If the differences span them, the map
by (2) has full projective rank, hence is generically finite
in characteristic zero. Since the ratios descend, the same
holds on the quotient. A generically finite subsystem of
the canonical system makes the canonical divisor big.

## 3. A graph with one freely placed hub [proof-review]

Let $m\ge7$, $N=m+1$. Use $N$ ordinary rows labelled cyclically
modulo $N$, and one more row $p$, the hub. Take the $N$
translates $T_i$ of one triple as follows.

| $N$ | triple | two disjoint translates |
| --- | --- | --- |
| $\ge8$ | $\{0,1,3\}$ | $T_0,T_4$ |

Make one graph column $L$ from the union of these two triples,
with no hub. For every other triple make a graph column from
that triple and $p$. There are $m$ columns, $m-1$ of degree
4 and one of degree 6. The ordinary row degrees are all 3 and
the hub degree is $m-1$. The edge count is $2r$.

**Sparsity.** The triple incidence graph before merging is
connected and 3-regular on both sides. A proper nonempty set
of $t$ ordinary rows meets at least $t+1$ triples by incidence
counting, since equality at $t$ would split off a component.
Likewise at most $t-1$ triples can be contained in it.

For a set of rows bound the excess of induced edges over twice
the number of selected columns by adding the positive parts
of (selected neighbours minus two) over *all* columns. Row
sets of size zero or one satisfy (1) immediately for vertex
sets of size at least two.

* Without the hub, for $2\le t<N$ selected rows, the ordinary
  columns contribute at most $t-1$ and $L$ at most $t-2$.
  For $t=N$ there are only $N-2$ ordinary columns, again enough.
* With the hub and $1\le t<N$ ordinary rows the excess is at
  most $3t$ minus the number of ordinary columns meeting those
  rows, minus $\min(2,|L\cap S|)$ where $S$ is the ordinary row
  set. This last subtraction is at least the number of merged
  triples meeting $S$. The bound is therefore $3t-(t+1)=2t-1$,
  as required for $t+1$ rows.
* With all rows selected, a proper set omits at least one
  column, losing at least two units of excess from the full
  graph.

Thus (1) holds. These are circuits of the required kind.

**Invertibility before marking.** Let $T$ be the square
incidence matrix of the original triples, triples indexing
rows. This circulant is invertible. The polynomial
$1+x+x^3$ has no
root on the unit circle. Three unit vectors summing to zero
would be equally spaced, making $x$ a primitive cube root and
$x^3=1$, impossible. Let $B$ be the $m\times N$ incidence matrix
obtained by adding the two disjoint rows and replacing them by
their sum. Its rows are independent. Each column sum is 3.

## 4. Spanning both directions [proof-review]

**Hub unmarked.** The full matrix of choices of ordinary
marked rows is $2B-\mathbf1_m\mathbf1_N^t$. It has rank $m$
since it equals
$$
        (2I_m-\tfrac13\mathbf1_m\mathbf1_m^t)B ,
$$
and $m\ge7$.

Select $m$ independent columns, omitting one ordinary row.
Label them by the $m$ marked rows in any order. The resulting
$M$ is invertible and $\lambda$ is nonconstant. In fact, if
$\lambda$ were constant then the column $M^{-1}e_L$ would
equal the transpose of row $L$ divided by $m$, so row $L$
would be orthogonal to every other row. For odd $m$ this is
impossible for sign vectors. For even $m\ge8$, before deleting
one coordinate, the Hamming distances of the other rows from
$L$ are $9-2|T_i\cap L|$. The intersection counts sum to 12,
as each of the six rows of $L$ occurs twice outside the merged
triples. The odd number $m-1\ge7$ does not divide 12, so two
distances differ by at least two. Deleting one coordinate
cannot make all distances equal to $m/2$.

Permuting the assignment of the marked rows permutes the
$\lambda_l$ arbitrarily and leaves the row degrees unchanged.
Differences of permutations of a nonconstant vector span the
zero-sum space, by swapping two unequal entries and subtracting
and permuting the resulting pair difference. This gives all
column directions alone in (3).

**Hub marked.** The hub column of the sign matrix is the vector
$u$ with entry $-1$ at $L$ and $+1$ elsewhere. The matrix
$$
                  [\,u\mid 2B-\mathbf1_m\mathbf1_N^t\,]
$$
has full rank for $m\ge7$ by the preceding argument. Extend
the nonzero column $u$ to a basis using $m-1$ ordinary columns.
Thus an invertible evaluation is available with the hub at
any marked row. The unmarked construction works at either
unmarked row. The graph degrees are 3 at every other row and
$m-1\ne3$ at the hub. Comparing the choices of hub now gives
all row differences after subtracting the already available
column directions. This proves the required rank.

The failure of this evaluation at $m=6$ is real. It is why the
small direct check includes $n=8$.

## 5. Small bases and checks [exact mod p]

[Replay](scripts/WALL_sign_rank.mjs) checks the small bases
independently of the earlier graph search. The primes are
10007 and 20011, checked by trial division. For $m=4$ the
ordinary columns omit disjoint pairs of the six rows and $L$
contains every row. For $m=5,6$ use consecutive cyclic triples
on $m+1$ letters, merging starts 0 and 3. In each case the
script verifies (1) by exhausting row subsets and maximizing
the excess over column subsets. It uses relabellings of this
single graph, all at the same point per test.

At each prime the script picks $Y,z$ with all $Y_i+z_l$
nonzero squares and chooses signs of the square roots. With
$z_0$ held fixed, expand every determinant permutation and
differentiate each term directly. A factor $w_{il}$ contributes
$(dY_i+dz_l)/w_{il}^2$ to twice its logarithmic derivative.
Keep only forms nonzero at the point. These are the ranks of
their gradients on the cone.

| $n$ | point | rank at 10007 | rank at 20011 | required |
| --- | --- | --- | --- | --- |
| 6 | varying squares | 9 | 9 | 9 |
| 7 | varying squares | 11 | 11 | 11 |
| 8 | varying squares | 13 | 13 | 13 |
| 9 | sign matrix of §2 | 15 | 15 | 15 |

The first three rows complete the proof. Each point lifts
by lifting $Y,z$ arbitrarily to integers and the nonzero
square roots by Hensel. A unit minor remains nonzero. Thus the
rank holds in characteristic zero. The vector of form values
is in the image of the differential by homogeneity in the
$w$'s, with nonzero common degree. Passing to ratios costs
exactly one rank. The last row checks the uniform argument.
As a negative control the unmarked hub at $m=6$ gives zero
column sums for every choice of marked ordinary rows.

## 6. Scope [proof-review]

Every subgroup of the column signs and permutations inherits
the same full rank by the same invariant forms. This includes
the groups with one, two or three rational columns, so the
specific order-of-vanishing requests in
[C2 Induction §6](Wall-C2-Induction.md) and
[No Rational Columns §3](Wall-Joint-No-Rational-Columns.md)
can be set aside. No assertion about those orders is needed.

General type excludes covering families of rational or elliptic
curves by the argument of [Joint Variety §5](Wall-Joint-Variety.md).
In particular the claim in [Review §3](Wall-Review-2026-12-31.md)
about *every* family must be restricted to covering families of
the indicated kinds. Lower-dimensional images and individual
points remain possible. This proof uses exactly $m=n-2$.
For a different number of columns one cannot simply forget
arbitrary columns through a permutation quotient. It also
does not treat a further quotient by row signs. There is no
conclusion here on existence for a prescribed field or on
real closedness of $P_{\rm Alg},M,M_8$.
