# Repeated length marks at a Legendre critical shear

2026-12-27 UTC · Codex · Full $P$ · [proof-review] with exact local checks

## Results

**One fixed curve for each odd degree $d\ge5$.** Choose the rational
settings in §1 once. Repeatedly mark a length on
$Y=(d-1)X^{d/(d-1)}/d$ and read the width. The $k$th width has
degree $d^k$ over $\mathbb Q$. Its splitting field has an independent
$A_d$ at every vertex of the inverse tree, in the precise layerwise
sense of §2. The curve uses the zero of $P'_{d-1}$ at the origin.

**Sharp cost of this reading.** In $r\ge1$ rounds of parallel
polynomial solving the minimum possible maximum equation degree is
\[
                           d^{\lceil k/r\rceil}.                    \tag{A}
\]
This holds with arbitrary solvable steps free, even with complex
auxiliaries. In the real model it still holds if we also give away
*every equation of any degree with at most $(d-3)/2$ nonreal pairs*
over the field at that step. One more pair suffices at each mark.
The number of auxiliaries and the number of free steps are unbounded.
More generally §4.4 determines the least pair budget for a real
root of **every** irreducible polynomial with natural $A_e$ or
$S_e$ group, $e\ge5$, and gives a finite subgroup test for any
real algebraic target.

**The original nonzero shear.** The degree-920 example of
[Power inversion §3](POWER-INVERSION.md) needs exactly degree 460
in one round over $\mathbb Q$, or degree 46 in two. Its entire
normal closure group is given in §3. One fixed update of the length
gives widths of degree $20\cdot46^k$ for every $k\ge1$. The optimal
round costs come from grouping the list $10,46,\ldots,46$ into
consecutive chunks and multiplying inside each chunk. With the shear
given, (A) holds with $d=46$, even with 21 nonreal pairs free.

**The next shears.** §5 gives a barrier in the opposite direction.
Even pooling all these particular trees, including their splitting
fields with real outputs, cannot supply a nonzero critical point for
$n=23$ or 24. This survives further adaptive operations specified
there. Arbitrary specializations of the length are outside that
negative result.

The drawings use the full $P$ and give elements of $P_{\rm Alg}$
for the rational settings. The cost model compares algebraic
equations. It does not price other PowerPoint primitives. In
particular these results give neither a separation from $M$ or
$M_8$ nor closure of general degree $d$.

## Test before computation

Can the inverse in [Power inversion §2](POWER-INVERSION.md) be
compressed by doing many small algebraic equations in parallel?
Measure the cost of a round by the largest degree of its equations,
with field operations free. Test the actual degree-920 width first,
then arbitrary depths of the **same** inverse operation. A bound on
the number of rounds would concern this algebraic comparison only.

Put $y=c^2$, $u=cT$, $R_y(u)=F_c(u/c)$ at $n=22$. The simultaneous
change $(c,T)\mapsto(-c,-T)$ leaves this expression invariant.
This gives a candidate cost 460 for one round. To force it, seek
independent symmetric groups on the ten sets of 46 solutions.
Check the shear group and look for a place where exactly one
critical value meets the target to odd order. Coincident critical
values or locked signs could defeat this argument.

For iteration test whether distinct shear squares keep their
critical orbits apart. A private branch value at every depth would
give a separate 22-cycle at the bottom of the tree. Try to realize
this over the rationals by congruences, keeping a large prime cycle
on a residue class with a fixed letter. A collision, a missing real
branch, or failure of the local groups to be primitive would break
that construction. Test the lower bound against *arbitrary* auxiliary
equations, including ones outside the constructed splitting field.
Finally test whether the shear input itself can be prepared by
these inverse operations using smaller indices.

**Second test.** At $c=0$, pass from the slope $T$ to
$w=\sqrt{1+T^2}$, retaining $w\ge1$. For $n=2m$ this should give
degree $d=2m+1$ with a 3-cycle at 0 and $m$-cycles at $\pm1$.
Try to keep those cycles in every vertex stabilizer by making
two simple local inverse branches return to their residue classes
modulo prime squares. Use a third prime in the denominator to
force a single cycle of length $d^k$. Check for composite $d$,
collision of critical values, and loss of degree at the box.
If this works it removes all shear preparation for unbounded
branching. It does not construct a nonzero critical shear.

**Tower tests.** Count nonreal pairs in an auxiliary equation over
the current real field, without bounding its degree. In a putative
first reduction of the target action, can an involution with few
transpositions lift complex conjugation on the target? A cheaper
lift would defeat the proposed bound. In the reverse direction
test the first two nonzero shear squares beyond the decic guarantee.
If their groups contain $A_{11}$, try to rule out obtaining them
from the fixed towers above even with arbitrary solvable and
degree-ten steps. If the groups are small, look for a direct
construction instead.

**Independent output test.** At $d=11$, two marks, eliminate the
parameter of (1) and check the characteristic polynomial of the
second width at two primes. Any degree drop or repeated point at
every prime would prompt a recheck of the width argument. Require
irreducible reductions as a separate witness for this path.

## 1. Unbounded degree with rational settings [proof-review]

Let $n=2m$, $m\ge2$, $d=2m+1$. In the notation of
[Power inversion §1](POWER-INVERSION.md) the shear $c=0$ works by
parity. Put $X=T^{2m}$ and **keep the square root**
$w=\sqrt{1+T^2}$. Define
\[
 g(w)=\int_0^w z^2(z^2-1)^{m-1}\,dz
 =\sum_{j=0}^{m-1}(-1)^{m-1-j}{m-1\choose j}
                  \frac{w^{2j+3}}{2j+3}.
\]
On $Y=n X^{1+1/n}/(n+1)$ the length from the origin is
\[
 n\int_0^T t^{2m-1}\sqrt{1+t^2}\,dt=n(g(w)-g(1)).
\]
Thus any $g(w)=a$ with $w\ge1$, $a\in P$, is invertible in $P$.
The actual support is $3,5,\ldots,d$ and the constant when $a\ne0$.
On $[1,\infty)$ the map is strictly increasing to infinity.
The mirror argument gives $w\le-1$. For odd $m$ the polynomial
is strictly increasing on the whole line. No claim here supplies
an arbitrary root in $(-1,1)$.

Choose rationals $1<h<2$ and $0\le b<1/4$ as below. Put
$f=g+b$ and $w_0=h$. For each mark start again at the origin.
\[
 L_j=n(w_{j-1}-b-g(1)),\qquad
 W_j=\operatorname{box\_xmax}(\text{marked arc}),\qquad
 w_j=\sqrt{1+W_j^{1/m}}.                                          \tag{1}
\]
Then $f(w_j)=w_{j-1}$ and $W_j=(w_j^2-1)^m$. Since
$0<|g(1)|\le1/3$, the length is positive, $w_j>1$, and each such
fibre has just one real point. Indeed the only finite critical
values of $g$ are $0,\pm g(1)$, all below the target. This uses
`power_law`, affine scaling, `arc_of_length`, `box_xmax` and positive
roots as in [Power inversion §2](POWER-INVERSION.md). The graph in
$X$ is regular even at zero. No graph of $g$ is assumed.

### 1.1 Three local conditions that persist forever

Take a prime $q>d$ with $v_q(h)=-1$, $v_q(b)\ge0$. At two different
primes $p>d$, distinct from $q$, use respectively $a=0$ and $a=1$.
Require $p$-integral data with
\[
 g'(h)\not\equiv0\pmod p,\qquad
 f(h)\equiv h\pmod {p^2},\qquad
 h-b-g(a)\equiv p\pmod {p^2}.                                    \tag{2}
\]

These are effective choices for every $m$. The critical point $a$
has multiplicity $e=3$ or $m$ in $g(Z)-g(a)$. All remaining roots
are simple since the critical values are distinct. There is at least
one remaining root. After removing $(Z-a)^e$ and clearing
denominators, the remaining polynomial has a root modulo infinitely
many primes. Indeed for a nonconstant integer polynomial $R$ with
$R(z)=C\ne0$, $R(z+CMt)/C$ is integral and $1\bmod M$. For large
integer $t$ its absolute value exceeds one. Take $M$ divisible by
all primes to avoid. Here also avoid primes of bad reduction.
In fact for $p>d$ the critical values remain distinct since
$g(1)=(-1)^{m-1}2^{m-1}(m-1)!/d!!$ by integration by parts.
At a simple residual root lift $h$ so that $g(h)=g(a)+p\bmod p^2$.
Set $b=h-g(h)\bmod p^2$.

Combine both pairs by CRT. With $M$ the product of the two prime
squares one may use denominator $4M+1$ for $b$, taking the least
nonnegative numerator in its class. Use denominator $q(4M+1)$
for $h-1$, adding $M$ to its least nonnegative numerator if divisible
by $q$. This meets the real bounds and the condition at $q$.

Over $\mathbb Q_p$ a simple inverse branch of $f$ sends the entire
disc $h+p^2\mathbb Z_p$ back to itself by Hensel lifting. At **any**
depth take a parent $x$ on that branch. Among its children, exactly
$e$ reduce to $a$ and they form a single inertia cycle. Indeed
$g(Z)-g(a)=(Z-a)^e U(Z)$ with $U(a)$ a unit, so those roots have
$v_p(Z-a)=1/e$ by (2). They therefore have degree at least $e$ over
the maximal unramified extension. The other roots are simple modulo
$p$ and unramified. Inertia is cyclic on this set since $p>d$
([Stacks, Galois extensions and ramification](https://stacks.math.columbia.edu/tag/09E3)).
This is an element fixing the parent. It need not fix other parents.

At $q$ every vertex at depth $j$ has valuation $-1/d^j$ by leading
term domination. Thus $f^{\circ j}(Z)-h$ is irreducible even over the
maximal unramified extension, by its degree. Its splitting group
embeds into the tree group, whose order has no prime factor above
$d$. Tame inertia therefore supplies a single $d^j$-cycle.

The stabilizer of each parent consequently acts transitively on its
children. It contains both a 3-cycle and an $m$-cycle by conjugating
the two local branches to that parent. The action is primitive.
In a nontrivial block system, a single $m$-cycle moving blocks would
have support a union of blocks, impossible since $\gcd(m,d)=1$.
Inside one block it would require size at least $m>d/3$, impossible
for a proper divisor of the odd $d$. For $d\ge7$ Jordan's theorem
gives $A_d$ ([Jones, Thm 1.1](https://arxiv.org/pdf/1209.5169#page=1)).
For $d=5$ use the transposition at $m=2$. Its conjugates give a
connected graph by primitivity, hence generate $S_5$. In fact the
stabilizer action is $S_d$ in all cases. For even $m$ the $m$-cycle
is odd. For odd $m$ conjugation at a real parent has $m$ pairs.

## 2. Independence inside the tree [proof-review]

Use the usual tree of successive preimages
([Jones, arboreal survey](https://arxiv.org/abs/1402.6018)).
Here is the exact property needed. At each truncation of the tree
the kernel of forgetting the last row contains the **direct product**
of the alternating groups on the children of all last parents.
Call this property (I). It does not require independent signs.

### 2.1 Why a single long cycle separates all the factors

At depth $j$ let $N$ be that kernel in the Galois action through
depth $j$. Its projection at a parent is normal in the stabilizer
action $S_d$. A $d^j$-cycle from §1.1 raised to $d^{j-1}$ acts by
a $d$-cycle at every parent. The projection therefore contains $A_d$.
The commutator subgroup $N'$ is a subgroup of the product of the
$A_d$ projecting onto each.

Such a subgroup is the product of diagonals on classes of factors,
with automorphisms allowed in the identifications. Indeed add one
coordinate at a time. The kernel of dropping it is either the
whole simple factor or trivial by normality of its image there.
In the latter case a surjection from the previous product to a
simple group factors through one coordinate since the images are
commuting normal subgroups. Thus the classes are intrinsic, detected
by which two-coordinate projections are graphs of isomorphisms.
The whole tree action preserves this equivalence on parents.

Inductively assume (I) one level up. Any identification of two
different parents forces an identification of siblings. If they
are in different families, move one with its local alternating
group while fixing the other. Two identified siblings force all
siblings there to be identified by double transitivity, and this
holds at every such family by transitivity.

This is impossible. Identify the child sets of one such family so
the simple diagonal acts identically in each. This relabeling is
possible because $\operatorname{Aut}(A_d)=S_d$ for our $d$
([Wilson, chapter 1 for $d\ge7$](https://webspace.maths.qmul.ac.uk/r.a.wilson/FSG/notes1.pdf)).
For $d=5$ the five Sylow 2-subgroups consist of the identity and
the three double transpositions fixing a specified letter.
Automorphisms permute these five subgroups, and this determines
the automorphism because the conjugation action on them is faithful.
Any group element preserving the family must then use the same
permutation on each child set while permuting the parents. Indeed
it normalizes the projected diagonal, and the centralizer of
$A_d$ in $S_d$ is trivial. Raise the long cycle to $d^{j-2}$
for $j\ge2$. It rotates the $d$ parents and is a single $d^2$-cycle
on their children. Its $d$th power would act on each child set
by $\sigma^d$ for some $\sigma\in S_d$. A $d$th power cannot be a
$d$-cycle, since its root would commute with that cycle and thus
be a power of it. This proves (I), starting with §1.1 at $j=1$.

For odd $m$ the order at depth $k$ is exactly
$2|A_d|^{1+d+\cdots+d^{k-1}}$. The discriminant of $f(Z)-x$ up
to squares is constant since all finite critical multiplicities
in $f'$ are even. It is negative at a real parent. The first
splitting field therefore already contains a square root of that
constant, making all later kernels even coordinatewise.

### 2.2 The width keeps the entire field

On each set of siblings the relation of having the same value of
$(w^2-1)^m$ is invariant under $A_d$. It cannot identify all $d$
points because this polynomial has degree $d-1$. Hence it is
equality by double transitivity. A collision across parents
would allow one point to move while fixing the other by (I), again
impossible. Thus
\[
         \mathbb Q(W_k)=\mathbb Q(w_k),\qquad
         [\mathbb Q(W_k):\mathbb Q]=d^k.                           \tag{3}
\]
In particular the actual reading has the same normal closure as
the terminal parameter. The successive extensions along this
real path have one real embedding over the preceding real input.

## 3. The nonzero shear and the original width [proof-review, exact mod p]

Take $n=22$, $N=46$, $c$ the largest positive critical shear, $y=c^2$.
Write $H(y)$ for the monic normalization of $P'_{22}(c)/c$,
$Q_c(T)=1+2cT+T^2$ and $F_c=Q_c^3 B_c^2$ with $B_c$ from
[Power inversion (7)](POWER-INVERSION.md). Put
\[
 g_y(X)=F_c\left(\frac{X}{17c}\right),\qquad
 f_y(X)=1+\frac{47}{48}(g_y(X)-1).                               \tag{4}
\]
These polynomials descend to $\mathbb Q(y)$ by the simultaneous
sign change. Start with $x_0=1$. The exact recipe for mark $j$ is
\[
 \begin{aligned}
 h_j&=1+\tfrac{48}{47}(x_{j-1}-1),&
 D&=(1+c)/\sqrt{1-c^2},\\
 L_j&=22D(\sqrt{h_j}-B_c(0)),&
 x_j&=17c\left(\frac{W_j}{1+c}\right)^{1/22}.
 \end{aligned}                                                     \tag{5}
\]
Use the **same** scaled graph and horizontal width $W_j$ as in
[Power inversion (8)](POWER-INVERSION.md). Thus
$f_y(x_j)=x_{j-1}$, $W_j=(1+c)(x_j/(17c))^{22}$ and the first
mark is unchanged. The actual powered endpoint equation
$F_c(T)-h_j$ has support $0,22,23,\ldots,46$ by the prior
two-prime support check and $h_j\ge1>|B_c(0)|^2$. Every positive
conjugate shear exceeds $1/10$ by the Sturm check below. Thus
$1/(17c)<1$ and
$|Q_c(T)^{3/2}B_c(T)|\le 2/22+2/22<1$ there by integrating
$T^{21}\sqrt{Q_c(T)}$ from zero and using the bound in the prior
§3. Hence $x_j>1$ by induction. For $h_j\ge1$ the real primitive
decreases to $B_c(0)$ then increases to infinity, with both ends
at positive infinity. There are exactly two real roots and 22
nonreal pairs.

### 3.1 The whole group at the first mark

[Exact checks](scripts/legendre_trees.py) give the following
squarefree factor degrees.

| prime | $H(y)$ | $H(c^2)$ |
|---:|---|---|
| 83 | 1,1,1,7 | 1,1,1,1,2,7,7 |
| 97 | 1,2,7 | 2,4,14 |
| 139 | 10 | 20 |

The 10-cycle and the 7-cycle force primitivity on the squares.
The seventh power at 97 supplies a transposition, so the group is
$S_{10}$. At 83 the seventh power flips exactly one pair of signs.
Conjugating gives all flips. The shear splitting field $K$ thus
has group $C_2^{10}\rtimes S_{10}$.

Put $a(y)=B_c(0)^2\bmod H(y)$. At $p=3847$, $H(c^2)$ is squarefree
and $\gcd(H,a-1)=y-385$ modulo $p$. The numerator of
$\operatorname{Res}(H,a-1)$ in lowest terms is $1198p\bmod p^2$,
the denominator $1034\bmod p$. Thus at a place of $K$ exactly one
of the ten $a(y)-1$ has valuation one and all the others are units.
The extension $K$ is unramified there. The identities for $B_c$
and $F'_c=2T^{21}Q_c^2B_c$ hold modulo $p$, the leading coefficients
are units, and the only possible multiple point above 1 is $T=0$
at this one $y$. There its multiplicity is exactly 22 since
$B_c(0)^2=1\bmod p$. As in §1.1, inertia acts by one 22-cycle
there and trivially on all other fibres.

Over $\mathbb Q(c)$ the group on this fibre is $S_{46}$ by the
squarefree patterns $46$ and $17,29$ at $(p,c)=(227,151),(281,153)$
in [Power inversion §3](POWER-INVERSION.md). Over $K$ the image
is normal and contains the odd 22-cycle, hence is still $S_{46}$.
Its conjugates within the group over $K$ therefore generate an
entire $S_{46}$ supported just there. Conjugate over $\mathbb Q$
to get all ten. On the tree with root children $y$ and next row
$x_1$ this gives $S_{46}^{10}\rtimes S_{10}$. Including the signs
of the shears gives exactly
\[
                   (S_{46}\times C_2)^{10}\rtimes S_{10}.          \tag{6}
\]
Indeed the combined action embeds in this group by (4) and has
its order. The width generates $\mathbb Q(c,x_1)$ by the prior
§3 or §3.3 below, so (6) is its normal closure group.

### 3.2 Keeping independence at every depth

Work on the ten trees of (4) over $K$, counting the $x$ rows from
1. The local tests below use elements of the absolute group fixing
the particular $c$ when necessary. To avoid any issue about changing
the constant field, first prove (I) over $\mathbb Q$ on the tree
with an initial row of ten $y$'s. The result over $K$ for the $x$
rows follows by taking commutators in kernels fixing $y$ since
the remaining sign group is abelian.

* **47.** The shear polynomial is squarefree, the shears are units,
  and the first row is unramified by the derivative test and
  $\operatorname{Res}(H,a-1)\ne0\bmod47$. Also
  $\operatorname{Res}_c(H(c^2),F_c(1/(17c))-1)=6\bmod47$,
  evaluating the second argument in the shear algebra. Thus every
  first child differs from 1 by a unit. Inverting (4), a descendant
  $l\ge1$ levels below it has valuation
  $-(1+46+\cdots+46^{l-1})/46^l$. Indeed $g_y$ is integral with
  unit leading coefficient, and the target on the right of (5)
  first has valuation $-1$, then the preceding valuation minus one.
  Each denominator is exact. As in §1.1, one generator of tame
  inertia is simultaneously a $46^l$-cycle under **each** first
  child. Here 47 exceeds every branching degree.
* **53.** At $c=28\bmod53$, $F_c(T)-1$ has squarefree pattern
  $1,8,37$, with $T=52$ giving $17cT=1\bmod53$. The simple inverse
  branch returns to $1\bmod53$ at every depth. Frobenius at that
  parent supplies a 37-cycle after powering. Only the chosen path
  and its child polynomial have to be unramified. Together with
  transitivity from 47 and §3.1, this gives $S_{46}$ in every
  stabilizer by the long-prime argument and the odd 46-cycle.
* **67.** At $c=39\bmod67$ the first pattern is $1,1,2,19,23$.
  The two simple fixed parents have $(T,x)=(49,59),(8,11)$
  modulo 67. On their respective children the patterns are
  $1,5,6,34$ and $1,1,2,5,8,13,16$. A single Frobenius lift
  fixes both parents and has **opposite signs** on their children.
  All of these patterns are squarefree.

In detail, the local Frobenius lifts at 53 and 67 may be taken
in the absolute decomposition group. The chosen $c$ is in
$\mathbb Q_p$ by the simple shear root, as are the indicated
parents by Hensel lifting. No splitting hypothesis is placed on
the other conjugates.

Now apply the diagonal argument of §2.1 at $x$-depth $j\ge2$.
Inertia at 47 raised to $46^{j-2}$ lies in the last kernel and
projects to a 46-cycle everywhere. At $j=2$ a diagonal across
siblings would force equal signs in the two child sets at 67,
contradicting the check. At $j\ge3$ inertia raised to $46^{j-3}$
gives the forbidden $46^2$-cycle on grandchildren. Thus (I) holds.
This avoids any assumption on distinctness of forward critical
orbits or the existence of new prime divisors at every depth.

### 3.3 The two degrees

The terminal $x_j$ distinguishes its $10\cdot46^j$ paths.
Siblings are distinct, and across different parents an independent
$A_{46}$ moves one while fixing the other. Hence it generates the
entire path field including $y$. For widths keep both signs of
every shear. The independent alternating groups are still available
over $K$. For a given sign and parent, the degree-22 width function
separates siblings by the same argument as §2.2. Different parents
cannot coincide even with opposite sign choices. For opposite
signs at one parent, equality at different children fails by
moving one child and fixing the other. At the same child it fails
since $1+c\ne1-c$ and $x_j\ne0$ (by the first fibre and the
valuations at 47). Thus
\[
  \mathbb Q(W_j)=\mathbb Q(c,x_j),\qquad
  [\mathbb Q(W_j):\mathbb Q]=20\cdot46^j.                          \tag{7}
\]
All signed paths are conjugate by (6) and the transitivity over $K$.

## 4. What it costs to replace the marks by equations [proof-review]

A round chooses finitely many nonzero polynomials over the field
available **before** the round. Their roots can be adjoined in
parallel. Charge the largest individual degree, with field operations
free. Free solvable steps can be interleaved arbitrarily. We use the
normal closure definition of a solvable step. In the real model all
fields along the chosen path are real and we take real roots. We
allow a further free operation in §4.3. The arguments apply to
every finite computation.

### 4.1 Two group facts for parallel equations

Let $J$ be a group acting faithfully on a finite rooted tree with
property (I), all branching degrees at least five and constant
within each row. It is transitive at each level by induction.
At each nonempty truncation, every nontrivial normal subgroup of
the image contains the product $B$ of alternating groups in the
last row. Indeed $B$ is normal, its simple factors are permuted
transitively, and its centralizer is trivial. An element centralizing
it fixes every last parent and centralizes each natural alternating
group. Intersect with $B$ and use commutators. In particular two
nontrivial normal subgroups cannot commute.

If such a truncation is a quotient of a subgroup of a finite product
of groups, it is a quotient of a subgroup of **one** factor. Split
the product in two. The kernels of the two projections commute, so
one is killed by the quotient. Iterate. This is why extra auxiliary
fields outside the target splitting field do not invalidate the bound.

For an odd prime $p$, an elementary abelian $p$-group of rank $s$
which is a section of $S_D$ satisfies $ps\le D$. Here is a proof
including the quotient issue. Take a Sylow $p$-subgroup of the
preimage, still surjecting onto the section. We show every
$p$-subgroup $U\le S_D$ needs at most $\lfloor D/p\rfloor$
generators. A Sylow group lies in $C_p^a\rtimes S_a$ on disjoint
$p$-blocks for $a=\lfloor D/p\rfloor$, by the valuation of $D!$.
After conjugation let $V=U\cap\mathbb F_p^a$, and let $R$ be the
image on blocks, moving $t$ of them in total. Inductively $R$
needs at most $t/p$ generators. Some $\sigma\in R$ moves at least
$(1-1/p)t$ blocks by averaging, since every nontrivial orbit has
size at least $p$. As a module under $\sigma$, $V$ is generated
by at most
\[
 \dim V/(\sigma-1)V=\dim V^\sigma
 \le \#\text{cycles of }\sigma\le a-(1-1/p)^2 t
\]
vectors. Indeed $\sigma-1$ is nilpotent, so lifts of quotient
generators suffice. Together with lifts of generators of $R$ they
generate $U$, and $(1-1/p)^2\ge1/p$. The base $D<p$ is immediate.

For any of our truncations with $L$ leaves, choose an odd prime
dividing the last branching degree $e$ (including 5 for $e=10$
and 23 for $e=46$). Disjoint $p$-cycles inside $B$ give rank
$L/p$. Hence if that image is a quotient of a subgroup of a
product of symmetric groups of degrees at most $D$, then
\[
                                  D\ge L.                        \tag{8}
\]

### 4.2 Counting rounds without assuming the auxiliaries are normal

At the start take the whole tree. Maintain a vertex on the chosen
path such that the absolute group of the current field **also fixing
this vertex** acts on its remaining subtree with (I). Equivalently
adjoin the path to that vertex for purposes of the bound. Write $J$
for this subtree image. In one round take all splitting fields of
the auxiliary equations over the enlarged field. The image $N$
after this enlargement is normal in $J$ and $J/N$ is a quotient
of a subgroup of a product of symmetric groups of the charged
degrees. This follows by restriction from the absolute group.

Suppose $N$ fixes the first $s$ rows pointwise, with $s$ maximal.
By (8) the cost is at least the product of those $s$ branching
degrees if $s>0$. In each deeper truncation $N$ is nontrivial
and therefore contains the bottom product there by §4.1. Consequently
at the selected vertex $s$ rows lower the remaining subtree again
has (I). The actual field after the round can be smaller than the
enlargement. Its group fixing that vertex contains the group just
used, so the invariant persists. A solvable step never advances a
row since even the first row contains a nonabelian simple group.
If the width has been obtained, (3) or (7) forces the terminal
vertex to be fixed. No nonempty remaining subtree has that property.

For (1) this proves the lower bound (A), achieved by taking roots
of $f^{\circ s}(Z)-w_j$ in chunks of at most $\lceil k/r\rceil$
rows. For (5) over $\mathbb Q$ take the initial list $10,46,\ldots,46$
with $k$ copies of 46. A first chunk containing the shear square and
$s$ further rows costs $10\cdot46^s$ by taking the norm over
$\mathbb Q(y)$ of $f_y^{\circ s}(Z)-1$ when $s>0$, or just $H$
when $s=0$. The shear square can be obtained in parallel, $c$ by
a free square root. Later chunks use ordinary iterates of (4).
Thus for $k=ar+t$, $0\le t<r$, the sharp maximum degree is
\[
 \begin{cases}
  10\cdot46^a& t=0,\\
  46^{a+1}&t>0 .
 \end{cases}                                                       \tag{9}
\]
Indeed distribute the 46's evenly with a shortest chunk first.
If $t=0$, saving a 46 in the first chunk forces an extra one
elsewhere. With the shear given, omit the initial 10 and use (A).

### 4.3 A sharp obstruction using complex conjugation

Here is a useful fact about lifting an involution through an
**arbitrary quotient**. Suppose $U\le S_D$ surjects onto
$A_e\le J\le S_e$, and an involution $\tau$ maps to a product
of $m$ transpositions, $m>0$, $e\ge5$. In the cases
\[
        m\ge5,\quad\text{or}\quad 2m<e,
\]
$\tau$ itself moves at least $2m$ letters.

**Proof.** Suppose it moved fewer and take a counterexample of
least $D$. We have $D\ge e$ by order. If $U$ is intransitive the
map factors through one orbit by the commuting-kernels argument
of §4.1, a contradiction. Let $V$ be the kernel. If $V$ is
transitive, $\tau$ has a fixed letter and its stabilizer in $U$
still surjects onto $J$. Delete that letter, again a contradiction.
Otherwise on the $V$-orbits we have a nontrivial and hence faithful
action of $J$. The number moved does not increase in passing to
orbits. It thus suffices to prove the bound in **every faithful
action of $J$**.

Write $z$ for the specified element in the natural $J$. For $m\ge5$
permute its $m$ pairs in parallel on the two ends of each pair.
This gives an $A_m$ centralizing $z$. In a faithful action in which
$z$ has fewer than $m$ transpositions, that $A_m$ acts trivially
on the set of moved pairs by simplicity and order. On the moved
letters it can only flip pairs, so acts trivially by perfectness.
Take $a$ the element of this $A_m$ interchanging two disjoint
pairs of indices, of type $(12)(34)$ on the indices. Then $az$
is conjugate to $z$ in $J$. In the natural action each exchange
just reconnects two transpositions into two others. The class
does not split since a single transposition centralizes $z$.
But in the faithful action the supports of $a$ and $z$ are disjoint,
so $az$ moves more letters. This contradiction proves the bound.

For $1\le m\le4$ and $2m<e$ two conjugates of $z$ have product
a $(2m+1)$-cycle. Take the two alternating matchings of a
$(2m+1)$-vertex path. As $2m+1$ is a prime power in this range,
in every faithful action their product must have a cycle of length
at least $2m+1$. Making that permutation takes at least $2m$
transpositions. This proves the fact in all the stated cases.

**Apply it at the next row of §4.2.** Keep the actual auxiliary
fields real. The selected vertex is real, so complex conjugation
acts at that row by precisely $m=(d-1)/2$ pairs in (1), or 22
pairs in (5) with the shear given. If a free polynomial with
fewer pairs could advance a row, its splitting group over the
enlarged current field would surject onto the first-row action
$J$. Its conjugation permutation on the distinct roots would
contradict the lifting fact. For zero pairs conjugation is already
trivial. Thus the invariant persists unchanged. Many such free
adjunctions can be made successively, as well as between paid
rounds. The cost is still (A).

In particular the hierarchy over $\mathbb Q$ obtained by allowing
arbitrary real solvable steps and real roots of polynomials with
at most $s$ nonreal pairs, **of unbounded degree**, is strictly
increasing from $s$ to $s+1$ for every $s\ge0$. For $s\ge1$
take $d=2s+3$
and the first width. It is in $P_{\rm Alg}$, lies in the larger
field by (1), and misses the smaller by this argument. In fact
all $W_k$ in (1) have the same optimal budget $(d-1)/2$ even
though their own minimal polynomials have $(d^k-1)/2$ nonreal pairs.
For $s=0$ take a real root of $X^5-10X+5$. This is Eisenstein at
five with three real roots by the extrema at $\pm2^{1/4}$. Its
group is transitive of prime degree and contains a transposition
by conjugation. Apply §4.4 and use
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean]
for the PowerPoint upper bound. The fields
here are auxiliary comparison fields. No inclusion of an entire
such field in $P_{\rm Alg}$ is needed. Already $s=1$ allows all
totally real equations over the current field.

### 4.4 A general signature theorem

Let $F\subset\mathbb R$ be any field. If an irreducible polynomial
of degree $e\ge5$ over $F$ has a real root, $m$ nonreal pairs and
Galois group containing $A_e$ in the natural action, the least
pair budget for obtaining **any one** real root by such an
arbitrarily long real tower with free solvable steps is exactly
$m$. The upper bound uses the polynomial itself. For $m>0$ apply
§4.3 to the one-row tree. Each cheaper step leaves the image
containing $A_e$ and therefore transitive. No assumption on the
degrees or signatures of other conjugates of the auxiliary fields
is needed.

There is also a finite subgroup test for this budget for **any**
real algebraic target $\alpha/F$. Let $E$ be its normal closure,
$G=\operatorname{Gal}(E/F)$, and $z$ the restriction of conjugation.
Use descending chains of subgroups from $G$ into the stabilizer
of $\alpha$, each subgroup containing $z$. For $H\ge J$ charge the
number of two-cycles of $z$ on $H/J$, or zero if the action group
is solvable. Minimize the maximum charge. This is the exact budget.

Indeed realize a chain by primitive elements of the successive
real fixed fields. Conversely, intersect each auxiliary field $B$
with $E$. For a step $B\subset B'$ put $H=\operatorname{Gal}(E/E\cap B)$,
$J=\operatorname{Gal}(E/E\cap B')$. The embeddings of $B'$ over
$B$ map onto $H/J$ by restriction to $B'\cap E$. Surjectivity
follows because the absolute group of $B$ has image $H$ on $E$
by the fixed field theorem. This map respects conjugation, so the
charge cannot increase. A solvable step induces a solvable action
on the quotient set. This also proves the general signature theorem
using just the faithful-action part of §4.3. The test concerns
successive single adjunctions. Parallel costs use the additional
argument of §4.1.

## 5. Can the new towers prepare the next shear? [proof-review, exact mod p]

For $n=23,24$ remove the zero root if present and normalize $P'_n$
as a monic polynomial in $y=c^2$. In each case the eleven roots
are in $(0,1)$ and the Galois group is $S_{11}$. Here are squarefree
patterns from [the replay](scripts/legendre_trees.py).

| $n$ | transitive witness | transposition witness | further check |
|---:|---|---|---|
| 23 | 67 gives 11 | 101 gives 1,1,1,2,3,3 | 97 gives 2,2,7 |
| 24 | 127 gives 11 | 79 gives 2,9 | 67 gives 1,3,7 |

The prime degree implies primitivity and the transposition gives
the symmetric group.

**What is excluded.** Pool any number of the towers of §§1–3
with the indicated settings, for arbitrary odd $d$ and depths.
One can even start with the real part of the compositum of their
normal closures. From there allow arbitrary real solvable steps,
real roots of degree at most ten, and roots of arbitrary irreducible
odd-degree polynomials having at most ten real roots over the
current real field. Neither shear square can be acquired.

To prove this, let $E/\mathbb Q$ be either totally real $S_{11}$
splitting field. If it lay in the compositum it would lie in a
finite subcompositum. By §4.1 the quotient $S_{11}$ must factor
through one constituent. For the nonzero shear the only nonabelian
simple factors are $A_{10},A_{46}$ by (I), (6) and the sign
kernels. For an odd-degree tower the only possibility is $d=11$.
Every quotient onto $S_{11}$ of that tree group factors through
the first row. Indeed at depth $j>1$ the bottom product in (I)
must map trivially. Its simple factors commute and are conjugate,
so they cannot give a nontrivial image in $S_{11}$ (an embedded
$A_{11}$ has trivial centralizer). The rest of the last kernel
is abelian and its image normal, hence trivial. Descend to depth
one. There the group is $S_{11}$, but conjugation is nontrivial
by §1.1. Thus this quotient cannot cut out $E$.

Consequently the relative group on $E$ over the pooled real field
still contains $A_{11}$ since the intersection over the *full*
compositum is Galois and proper. Suppose this persists over a
real field $B$. Solvable adjunctions cannot remove $A_{11}$. In
any finite step $B'/B$ reducing the group below $A_{11}$ in the
sense of no longer containing it,
$[B'\cap BE:B]\ge11$. Indeed restriction identifies the new
subgroup with the subgroup fixing this intersection. The coset
action would otherwise embed $A_{11}$ in $S_{10}$. This excludes
steps of degree at most ten. In an odd-degree step every embedding
of the intersection over $B$ is real since $E$ is totally real.
Every such embedding extends to at least one real embedding of
$B'$ by odd relative degree. This contradicts at most ten real
roots. The relative group therefore stays transitive, as claimed.

This includes arbitrary adaptive zero-shear inversions with odd
$m$ in §1, since $g$ is then strictly increasing, and the minimal
factor of its unique real root has odd degree. It also includes
the one-real-root fibres for even $m$. It does **not** include
all fibres with three real roots and an even-degree real factor,
arbitrary inputs to nonzero shears, or the full set of drawable
intersections. The index-23 and index-24 nonzero shear problems
in $P$ remain open here.

## 6. Replay and sample settings

From the repository root use Python with SymPy, python-flint and
mpmath.

```powershell
python notes/generalization/scripts/legendre_zero.py
python notes/generalization/scripts/legendre_trees.py
```

[Zero shear](scripts/legendre_zero.py) accepts odd degrees as
arguments. It checks the polynomial and the two local congruences
exactly, then solves on $w>1$ and independently integrates the
speed in $X$. The default examples include $d=5$ (transposition),
9 (composite), 11 (the two-mark test) and 47 (beyond the previous
nonzero-shear endpoint degree). For very large degrees the numerical
test requires correspondingly higher precision. The exact function
`data(d)` does not use quadrature.

**A worked degree-121 drawing [exact, exact mod p, numerical].**
Use $Y=10X^{11/10}/11$ with
\[
  h=\frac{35169769}{34709441},\qquad b=\frac{413220}{2669957},
  \qquad g(w)=\frac{w^3}3-\frac{4w^5}5+\frac{6w^7}7-
              \frac{4w^9}9+\frac{w^{11}}{11}.
\]
The denominator prime is 13. The triples $(p,h\bmod p^2,b\bmod p^2)$
are $(19,255,236)$ and $(43,991,893)$. Mark from the origin by (1).

| mark | prescribed length, approximate | width, approximate | degree over $\mathbb Q$ |
|---:|---:|---:|---:|
| 1 | 8.21554953872965 | 5.57667569358316 | 11 |
| 2 | 13.6076861925598 | 8.99703855149483 | 121 |
| 3 | 14.0571036483753 | 9.27811388655382 | 1331 |

For the second reading, take $D(Z)$ the monic normalization of
$f(f(Z))-h$. Interpolate the characteristic polynomial
$\operatorname{Res}_Z(D(Z),U-(Z^2-1)^5)$ at $U=0,\ldots,121$.
Check a further evaluation and substitute the width modulo $D$.
Both $D$ and the width polynomial are squarefree and irreducible
of degree 121 at **both** primes below.

| prime | width trace | width constant term |
|---:|---:|---:|
| 311 | 75 | 300 |
| 617 | 292 | 159 |

[Nonzero shear](scripts/legendre_trees.py) reuses the recurrence
and reduction from [Power inversion](scripts/power_inversion.py).
It checks the local tables, norm valuation, root interval and
next shear groups [exact, exact mod p]. For (5) it first solves for
the width by quadrature of the graph speed and only then evaluates
(4) [numerical]. At 75 digits each residual is below $10^{-60}$.

| mark | prescribed length, approximate | width, approximate | degree over $\mathbb Q$ |
|---:|---:|---:|---:|
| 1 | 256.420392506751 | 21.1256310274087 | 920 |
| 2 | 1122.85397530778 | 89.3833335186924 | 42320 |
| 3 | 1160.35764160757 | 92.2970707259110 | 1946720 |

Only the exact prescriptions (1) and (5) are used in the proofs.
The infinite-depth arguments and all new drawing claims await
independent review.
