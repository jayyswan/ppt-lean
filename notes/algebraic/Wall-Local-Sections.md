# Fixed offset systems and global square identities for arbitrary inputs

2026-12-31 to 2027-01-01 UTC · Codex (GPT-6) · Front 4 · full $P$ · [proof-review]

**Main result.** Sections 9–10 construct fields carrying both the
input data and every square of a fixed offset system of the same
degree, with a unique relation. The relation fails the linear
readout. Section 10 instead collects settings for the original
input across different fields. Getting even one embedding for
each prescribed center remains open. Sections 3–6 and 11 show
how much of this problem survives every local test used here.

## 0. Aim and tests

Given a separable rational polynomial with a specified real root, the
[pointed construction](Wall-Global-Factors.md#L206) needs **one real
embedding of a field carrying its settings**. We try to make that
field a hyperplane section of a fixed curve drawn by offsets. Here
"drawn" means its section can be read, as explained in §2. We do
not put a high-dimensional curve on the slide.

First test whether an arbitrary polynomial can be put into a
collision of the section points, then separate them while retaining
the field. The tangent equation works. Its specialization gives
actual factors at finite places, but the limiting root is lost
over the rationals. We then try to match the **entire field** in
the same degree at all places. A second double zero at a generic
tangency, small primes with unavoidable ramification, or a
restricted permutation group on the remaining sheets could each
prevent this. Finally bound the number of new ramified primes
when doing the matching simultaneously. Without a bound, moving
the unmatched primes could make the total cost arbitrarily large.

The [arithmetic checks](scripts/WALL_local_sections.mjs) test
the jet identity, degree and support of a full norm, the two
types of points at infinity, the single collision and a failure
control, within one hour of computation. They test the uniform
argument, not the existence of a prescribed global match.

## 1. Results

Put $k\ge6$, $d=k2^{k-1}$. There are **fixed distinct positive
integer squares** $b_1,\ldots,b_k$, a finite set $S_k$ including 2,
and an unramified degree-$d$ étale algebra $U_p$ over $\mathbb Q_p$
at each $p\in S_k$. They depend only on $k$. Use just
$$
 w_i^2=x+b_i,\qquad c+\sum_{i=1}^k a_i/w_i=0.                 \tag{1}
$$
A good cut has $ca_1\cdots a_k\ne0$ and $d$ distinct finite
abscissae off all the poles. Write $A(a,c)$ for its étale
algebra, the quotient by the monic version of (2) below.

**Theorem A [proof-review].** Consider totally real degree-$d$
fields $K$ of odd squarefree absolute discriminant with local
algebra $U_p$ at $p\in S_k$. Write $\omega(K)$ for the number
of finite primes ramifying in $K$.

1. The problem $A(a,c)\simeq K\otimes_{\mathbb Q}\mathbb Q_v$ has a good solution
   over **every completion of $\mathbb Q$**, with positive
   abscissae at infinity. At finite places this is isomorphism
   of the complete degree-$d$ algebras, including the ramified
   quadratic factor if present. Only the weights vary.
2. Given any finite list of places, even including every prime
   ramifying in $K$, there is **one rational good cut** matching
   $K$ at those places, positive at infinity, with algebra a
   field $A$ with normal group $S_d$, odd squarefree discriminant
   and
   $$
              \omega(A)\le \#\{\text{listed ramified primes}\}+3d .
   $$
   Its whole splitting field is in $P_{\rm Alg}$. It can be
   made linearly disjoint from any specified finite Galois field,
   **even the normal closure of $K$**. Additional unlisted
   primes outside $S_k$ may instead be prescribed unramified,
   with any partitions. The local weights in part 1 can be
   approximated at the listed places.
3. For a prescribed input of **any** signature with a real root,
   for all sufficiently large $k$ we can produce such a $K$ with
   $\omega(K)\le 3d$ for which **any one embedding into $P$**
   gives every real root of the input. We may even demand
   $\omega(K)\le (2+\eta)d$ for any fixed $\eta>0$ by taking
   $k$ large enough. Extra unramified local conditions outside
   $S_k$ and disjointness from a given Galois field are free.
   In particular one can require this embedding problem only
   for extensions with at most $(2+\eta)d$ ramifying primes in
   any unbounded subset of the displayed degrees. It is still
   equivalent to $P_{\rm Alg}=\mathbb R_{\rm alg}$.

**What would finish the proof.** For each input choose one of
the fields in part 3. Seek a good cut over a real solvable field
$F\subset L$ with $A(a,c)\simeq K\otimes F$. In coordinates take
$x,w_i$ in the presented algebra, impose (1), invert the $w_i$
and the power basis determinant of $x$, and require goodness.
This is one *specific* local-to-global problem per chosen field.
A rational solution would suffice too. All real roots of (2)
are drawable and the inverse change of basis recovers a generator
of $K$. In fact that would give every embedding. This sufficient
step is **open**. We do not claim its necessity over $L$.
Part 2 shows why using an arbitrary good cut satisfying an
arbitrarily long finite list, even with the same ramification
type at all old primes, does not prove it.

**Theorem B [proof-review].** Without any unramified restriction,
for any finite list of primes prescribe at each a finite étale
$\mathbb Q_p$-algebra of any rank $1\le n_p\le k$. A single
rational good cut as above can contain these as direct factors
locally, with the same group, reality and disjointness. Outside
the list all nontrivial inertia acts by single transpositions
at at most $3d$ odd primes. The other local summands *on* the
list are uncontrolled. This includes wildly ramified factors.
Section 3 gives the construction.

## 2. The fixed curve and its actual readout

Let $C$ be the smooth projective model of the first equations
in (1). Its degree over the line is $2^k$ by independence at
the distinct zeros. The $k$ finite branch values and infinity
each have index two, hence
$2g-2=(k-3)2^{k-1}$. The reduced pole sets $E_i$ of $1/w_i$
each have $2^{k-1}$ points. The system
$V=\langle1,1/w_1,\ldots,1/w_k\rangle$ in
$H^0(C,\mathcal O(\sum E_i))$ is base point free. It is an
embedding off the poles and infinity, and immersive everywhere.
At $E_i$ use $w_i$ as uniformizer and divide the coordinates by
$1/w_i$. At infinity use $1/w_1$. Its section polynomial is
$$
 G(X)=\prod_i(X+b_i)^{2^{k-1}}
 \prod_{\epsilon\in\{\pm1\}^k}
 \left(c+\sum_i\frac{\epsilon_i a_i}{\sqrt{X+b_i}}\right).
                                                               \tag{2}
$$
Independence of signs makes this a polynomial. The leading
coefficient is $c^{2^k}$ and only the pure $i$th term survives
at $-b_i$ when $a_i\ne0$. A general cut is good. Indeed two
different lifts of the same ordinary $X$ impose two independent
conditions while moving in one parameter. Tangencies also
give a proper closed subset. Generically every degree $0$
through $d$ occurs in (2), already by the pure $c$ term
$\prod_i(X+b_i)^{2^{k-1}}$ since all $b_i>0$.
For good cuts the characteristic polynomial of $x$ is
$G/c^{2^k}$. The unique killing lift is defined over each root
field. Thus the abscissa algebra is the point algebra of the cut.

Here is the readout of [Reciprocal Sections §1](Wall-Reciprocal-Sections.md)
in the current notation. At a simple real root every $w_i$
is real by uniqueness. Choose rational endpoints $A<B$ around
the root with all $A+b_i>0$. Put $x=(A+Bt^2)/(1+t^2)$, $t>0$.
Divide (1) by $\sqrt{1+t^2}$ to get a sum
$\sum \lambda_j/\sqrt{t^2+q_j^2}$ including the constant's term
$(\lambda_0,q_0)=(c,1)$. For $i>0$ take $q_i^2=(A+b_i)/(B+b_i)$
and $\lambda_i=\pm a_i/\sqrt{B+b_i}$.

Starting from a lower circle arc $R(t,-1)/\sqrt{1+t^2}$ add
$d_j(t,-q_j^2)/\sqrt{t^2+q_j^2}$ with $d_j=-\lambda_j/q_j^2$.
Scale the vertical coordinate by $1/q_j$, offset by $-d_j$ and
scale back. Each addition has derivative
$d_jq_j^2(1,t)/(t^2+q_j^2)^{3/2}$. On a compact rational
$t$ window choose integer $R$ large enough for strict increase
of the first coordinate at every stage. Hence every offset uses
a whole regular simple arc. Remove the circle by offsetting the
last guarded arc $W$ by $R$. The ordinate of the resulting $Z$
is the desired sum. A cropped horizontal cut gives $D=Z(t_*)$,
then a circle of radius $R$ about $D$ cuts $W$ at $W(t_*)$.
The latter intersection is isolated since otherwise analyticity
and normality would force $Z=D$ locally. Read
$t_* = -(W_x-D_x)/(W_y-D_y)$. These are the
[actual constructors](../../Pptc/Defs.lean#L112) including
[whole-arc offsets](../../Pptc/Defs.lean#L438), with square
roots available by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
[Lean]. No polynomial graph of degree $d$ is used.

## 3. The prescribed polynomial in a collision

Use the sheet $w_i(0)=\sqrt{b_i}\in\mathbb Q$. Through order $k$
the Taylor coefficient matrix of $V$ is invertible. After the
constant column, its minor is the Vandermonde in $1/b_i$ with
nonzero row factors $\binom{-1/2}{j}$ and column factors
$b_i^{-3/2}$ for rows $j=1,\ldots,k$.
Let $h_j=X^j+O(X^{k+1})$, $0\le j\le k$, be the corresponding
rational basis of sections at that sheet. For any monic separable
$f(Y)=\sum_{j=0}^n f_jY^j$, $n\le k$, take
$$
 H_t=\sum_{j=0}^n f_j t^{n-j}h_j,\qquad
 t^{-n}H_t(tY)= f(Y)+O(t).                                   \tag{3}
$$
At a real place this follows on bounded sets and in a complex
neighborhood of each root. At a finite place it holds in the
convergent series ring near each root for sufficiently small $t$,
including above 2. Every simple root lifts uniquely, equivariantly
in the local splitting field. Distinct limits and uniqueness
give exactly the original Galois set. Small further changes of
the weights preserve these simple points and their local algebra.
Thus at each prescribed prime use a defining polynomial of the
desired étale algebra, then perturb into the good open. Sections
4–7 globalize these open conditions, proving Theorem B.

The real construction can use rational $t$ and one additional
general rational section times $t^{n+1}$ to ensure good cuts
off a finite set (choose for goodness at $1$). Each real branch
then gives $x(t)/t$ in $P_{\rm Alg}$ for small nonzero rational
$t$ when $f$ is rational. At zero the cut contains the known
point $x=0$ with multiplicity $n$. The quotient has no value
there by substitution. A limit or a derivative of this moving
intersection is not among the readout rules. The calculation
exhibits arbitrary residue polynomials already with **fixed**
metrics and polynomial weights. The preservation of Puiseux
coefficients for trinomials in [Level 1 §2](Wall-L1.md) cannot
simply be assumed for these cuts.

## 4. One list of shifts with unramified cuts everywhere

Choose $b_i=m_i^2$ with positive integers $m_i$ growing so fast
that $m_{i+1}\ge 36m_i$. Take $a_i=\sqrt{m_i}$ and
$0<c\le1/(6\sqrt{m_k})$ at infinity. At $X=b_i$ the magnitude
of summand $i$ is $1/\sqrt{2m_i}$. The earlier and later sums
each cost at most $1/(5\sqrt{m_i})$. Thus its sign wins for
every choice of signs. Between consecutive knots, and from
the last to an eventual positive value, half the sheets
change sign. These are at least $d$ distinct points. Perturb
to a good cut while keeping the strict inequalities. This
is the real construction of [Reciprocal Sections §4](Wall-Reciprocal-Sections.md)
with gaps allowed.

**Small primes.** For $p\le 2k+1$ take $m_j=T^{2j}$ locally,
$a_j=T^j$, $c=1$, with $T$ a sufficiently small nonzero
$p$-adic number. For $0\le i<k$ set
$$
 X=T^{4i+2}Y,\qquad w_j=T^{\min(2j,2i+1)}U_j .
$$
After scaling the square equations and multiplying the cut
by $T^i$, the limit at zero is
$$
 U_j^2=1\ (j\le i),\quad U_j^2=Y\ (j>i),\qquad
 1/U_i+1/U_{i+1}=0
$$
with $U_0=1$. There are $2^{k-1}$ simple rational points
at $Y=1$. The square equations solve for the $U_j$ and the
remaining derivative is $-1/(2U_{i+1}^3)\ne0$. This is an
implicit function argument **over $\mathbb Q_p$**, so it
also works at 2. The scales have distinct valuations. This
gives all $d$ points split, persisting in a neighborhood,
and we may perturb the weights for goodness.

Impose the resulting neighborhoods on the integers $m_j$
by congruences with $T$ a power of $p$. Additionally arrange
that for any larger prime at most one unordered pair of $b_i$
coincides in the residue field. Inductively, at primes already
dividing a difference, avoid the residues $\pm m_i$ of the
earlier entries. These fewer than $2k+1$ exclusions are possible
and only finitely many are imposed per step. Two new collisions
would imply an old one. The Chinese remainder theorem allows
the required real growth at each step.

**Other primes.** If all differences are units, the constant
section of $\mathcal O(\sum E_i)$ has simple zeros precisely
at the poles. All their residue fields as points in characteristic
zero are unramified locally, since the other radicals there
are square roots of units at an odd prime. Perturb to a good cut.

Suppose just $b_i,b_j$ collide, put $\delta=b_i-b_j$, and
write $v=v_p$. The preceding constant section can now ramify.
Instead take
$$
                        c+1/w_i+1/w_j .
$$
At each $E_h$, $h\ne i,j$, there is still a simple unramified
zero for small $c$. More precisely in a local trivialization
the value after removing the factor $w_h$ is nonzero for all
but finitely many $c$. At $c=0$ there are no other finite
zeros, as equality of the squares would give $\delta=0$.
At each infinity take $u=1/w_i$. The nonconstant part is
$$
              u\left(1\pm(1-\delta u^2)^{-1/2}\right).
$$
Half the points have order one, half order three with leading
coefficient $-\delta/2$. All these points are rational.
Take $c=\delta p^{3l}$ for large positive $l$. The simple
zeros lift. In the cubic case put $u=p^l z$ and divide by
$c$. The reduced equation is $1-z^3/2=0$, separable for
$p>3$. Its three roots lift over unramified extensions.
The full count is
$(k-2)2^{k-1}+2^{k-2}(1+3)=d$.
All points are simple and the étale algebra persists under
perturbation to good weights. In contrast, if $v(c)-v(\delta)$
is large but not divisible by three, a small root on the
cubic branch has valuation $(v(c)-v(\delta))/3$ and ramifies.

Thus **every** finite prime admits at least one good unramified
cut for this single list. We need the full range of local
types only off a finite set.

## 5. All local types of squarefree discriminant at large primes

For all sufficiently large primes every unramified partition
of $d$ occurs by sectional monodromy and finite-field
Chebotarev. We need the same assertion on the **remaining
$d-2$ points** when two points meet. The details below
establish that assertion for this incomplete linear system.

Work first over an algebraically closed field of characteristic
zero. For an ordinary point $P$ on $C$ let $V_P$ be the sections
of $V$ vanishing to order at least two there, with $2P$ removed.
This projects the image from the tangent line. For general $P$
it is base point free and birational of degree $d-2$ in
$\mathbb P^{k-2}$.

To see this, write $s=x(P)$, $r_j=s+b_j$ and $u_j=1/w_j$.
Even after forgetting any one coordinate, the tangent at $P$
contains no other point of the remaining ordinary image. For a
point at $s+\Delta$ on that line one would have
$u_j(Q)=u_j(P)(1-h/(2r_j))$ for the same $h$ on all retained
indices. Hence
$$
               (r_j+\Delta)(r_j-h/2)^2=r_j^3 .
$$
This polynomial difference has degree at most two in $r_j$,
so three indices force an identity, and $h=\Delta=0$.
With all coordinates retained this specifies $P$. At infinity
the $u_j$ all vanish, impossible on this affine tangent.
The direction at infinity of the tangent has every component
nonzero and hence is no coordinate vertex. Order of contact
is exactly two since $u_j''/u_j'=-3/(2r_j)$ varies with $j$.
This proves base point freeness, including after removing $2P$.

Here are details preventing a degree drop on projection.
The projected $i$th vertex has the poles in $E_i$
and one further preimage. An ordinary point projecting there would have to
lie on the tangent after forgetting $i$. It can therefore
only be $P$ or its $i$th sign flip. The flip indeed projects to the vertex.
At $P$ the projected value is given by the second derivative,
which does not vanish modulo the tangent on the retained
indices. The other vertices and infinity are excluded by
the same coordinate test.

At a pole in $E_i$ the first derivative after normalizing
by $u_i$ has constant coordinate 1 and other entries
$\pm (b_j-b_i)^{-1/2}$ for $j\ne i$. Modulo the vertex
and the two vectors for the value and derivative at $P$,
the derivative is nonzero for general $P$. Indeed, in the
retained coordinates put
$$
 B=(1,u_j(P))_{j\ne i},\qquad D=(0,u'_j(P))_{j\ne i}.
$$
Here the initial scalar is a single coordinate. For a fixed
pole let $H=(1,h_j)$ denote the displayed pole derivative.
If $H=B+\mu D$, all $2r_j(1-h_j/u_j(P))$ are equal, which
cannot hold identically, as seen by changing just one sign of $P$. For two
different poles $H,H'$ their images modulo $B,D$ are independent.
Indeed a dependence gives
$$
 h_j-\lambda h'_j=(1-\lambda-\mu/(2r_j))u_j(P).
$$
For clarity, a determinant argument removes the unknown
multipliers. For retained indices $a,b,c$, use the columns
$H-B,H'-H,D$ after dropping the constant. In the determinant
the character $u_a(P)u_b(P)$ has coefficient up to sign
$(h'_c-h_c)(1/r_a-1/r_b)/2$. Choose $c$ where the signs
differ. This is nonzero and cannot cancel by independence of
signs. Thus all the pole branches are smooth and have distinct
tangent directions in the projected image for general $P$.
At most one of these branches can receive the one further
point (the flip) on normalization. At any other branch the
map has a single unramified preimage. Its degree is one.

Consequently a general tangent cut has an ordinary double
point at $P$ and $d-2$ simple residual points. The residual
monodromy at a geometric generic $P$ is $S_{d-2}$ by
[Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=2)
on the projected image. Hence the same holds over the full
incidence of a varying ordinary $P$ and a tangent hyperplane.
For ordinary cuts use the original birational map, giving
$S_d$. These arguments use nondegeneracy, which follows
from independence of the basis functions. We may remove
further proper closed subsets such as vanishing of any one
weight.

In each case order the simple points over the good parameter
open (only the residual ones in the second case). The ordering
cover is finite étale and geometrically integral by the full
group. These properties persist after excluding finitely many
primes by spreading out. One can also use the following direct
form of the [finite-field argument, Entin §3](https://arxiv.org/pdf/1805.05454#page=9).
Twist the ordering by a prescribed permutation as Frobenius.
The twist is geometrically the same integral variety, and has
a rational point for large $p$ by Lang–Weil. Complexity is
bounded since for fixed $k$ the models are fixed and the
twists descend from extensions of degree at most $d!$ by
permuting a fixed number of coordinates. Thus one threshold
works for all the permutations in both cases.

In the ordinary case lift the simple points. In the tangent
case lift $P$ and its tangent hyperplane over $\mathbb Z_p$
using smoothness and the two independent linear conditions.
Vary the constant term at this ordinary point. In a local
parameter the original function has a double zero with unit
quadratic coefficient $a$. The change of coordinate
$z\mapsto z\sqrt{1+O(z)}$ makes it $az^2$ in the residue disk
at odd $p$. Perturb by $-a p u$ with $u$ a chosen unit to
give either ramified quadratic type. The simple points retain
their unramified types. Perturb once more into the good open.
Squarefree field discriminant at an odd prime allows exactly
these possibilities, since the tame part costs $\sum f(e-1)$
and wild ramification costs extra.

Include the finitely many exceptions and the small primes of
§4 in $S_k$, prescribing there one unramified algebra supplied
by §4. This proves part 1 of Theorem A.

## 6. One pencil, including primes unknown when we choose it

We give the common step for the drawable fields and the fields
that would suffice. Let $C_0/\mathbb Q$ be a smooth projective
geometrically integral curve of genus $g_0$, with a base point
free linear system of degree $d$. Use either

* $C,V$ of §2, or
* the pointed input curve in §7 and the complete $|dO|$ for
  $d\ge 2g_0+3$ sufficiently large as there.

In both cases the linear system separates first jets everywhere.
The locus of sections with a multiple zero is an irreducible
hypersurface over the algebraic closure. Indeed the incidence of
a point and a section vanishing to order at least two there
is a projective bundle over the curve, of dimension one less
than the space of sections and finite over its image. A general
such section has just one double zero and is simple elsewhere.
For $V$ this follows from §5 and the generic simple hyperplane
section after projecting. For $|dO|$, subschemes of length
through four impose independent conditions by Riemann–Roch.
Thus the two bad incidences (a triple or two doubles) have
images with closure of codimension at least two. Equivalently,
in the first case one can use the closed condition of total
multiplicity excess at least two on the symmetric power.

Choose a rational good simple section $s_0$ near all prescribed
local sections including a totally real one, avoiding any
additional proper closed conditions on the section. In §2 take
the open where all abscissae are distinct and finite. In §7 use
the corresponding condition on the parameter of the mark.
At all unlisted primes ramifying for the point algebra of $s_0$,
a finite set, choose a second section $s_1$ locally giving
unramified simple cuts. This is possible by §4 or by the
uniform local divisor theorem in §7.

We may require **one irreducible branch polynomial** as follows.
Project the multiple-zero hypersurface from $s_0$. This is
a finite dominant map onto the space of lines through $s_0$
(projection from outside a hypersurface). It is generically
étale in characteristic zero. Its source is geometrically
integral. A general such line misses the codimension-two
exceptional sets, meets the hypersurface transversely and
gives a base point free pencil, since $s_1$ may avoid the
finitely many zeros of $s_0$. Apply Hilbert irreducibility
with approximation to keep the intersection one closed point
while choosing $s_1$ in the required neighborhoods. One can
apply it in the space of $s_1$ directly, since over the space
of directions this adds a free affine parameter. See
[Bary-Soroker and Schlank, Lemma 2.1](https://arxiv.org/pdf/1602.03662#page=6)
for avoiding a thin set by open conditions at fresh primes.

The associated degree-$d$ map $C_0\to\mathbb P^1$ has only
simple branch values. By Riemann–Hurwitz the primitive integral
binary branch form $D$ is irreducible of degree
$$
                             r=2d+2g_0-2 .                       \tag{4}
$$
Its geometric group is $S_d$ since inertia transpositions
generate a transitive group. In detail the quotient by all
inertias would give an everywhere unramified geometric cover
of the projective line, trivial by Riemann–Hurwitz.
The splitting extension is regular since the arithmetic
group cannot be larger. We will impose full group even over a prescribed finite
Galois constant field, which gives disjointness.

Outside a finite set the map extends to a finite flat map on
smooth models, with at most one double point per geometric
fibre and no higher multiplicities. This follows by spreading
out the map and removing the image of the bad fibre locus,
empty generically. Include the primes of bad reduction of
the branch divisor and of the equality between the branch
support and $D=0$. Include also 2 and all prescribed primes.
At all extra exceptions use a parameter close to $s_0$ if
unramified there, otherwise close to $s_1$. A simple local
divisor keeps its point algebra under small changes by unique
lifting in disjoint disks over a splitting field. At the
prescribed places keep close to $s_0$. This handles primes
introduced by the pencil itself. At all other primes, inertia
acts within each residue disk, hence by at most one
transposition, and is trivial away from $D=0$. Indeed the
ranks of the local factors over the strict henselization
are the special fibre lengths. A nontrivial inertia at
an odd prime is then tame and has discriminant exponent one.

For the **count**, use [Bary-Soroker and Schlank, Definition
1.2, (12) and §5](https://arxiv.org/pdf/1602.03662#page=5).
For one irreducible form of degree $r$ their bound, rounded
up with slack, is
$$
                  B_r=r+\lceil\log(2r+2)\rceil+2 .              \tag{5}
$$
It gives a rational parameter $[a:b]$ in any prescribed
nonempty product of local opens, after including a fixed
finite set, with at most $B_r$ distinct prime divisors of
$D(a,b)$ **outside** the chosen set. Use coprime coordinates.
No conjecture on prime values is used. Include that fixed
set before choosing the fresh Hilbert primes. To ensure unramifiedness at the fresh primes,
use the following explicit choice instead of an arbitrary
open avoiding the exceptional thin set.

Take three distinct sufficiently large primes split completely
in the prescribed Galois field by Chebotarev. On the good open
of the pencil the geometric ordering cover is integral, so
the same finite-field argument as §5 permits the cycle types
$(d),(d-1,1),(2,1^{d-2})$, respectively. Choose the local
parameters in those residue disks off the branch locus.
The group **over the constant field** contains all three
types since that field splits there. The first is transitive,
the second gives a transitive point stabilizer, and double
transitivity with a transposition gives $S_d$. These three
unramified prescriptions replace Hilbert avoidance at the
last stage. The sieve set now includes them and infinity.
The real open may be shrunk to miss the finitely many nongood
parameters. Thus the only ramifying primes inside the set
are ones explicitly allowed on the original list.

For §2 the branch degree is $r=(3k-3)2^{k-1}$, so (5)
is at most $3d$ for $k\ge6$. This proves Theorem B and
part 2 of Theorem A. For a fixed input curve, (4)–(5)
give $2d+O_{C_0}(\log d)$ instead. It is essential that
the sieve uses **one** irreducible binary form and that
the extra primes in its finite set have good local choices.

## 7. Returning to the original input

We use [Prescribed Frobenius §§2–4](Wall-Prescribed-Frobenius.md)
[proof-audited, [audit §§3,6](Audit-Cyclic-Torsion-Frobenius.md)]
for the local divisors and the pointed reduction. Here is the
interface. For the original rational input $f$ of degree $n$
in $R=\mathbb Q[X]/f$, translate $t=X+c_0$ rationally and set
$$
 y=ut+u^2t^2,\qquad v_j^2=(y-j)^2+3j^2,\qquad 1\le j\le n+1.  \tag{6}
$$
Use $n$ coefficients per $v_j$. For general translation all
radicands in the split slots have disjoint simple zeros in
$u$. Indeed they have roots $\xi/(X_i+c_0)$ for the distinct
nonzero simple roots $\xi$ of $(Z+Z^2-j)^2+3j^2$.
Thus the smooth projective model $C_0$ is geometrically
integral with rational smooth mark $O$ at $u=0,v_j=2j$.
On a punctured arc there $y$ generates the input algebra
since its slots have distinct first derivatives. This curve
is fixed **before** $k$ is chosen.

For all sufficiently large $d$, $|dO|$ has simple local
divisors with any prescribed unramified algebra at each
prime, with a degree threshold independent of the prime
and the partition, and a real divisor supported in the arc.
These are precisely the [audited local assertions](Wall-Prescribed-Frobenius.md#L50).
In particular we can prescribe the $U_p$ of §5 even though
their list depends on $k$. Distinct finite $u$ values and
avoidance of exceptional points are open conditions on
the section. The bad pairs of equal $u$ vary in dimension
one and impose two conditions. Apply §6 with no ramified
prescriptions, obtaining a single closed point with residue
field $K=\mathbb Q(u)$ of the indicated degree and ramification
bound. Any one real embedding of $K$ into $P$ gives the
point and all the coefficients of the $v_j$.

Solve $\sum_j a_j(y-j)/v_j=0$ in the input algebra extended
to $K$. There are $n+1$ unknowns against $n$ equations.
At each real input slot take the corresponding signs. The
sum as a function of the slope is nonconstant by the
private radical branches. The horizontal-coordinate version
of §2 uses
$$
 \frac{(Y-j,\ j(Y-j)-3j^2)}{\sqrt{(Y-j)^2+3j^2}}
$$
from the ellipse frame with rows $(1,0),(j,\sqrt3j)$.
The derivative is $3j^2(1,Y)/((Y-j)^2+3j^2)^{3/2}$.
The same guard and circle readout with a vertical cut give
$y$ at the specified slot, and inversion of its power basis
recovers $X$. See [Prescribed Frobenius §4](Wall-Prescribed-Frobenius.md#L247)
for the frame implementation. There is no extra characteristic
polynomial to solve at this endpoint. This proves part 3.
For the original wall take the minimal polynomial over
$\mathbb Q$ of any real algebraic number.

## 8. The remaining global test

These two constructions permit a comparison with all the old
ramification retained. Given the $K$ of §7, include **every**
prime of its discriminant in part 2, together with any finite
additional tests. One may require that the accessible field
has the very same local algebras there and **at most $3d$
new ramified primes**. In the disjoint version the two
discriminants cannot be equal, since otherwise the sign
fields coincide. Even an isomorphism at all primes of the
old discriminant therefore need not identify the field.

One can express the needed identification by a field intersection. Write $N_K$ for the normal closure. Without imposing
disjointness from $N_K$, it would suffice to obtain a drawable
$S_d$ cut whose splitting field meets $N_K$ in **more than
a quadratic field**. Indeed the normal subgroups of $S_d$ for
$d\ge5$ then force equality. A match of discriminants alone
cannot justify that inference. No argument here forces the
larger intersection. In particular neither the sieve nor
Lang–Weil supplies an arithmetic point on the twist of the
ordering cover for the prescribed $K$. The reductions use the
full toolkit and do not change the status of $M$ or $M_8$.

## 9. All the square identities at one global generator

**2027-01-01 UTC · Theorem C [proof-review].** We can do more
than match the algebras locally. In part 3 of Theorem A replace
the prime bound by $(2+e+\eta)d$, where $e=2^{n(n+1)}$ and
$\eta>0$ is arbitrary. Drop the optional extra partitions
outside $S_k$ except for products repeated $2^{k-2}$ times.
Keep the disjointness, all the prescribed $U_p$, the full
$S_d$, the odd squarefree discriminant and the recovery from
**one** embedding. Then for every sufficiently large $k$ we
can require all of the following together.

* A totally positive generator $x$ of $K$ satisfies **all $k$**
  square equations of (1) in $K$, with the very same fixed
  shifts as in §§1–5.
* Its point on $C$ has a unique relation up to scale in
  $L(kI)$, where $I$ is the reduced fibre at infinity. This
  is exactly the space of the cleared offset equation. Write
  $w_S=\prod_{i\in S} w_i$. The relation is a sum of
  $x^a w_S$ with $2a+|S|\le k$. We can arrange that every
  nonzero term has $|S|\le e+2$, **independently of $k$**.
  More strongly, the last $k-2$ radicals enter before reduction
  only through $Z=\sum_{i=3}^k w_i$, of degree at most $e$ in
  this one sum.
* For $k>e+3$ the last linear equation of (1) **fails**
  at this $x$ for every choice of signs and rational weights
  other than the zero vector. The same holds for a relation
  required throughout the base-changed algebra over any
  extension. The positive result is the construction of a
  sufficient class of fields with the entire specified square
  table, degree and divisor class. The local cuts of Theorem A
  need not use this generator.

Thus a proof of one-embedding acquisition even restricted to
these bounded-size sets of indices would settle the wall.
In [Square Sections §4](Wall-Square-Sections.md) the degree
is $k2^k$, the input is totally real, the relation involves
all $k$ indices, and the special degree uses $k=2^{n-1}$.
Here we can take $k$ arbitrarily large with **fixed** $n$.
We choose the field after the input. The heuristic in
[Count Before Searching §9](Wall-Count-Before-Searching.md)
about typical fields does not imply anything about this choice.

**Test.** A pullback of a divisor at the mark has all the
required radicals but repeats each base point exponentially
often. We must deform it to *one* closed point, preserve the local
multiplicities including the cubic contribution of §4, and
still retain one equation of the correct pole degree. The
genus upstairs can far exceed $d$, so using the complete system
estimate of §6 upstairs would not establish this.

### 9.1. Two radicals pay for all the local multiplicities

Each $U_p$ chosen by §4 is a product of $q=2^{k-2}$ copies
of an unramified algebra of rank $2k$. Indeed the split case
is immediate. At a pole with unit differences the $2^{k-1}$
points are either all split or all in pairs, since adjoining
square roots of units at an odd prime needs at most the
unramified quadratic extension. In the collision case the
unaffected poles have the same property. There are $q$ split
simple points at infinity and $q$ identical copies of the
unramified cubic **algebra** from $z^3=2$. This counts factors
of each degree, even when the cubic factors.

Use the rational curve $C_2$ of the first two radicals as the
base line. Its coordinate $u$ and inverse are
$$
 r=1+u=\frac{w_1+w_2}{m_1+m_2},\qquad
 2w_1=(m_1+m_2)r-(m_2-m_1)/r,\qquad
 2w_2=(m_1+m_2)r+(m_2-m_1)/r,\quad x=w_1^2-b_1 .            \tag{7}
$$
At $u=0$ we have $x=0,w_i=m_i$ on the positive sheet.
For every real $u>0$ we have $x>0$. For $i>2$ the four
zeros of $x+b_i$ on this line are simple, have
$\operatorname{Re}u=-1$ (both $w_1,w_2$ purely imaginary),
and are disjoint between indices. The only poles are double
at $u=-1,\infty$. The reduced infinity divisor $I$ on $C$
is the pullback of $[-1]+[\infty]$ on $C_2$. In fact the
remaining covers are unramified there.

Now take **the fixed curve $B=C_0$ of (6) over this $u$**.
Take the translation so large that its branch values all
have absolute value $<1/2$, in addition to the exclusions in
§7. The map to the line has degree $e$ and is unramified at
infinity since the radicands are quartics. Let $D$ be the
normalization of $B\times_{C_2} C$, with projections
$\pi:D\to B$ of degree $q$ and $\rho:D\to C$ of degree $e$.
All branch sets are disjoint. Private simple zeros give
geometric integrality. Above the mark $O$ of $B$ all $q$
points are rational. Put $J$ equal to the pullback of
$[-1]+[\infty]$ on $B$ and $m=2k$, so $mq=d$.
Riemann–Hurwitz gives
$$
     2g_D-2=q(2g_B-2)+2e(k-2)q.                               \tag{8}
$$

In $|mO|$ choose the local sections of §7 near the mark
with the rank-$m$ algebras just obtained by removing the
repetition. Every point sufficiently close to $O$ splits
completely on pullback to $D$ over its own field, since
$x+b_i$ is then close to the nonzero square $m_i^2$. This
works at 2 too. The neighborhoods may depend on every
shift and prime. The degree threshold only involves $B$.
At infinity choose the fixed small real arc $u>0$ as in §7.
Every point there has all $q$ lifts real and positive in $x$.
We have the desired local simple divisors in $|\pi^*(mO)|$,
also with a split choice at any new exceptional prime of §6.

### 9.2. Deformation using one sum

Fix a rational function $G\ne0$ in $L(mO-J)$ on $B$,
avoiding zeros at all branch points downstairs of $\pi$.
These requirements are possible for large $m$ by base point
freeness and avoidance of finitely many proper subspaces.
Consider only the system of functions
$$
         H+\lambda G Z,\qquad H\in L(mO),\quad
         \lambda\in\mathbb Q,\qquad Z=\sum_{i=3}^k w_i .        \tag{9}
$$
Here and below divisors such as $mO$ allow poles when
functions are viewed as sections. The poles of the $w_i$
are bounded by $\pi^*J$, so (9) lies in the asserted system
of degree $d$. It contains the local pullbacks at $\lambda=0$.
It has no base points and separates first jets. The subsystem
from $B$ does this away from ramification. At a ramification
point the one vanishing $w_i$ is a parameter and the other
summands are even in that parameter, so $G Z$ provides the
missing first derivative. The map is generically injective
since over $B$ the different sign sums are distinct functions
by independence of the characters. In particular only finitely
many pairs on the same base fibre fail separation. Among all
pairs with equal $x$ the remaining ones impose two conditions
in one parameter. A general section therefore has $d$ distinct
finite $x$ values and avoids the branch and polar loci.

For the pencil argument, the tangent incidence is again a
projective bundle of the right dimension. At a general
unramified point $P$ over $b$ impose a double zero. Order
three there costs another condition by the jets on $B$.
Two double zeros over **different** general base points
impose four independent conditions by those same jets.
A second one over the same $b$ is impossible for general
$b$ and $\lambda\ne0$, since $G(b)\ne0$ in a local frame
and the sign sums differ. For any of the finitely many
exceptional base points different from $b$, even imposing
one zero there costs an extra condition on $H$. And
$\lambda=0$ is avoidable since the first two jets of $H$
are free. Thus the generic tangent has only one double
zero. This proves precisely the two assertions on the
discriminant hypersurface required by §6, even for this
small subsystem.

Apply §6 now to (9), preserving the real and local opens of
§9.1. For (5) the degree is
$r=2d+q(2g_B-2)+2e(k-2)q$, so $B_r/d\to2+e$. This proves
the asserted prime bound. We obtain one degree-$d$ point
and its field $K=\mathbb Q(x)$, with $\lambda\ne0$.
All $w_i$ and the point of $B$ are defined over $K$ since
the abscissae are distinct. Formula (7) gives $u$, and (6)
now gives the drawing from any embedding as in §7.

### 9.3. The exact relation, and its mismatch with a linear cut

Let $T$ be the degree-$d$ divisor on $C$ of the projected
points. Push forward the divisor of (9) by $\rho$. With
$r=1+u$ as in (7), put
$$
   N=\operatorname{Norm}_{D/C}(H+\lambda G Z),\qquad
   W=\left(\frac{u^2}{1+u}\right)^k N .                       \tag{10}
$$
The norm is the field norm on rational functions. Since
$\pi^*O$ maps to the entire fibre at $u=0$ with multiplicity
one, $\operatorname{div}N=T-m[u=0]$ on $C$. The divisor
of $u^2/(1+u)$ on the line is $2[0]-[-1]-[\infty]$.
Hence $\operatorname{div} W=T-kI$. In particular this is a
nonzero rational relation, unique up to scalar by equality
of degrees. On the smooth affine cover, regular functions
are freely spanned over $\mathbb Q[x]$ by $w_S$. Each sign
projection preserves the pole bound, giving exactly the
basis $x^a w_S$ with $2a+|S|\le k$. In (10) the norm before
substituting $Z$ is a polynomial of degree $e$ in $Z$ over
$\mathbb Q(u)$, since base extension to $C$ preserves the
degree of $B$. Expanding and reducing the squares uses at most
$e$ of the last $k-2$ indices per term. The rational coefficients
in $u$ use only the first two. This gives the stated bound.

Clearing (1) would instead give
$$
          c\,w_{\{1,\ldots,k\}}+
          \sum_i a_i w_{\{1,\ldots,k\}\setminus\{i\}} .        \tag{11}
$$
It also belongs to $L(kI)$. Its characters have size at least
$k-1$, incompatible with (10) when $k>e+3$. Changing any
signs preserves these sizes. Evaluation in a basis of $K$ is
rational linear algebra, so its kernel commutes with extension
of scalars. This check rules out (11) **only at this generator
with these shifts**. No obstruction to moving the generator,
drawing (10) another way, or using several stages follows.

## 10. Collecting settings from different fields [proof-review]

The failed linear test in §9.3 used the **auxiliary** generator.
Instead seek one setting at a time for the **input** generator.
The test is whether they can come from unrelated fields and
whether a common square-class factor for each setting can be left
undetermined until its field is reached. If so, we need only
one projective square root instead of the $n+1$ independent
vectors in (6). This also tests an alternative to evaluating
the norm (10) by a single crossing.

**Theorem D.** For a separable input $f$ of degree $n\ge 2$
with a real root, Theorem C has the following variant with
$e=2^{n-1}$ in place of $2^{n(n+1)}$. In every sufficiently
large fixed $k$ we can give arbitrarily many fields with all
its arithmetic and relation properties, and mutually linearly
disjoint normal closures. The readout condition becomes
**any $n+1$ distinct embeddings collected across the list**,
allowing more than one from the same field. They give all
real roots of $f$. In particular, if a root is missing, even
over the entire list there are at most $n$ embeddings into
$P$. This also works across different $k$.

Take a rational translate $t=X+c_0$ in the input algebra $R$,
with the $t_i^2$ in its geometric slots distinct, nonzero and
of absolute value $>2$. Use in place of $B$ the curve over $u$
$$
       [v]\in\mathbb P(R),\qquad
       [v^2]=[1+ut^2]\quad\text{in }\mathbb P(R).             \tag{12}
$$
Use its smooth projective model. Over split constants it
adjoins the $n-1$ square roots of
$(1+ut_i^2)/(1+ut_1^2)$, $i>1$. The numerator zeros are
private, proving geometric integrality and the degree $e$.
There is no branch at infinity. At the common denominator
zero the inertia has order two, seen by dividing the ratios
by one of them. All branches have $|u|<1/2$. The mark
$(0,[1])$ is smooth and rational. Thus §§9.1–9.3 work verbatim
through (11), using the new $B$. Arrange also distinct $u$
values in a section. Pairs with equal $u$ move in at most
one dimension, with the finite nonseparated exceptions
already handled in §9.2. Hence $K=\mathbb Q(u)$ as well.
Repeating the construction avoiding the previous normal
closures makes the nonrational $u$ values disjoint across
fields. Choose $u>0$ on the real arc throughout.

After just one embedding we have the coefficients of a
representative $v$ and $v^2=\lambda(1+ut^2)$ in the input
algebra over the available field. The scalar $\lambda$ is
computable by division there and is positive by any real
slot. Thus $w=v/\sqrt{\lambda}$ is available without knowing
any input root. For $n+1$ such settings solve
$$
                 \sum_j c_j/w_j=0
$$
over the common available coefficient field in the rank-$n$
input algebra. The signed function
$\sum_j(\pm c_j/\sqrt{u_j})/\sqrt{Y+1/u_j}$
has an isolated zero at every desired value $Y=t_i^2$ for
the corresponding signs. Indeed the distinct private
branches preclude an identity for any nonzero vector of
weights. Section 2 reads this value by offsets, also when
the zero is multiple. Inverting the power basis of $t^2$
recovers the input. This uses the same linear algebra as
[Global Factors §8.3](Wall-Global-Factors.md#L903) with
independent projective settings. The only square root of a
common factor is taken **after** the embedding.

**One setting per center suffices.** Repeat (12) with different
rational translates $t=X+c_0$. For each center $-c_0$ allow an
arbitrary positive $u$ and projective solution over $P$. One
embedding from its family suffices to give this. With $n+1$
successful centers first discard any nonreal slots where
one of the $1+u_j(X+c_j)^2$ vanishes. This is just division
of $f$ by its gcd with the product over the available field.
It preserves every real root and only lowers the rank.
For the families above we can also exclude the finitely
many translations making some $t_i$ purely imaginary when
choosing the centers. Solve in the retained algebra
$$
          \sum_j a_j (X+c_j)/w_j=0,\qquad
          w_j^2=1+u_j(X+c_j)^2 .
$$
Use §7 with center $-c_j$, squared width $1/u_j$ and signed
weights $a_j/\sqrt{u_j}$. The derivative and the guard argument
there apply with $3j^2$ replaced by any positive squared width.
Distinct centers give disjoint nonreal branch pairs even if
all $u_j$ agree. The resulting isolated zeros now give $X$
itself at each real slot. Thus if the input has a missing
real root, **at most $n$ rational centers can work at all**.
For every other admissible center every point field constructed
for it in this section has **zero** embeddings into $P$.
It would suffice to force one such embedding for each prescribed
center, even with the choice of degree and field left free.
There is no need to recognize its normal closure.

**What is still needed.** A single good cut whose normal
field intersects one of these normal closures beyond the
sign field would give all $d$ embeddings at once by §8.
A weaker sufficient task is a supply of individual settings
from (12) in $P$ with no bound on their number. A rational
$u$ with all $1+ut_i^2$ positive at real slots does not
supply $[v]$ over the coefficient field. For example, taking
square roots independently in a splitting field already
uses the unknown slots. Nor does (10) give a graph of $Z$
in the PowerPoint rules. The curve (12) has a known point at
$u=0$, which cannot be used for the distinct positive settings.

## 11. Why even killing all ramification can miss the root [proof-review]

Here are two consequences of the local construction. They
distinguish the remaining global issue from ramification
control. Compare the inertia approach to unramified
extensions of [König, Neftin and Sonn](https://arxiv.org/abs/1901.03985).
The arguments here retain the fields carrying a prescribed
input.

First, given **any** totally real finite Galois extension
$E/\mathbb Q$, a drawable totally real $S_d$ splitting field
$A$ disjoint from $E$ can make $AE/A$ unramified everywhere
and completely split over all old ramified primes and any
finite list. Indeed use Theorem B with $k$ at least the
largest local degree of $E$ on this union, requesting one
copy of the corresponding completion. Since $A$ is normal
it contains that completion locally at every place above
the prime. Unramifiedness elsewhere persists under base
change. For the fields of Theorem A the full match in the
**same** degree already does this. In both cases
$\operatorname{Gal}(AE/A)=\operatorname{Gal}(E/\mathbb Q)$.

Second, for **any number $l$** of fields of §7 of one
sufficiently large degree $d$, we may arrange that the
compositum $E$ of their normal closures, of group $S_d^l$,
has this property over a single real **quadratic** base
for unramifiedness. Even splitting above every ramified
prime of the base holds over a real abelian base of degree
$4\operatorname{lcm}(1,\ldots,d)$, independent of $l$.
The bases can vary with the list. Both are inside $P$ by
[RealRoots](../../Pptc/Algebraic/Solvable/RealRoots.lean)
[Lean]. Here use §7 with free unramified specifications,
splitting at primes $\le d$ and at all earlier discriminants,
and with mutual disjointness. We do not require the $U_p$
for this second assertion. Thus inertia on $E$ at any
ramified prime $p$ is a single involution. Put $M$ equal
to the product of the field discriminants and take a fresh
prime $q_0\equiv1\bmod4$ split in $E$. The quadratic
$B_0=\mathbb Q(\sqrt{M q_0})$ is disjoint by ramification
at $q_0$ and kills all the tame inertia by base change.

For the splitting assertion put $a=\operatorname{lcm}(1,\dots,d)$.
Choose another fresh prime $q\equiv1\bmod 4a$ split in
$E B_0$ such that every $p\mid M$ has order $a$ modulo
the $(2a)$-th powers in $\mathbb F_q^\times$. To see existence,
adjoin $\zeta_{4a}$ and all $p^{1/(2a)}$ to $E B_0$.
At $p\mid M$ a generator of tame inertia multiplies this
one radical by a primitive $(2a)$-th root, fixing the other
radicals and roots of unity. Its square fixes $E B_0$.
Take the product of these squared elements and apply
Chebotarev. The order assertion follows by reducing the
Frobenius ratio on each radical, namely $p^{(q-1)/(2a)}$
of order $a$, also for a conjugate choice of Frobenius.
Let $T$ be the degree-$2a$ subfield of $\mathbb Q(\zeta_q)$.
It is real, totally ramified at $q$ and disjoint from $E B_0$.
Over each $p\mid M$ it supplies the unramified extension
of degree $a$. The residue degree of $E$ there divides
$a$ by the exponent of $S_d^l$. After this unramified
extension its remaining ramified quadratic is killed by
$B_0$, since every rational $p$-adic unit becomes a square
in the even unramified extension and inertia is a single
transposition in one factor. More explicitly, in that factor
the only ramified local field in the degree-$d$ algebra is
a rational ramified quadratic, and the other local factors
are unramified. At $q_0,q$ the field $E$ already splits.
Thus the claim holds for $B_0 T$ with the same full group.
None of these base changes gives an embedding of a degree-$d$
point field by local arguments alone.

## 12. Proof-step checks

[Exact script](scripts/WALL_local_sections.mjs), Node, one-hour
budget including the first checks in §0. The first block
checks the jets through order 12 over the integers with a
repeated-shift failure control, and the count, valuations
and tangent character used in §§4–5. In (2) use $k=6$,
$m_i=6^{2i},c=1,a_i=6^{k+1+i}$, a scaling of the real
test in §4. This checks the real argument only, independent
of the simultaneous congruences. Modulo $1000003$ the full
norm has all nonzero degrees $0,\ldots,192$, is squarefree
and has the predicted pole values [exact]. These nonvanishings
lift to characteristic zero. There is no group inference.

After (12) test the norm pushforward (10) independently on
the degree-two cover $z^2=(1+9u)/(1+4u)$, $O:z=1$, a split
input for the geometric test. Take
$H=7+(z-1)^{-2k}$ and
$G=(4z^2-9)(3z^2-8)/(z-1)^4$. The latter vanishes over
$\infty,-1$ as required. Multiply the two hidden signs, then
the remaining $k-2$ signs, then the four parameter values
of (7). Interpolate in $x$ and check further values, degree
and separability. A failed degree or interpolation would
challenge the normalization or sheet count in §§9–10.
Separately test the common-factor and distinct-center readout
in a nonsplit algebra. A nonzero residual would invalidate
the use of projective settings. These are checks of formulas
in the proof, never evidence of an embedding.

[Exact] The projected norm test also has every degree from
0 through 192 nonzero modulo $1000003$, passes eleven spare
evaluations, has no pole-value zero and is squarefree. Over
$\mathbb Q[X]/(X^2-2)$ take centers $-2,-3,-4$ and $v=17+X$.
For each $c=2,3,4$ the identity
$c v^2=\ell+17(X+c)^2$ has
$\ell=c(17^2+2)-17(c^2+2)>0$. Using $u=17/\ell$ absorbs
the remaining scalar in the weights. Both coefficients
of the cleared readout are zero, with three nonzero weights.
