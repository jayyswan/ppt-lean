# Prescribing Frobenius in the full offset reduction

2026-12-30 UTC · Codex (GPT-6) · Front 4 · [proof-review]

## 1. Which inputs suffice

Fix **any unbounded set of degrees**. At each such $d$, prescribe
independently at finitely many rational primes a rank-$d$ étale
algebra over $\mathbb Q_p$ of the following kind.

* At any prime allow an arbitrary product of unramified fields.
  Thus any partition of $d$ is allowed, including one inert prime
  of degree $d$, or complete splitting.
* At an odd prime one may instead include **one** ramified quadratic
  factor of either isomorphism type, with all other factors
  unramified.

Also fix any finite Galois extension to avoid per degree.
The following condition is equivalent to
$P_{\rm Alg}=\mathbb R_{\rm alg}$.

> In the chosen degrees every totally real degree-$d$ field of
> odd squarefree discriminant meeting those local specifications,
> with normal group $S_d$ and normal closure disjoint from the
> prescribed extension, has one embedding in $P_{\rm Alg}$.

In particular we can require **3 inert**, as used for the torsion
test in [Cyclic Torsion §5](Wall-Cyclic-Torsion.md). We may also
require $2$ inert and any finite list of other primes inert or
split, with no bound on the size of the list in terms of $d$.
This extends [Global Factors §§4–6](Wall-Global-Factors.md#L296)
for full $P$. We give the local argument and recheck the
specialization and readout below. No new claim for the unpointed
construction of [Squarefree Trinomials](Wall-Squarefree-Trinomials.md)
or the fields $M,M_8$.

**Test.** At a prescribed completion one degree-$d$ closed point
near the rational mark needs a *primitive* local parameter whose
conjugates satisfy the Abel equations. A split divisor gives no
such orbit. Test the first coefficients of a characteristic
polynomial on a subspace missing every proper subfield, then
deform the resulting tuple in the prescribed algebra. Failure of
primitivity would lose inertness. Failure of uniformity in $p$ or
the partition would lose the freedom to choose lists after $d$.
For the specialization, a second bad prime for both of the two
sections would invalidate the squarefree conclusion. See also
[the common test plan](Wall-Cyclic-Torsion.md).

## 2. Local lemma with a uniform degree threshold [proof-review]

Let $C/\mathbb Q$ be smooth, projective and geometrically integral
of genus $g$ with a rational point $O$. At each prime and for
each of the above algebras $A$ of sufficiently large rank $d$,
$|dO|$ has a simple local member with point algebra $A$, arbitrarily
near $O$ in all slots. A threshold depending only on $g$ suffices.
For genus zero use any primitive element in $A$ scaled close to
zero in a local coordinate on the line. Otherwise put
$$
                r=2g-1,\qquad R=r(r+1)/2.
$$

### 2.1. One large orbit

In the unramified extension of $\mathbb Q_p$ of degree
$l\ge L=4(R+r+2)$ there exists an integral element with all
$l$ conjugates distinct and the first $r$ power traces zero.

Work first in $\mathbb F_{p^l}$. Choose a vector subspace of
dimension $R+1$ meeting each proper subfield only in zero. Given
a partial space of dimension $i\le R$, exclude its sum with
each proper subfield. The union has size at most
$l p^{\lfloor l/2\rfloor+i}<p^l$, since $l\le 2^{l/4}$ for
$l\ge16$, and $R<l/4$.
The greedy construction therefore works.

The first $r$ nonleading coefficients of the characteristic
polynomial of multiplication on the whole field are homogeneous
polynomials of degrees $1,\ldots,r$ on this space. Their common
zeros include a nonzero vector by Chevalley–Warning. Indeed the
sum of the product of one minus each $(p-1)$st power counts zeros
modulo $p$, and every monomial has some exponent below $p-1$.
The vector generates, so its characteristic polynomial is
irreducible and separable. Lift that polynomial to a monic one over
$\mathbb Z_p$ keeping the first $r$ coefficients **exactly zero**.
Its roots generate the unramified extension and are distinct even
modulo $p$. Newton's identities give the trace equations over
$\mathbb Q_p$. Imposing the coefficients before lifting avoids
division by a nonunit in characteristic $p$.

### 2.2. Short orbits

We recall the split construction to make uniformity explicit.
There is a bound $b(r)$ independent of $p$ for a list of at most
$b(r)$ rational $p$-adic numbers with power sums zero through $r$
and at least $r+2$ distinct entries.

For $p>r+2$ apply the same polynomial counting argument to the
power sums in $R+1$ variables modulo $p$. Concatenate $r+2$
scaled copies of a nonzero solution, giving one marked entry
$r+2$ distinct nonzero residues. The derivative columns at
distinct entries are $(a v^{a-1})_{1\le a\le r}$, so there is a
unit minor and Hensel lifting preserves the marked residues.

For each of the remaining primes repeat the block $1,\ldots,r$
a total of $p^{2v_p(\Delta)+2}$ times, where $\Delta$ is its
nonzero derivative determinant. Use Hensel lifting in the first
block, since the sums have valuations greater than $2v_p(\Delta)$.
There remain at least three unchanged blocks. These give rank
$r$ after deleting any two slots. On the smooth local solution
space this permits independent motion of each pair by compensating
in other slots. Thus an arbitrarily small perturbation separates
all entries. Take the maximum of these finitely many lengths and
the large-prime length.

### 2.3. The prescribed algebra

We first need a vector $v\in A$ solving
$$
                 \operatorname{Tr}_{A/\mathbb Q_p} v^a=0,
                            \qquad 1\le a\le r,                   \tag{1}
$$
with derivative still surjective after deleting any two geometric
slots. If an unramified factor has degree at least $L$, use §2.1
there and zero elsewhere. Otherwise for $d>2+b(r)\sum_{l<L}l$
there are at least $b(r)$ factors of the same unramified degree.
Put the scalars of §2.2 in these factors and zero elsewhere.
Multiplying all the sums by their common degree leaves (1) valid
even when that degree is divisible by $p$. In both cases the
Vandermonde calculation over a splitting field gives the claimed
rank. The optional ramified factor needed no separate solution.

Use a rational local parameter $s$ at $O$. In local logarithm
coordinates on the Jacobian the Abel map $P\mapsto[P-O]$ has
series $F_i(s)=s^{e_i}+O(s^{e_i+1})$ with
$1\le e_1<\dots<e_g\le r$. Indeed integrate the invariant
differentials near the identity, where the logarithm is additive
and injective on a small subgroup. Their pullbacks are all regular
differentials. Row reduction by order and the degree $2g-2$ of
the canonical divisor give these exponents. This works in
characteristic zero after shrinking the disk even at bad primes.

Take $s=\epsilon v$ in $A$. Solve the $g$ analytic equations
$$
          \epsilon^{-e_i}\operatorname{Tr}_{A/\mathbb Q_p}
                    F_i(\epsilon v)=0
$$
for sufficiently small nonzero $\epsilon\in\mathbb Q_p$. At zero
these are a subset of (1). Surjectivity is over $\mathbb Q_p$
since it holds after splitting, so the implicit function theorem
applies in a rational basis of $A$. All the deletion ranks persist.
For any two geometric slots their difference has nonzero derivative
on the solution space after scalar extension, since both may be
varied freely there. Hence at least one rational coordinate of
that difference in the splitting field has nonzero derivative on
the rational solution space. Each equality is avoidable on a dense
open of a small local ball. Avoid the finitely many equalities.
This last step matters when several values were initially zero or
several factors carried scalars.

All geometric parameters are now distinct, so they generate $A$.
The resulting simple divisor has Abel sum zero by injectivity of
the logarithm on the small subgroup in a common splitting field.
It belongs to $|dO|$ over $\mathbb Q_p$, also seen by solving the
linear vanishing conditions in that linear system. This proves the
lemma.

## 3. From local divisors to one field [proof-review]

Fix a real open arc on the component of $O$ and a nonconstant
rational function $u$ on $C$. For every sufficiently large $d$
we claim that a single degree-$d$ point can satisfy §1, lie with
all conjugates on the arc, avoid any given finite set and have
$u$ finite with distinct conjugate values. The threshold is
independent of the local specifications and the field to avoid.

For the real condition, sums of $g$ Abel images from the arc
contain a ball in the identity component of the real Jacobian.
Indeed evaluations of regular differentials on the arc span the
dual, so a suitable tuple is submersive. A sufficiently large
sum of the ball covers this compact connected torus by lifting
to its real vector space. To achieve zero sum reserve three
submersive blocks, pad for any residue modulo $g$ and compensate
by the large sum. These blocks allow pairwise separation just
as in §2.2. For $g=0$ choose the points directly.

Here are the details ensuring all finite primes work simultaneously.
Take $d\ge 2g+3$ also above the local and real thresholds. Include
2, prescribing splitting there if unspecified. At an extra odd
prime unramified in the field to avoid and outside the given list
prescribe one ramified quadratic and $d-2$ linear factors.

1. By approximation in $|dO|$ choose a rational section $s_0$
   meeting all the prescribed open conditions. A simple divisor
   with given point algebra persists locally. In a common finite
   splitting field each simple point lifts uniquely in a small
   disjoint disk, so Galois permutes the points in the same way.
   We can avoid the forbidden points, poles and coincidences of
   $u$ by a Zariski open condition. Pairs of distinct points with
   the same $u$ vary in dimension at most one and give two
   independent vanishing conditions by Riemann–Roch.
2. Away from the listed primes, the splitting field of the zero
   divisor of $s_0$ ramifies at only finitely many primes. Require
   $s_1$ to split simply at each of **these** by §2 at the very
   same degree. Choose $s_1$ by approximation, avoiding the zeros
   of $s_0$ and making the pencil have at most one double zero
   and no higher zero in any geometric member. Indeed three
   conditions at a moving point or four at two moving points
   cost at least two after allowing the points to move. Both
   assertions use length at most four, independent by
   $d\ge2g+3$. Their bad locus is contained in a closed set of
   codimension at least two disjoint from the simple $s_0$
   (allow coalescence of the two doubles to a quadruple).
   A general line through $s_0$ misses it.
3. The pencil gives a finite degree-$d$ map to the line. Outside
   a finite exceptional list it extends over a smooth projective
   curve model with the same geometric fibre multiplicity bound.
   This follows by spreading out the map and the empty incidences
   of the preceding step. Include all listed primes and those
   ramifying for $s_0$ in the exception list. At the prescribed
   places and infinity take parameters near $s_0$. At the other
   exceptions take parameters near $s_0$ if its algebra is
   unramified, near $s_1$ otherwise. Thus the additional primes
   introduced by $s_1$ or the pencil are covered. Apply
   [Hilbert irreducibility with weak approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
   to get one irreducible fibre, avoiding the finitely many
   failures of the open conditions in step 1.
4. At any remaining prime, inertia can only permute points
   reducing to the same geometric point. The finite flat fibre
   over the strictly henselian local ring splits into factors
   of ranks the residue multiplicities. Here flatness follows
   from the relative degree-$d$ Cartier divisor on the smooth
   curve with finite fibres. Thus the only possible nonidentity
   inertia permutation is a transposition. The same holds at
   the prescribed ramified primes by the specified local algebra.
   All ramification is tame, each such exponent is one and 2
   is unramified. This concerns the field discriminant alone.
5. Inertia groups generate the normal group, since their normal
   closure has unramified fixed field, trivial by Minkowski.
   Transitivity and generation by transpositions give $S_d$
   by the connected graph of their edges. In the intersection
   with the prescribed Galois field the transposition at the
   extra prime acts trivially. Its conjugates generate $S_d$,
   so the intersection is trivial. This argument allows the
   prescribed field to ramify at other primes where ramification
   was requested.

## 4. The full-toolkit implication [proof-review]

For clarity we verify the part of
[Global Factors §3](Wall-Global-Factors.md#L206) needed here.
Start with any monic separable rational input of degree $N$ having
a real root. In its presented algebra take $t=X+c$ for a rational
translation and put
$$
     y=ut+u^2t^2,\qquad w_j^2=(y-j)^2+3j^2,\qquad 1\le j\le N+1.
$$
Over split constants each radical has four distinct branch values
in $u$. Indeed the roots of $(V+V^2-j)^2+3j^2$ are simple, nonzero
and disjoint between different $j$. Divide by each input slot
$x_i+c$, excluding zeros and the finitely many translations causing
collisions. They are finite exclusions since equality for all $c$
would give the same root and the same slot. The product of all
radicands can be tested for degree and squarefreeness by norms.
The independent private zeros give a geometrically integral
curve. It has the smooth rational mark $u=0,\ w_j=2j$. On a
sufficiently small punctured real arc all slots of $y$ are distinct,
since their first derivatives at zero are the distinct slots of $t$.

Apply §3 in a sufficiently large allowed degree. The field of the
point is generated by $u$, and by hypothesis **one** embedding
is available. The $w_j$ are given in the input basis over that
field, before reading any input root. Solve the $N$ linear equations
$$
                       \sum_j c_j(y-j)/w_j=0
$$
for a nonzero vector. At every real slot pick the corresponding
signs in the radical sum. The signed analytic function of the
slope $Y$ has a zero there. It is nonconstant since continuation
around a private branch point flips one nonzero summand.

To check the endpoint, on a small closed rational interval of
slopes put $n(Y)=(Y,-1)/\sqrt{1+Y^2}$ and
$$
 h_j(Y)=\frac{(Y-j,\ j(Y-j)-3j^2)}{\sqrt{(Y-j)^2+3j^2}},
 \qquad Z=\sum_j a_j h_j
$$
with signed weights $a_j=\pm c_j$. Start from a cropped lower
circle $G n$. The derivatives of $h_j$ are
$3j^2(1,Y)/((Y-j)^2+3j^2)^{3/2}$. Choose $G$ so large that
every guarded partial sum has strictly increasing first
coordinate. Pull back by the inverse of the matrix with rows
$(1,0),(j,\sqrt3j)$, offset by $-a_j$, and restore the matrix.
The pulled-back tangent is a positive multiple of
$(1,(Y-j)/(\sqrt3j))$, so the operation adds $a_jh_j$.
Every predecessor is a whole regular injective arc. Remove the
guard by the offset $+G$ from $W=Gn+Z$.
These are [the actual offset hypotheses](../../Pptc/Defs.lean#L438)
[Lean], with [Front 5 §1.10](ledger/FRONTS/engines-and-ppt-primitives.md#L258)
for the frames.

The isolated vertical zero reads $D=Z(y_i)$. The circle of radius
$G$ about $D$ isolates $W(y_i)$ locally, since constant distance
would force $W-D=Gn$ by the tangent and continuity, making $Z$
constant. Shrink the rational interval and redraw if needed.
The signed slope is recovered from $W(y_i)-D$ by taking minus the
first coordinate divided by the second. Express $X$ in the basis
of powers of $y$ by linear algebra and evaluate. This proves §1.
The choice of the field and witnesses can also be made by
enumeration with exact tests in number fields. The argument gives
no construction of its missing embedding.

This proof uses only isolated readings. The stronger generic
claims about simple factors and weights in the source are separate. The local argument uses a rational mark.
An arbitrary signed divisor of degree one does not provide that
mark over every prescribed completion.
