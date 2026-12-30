# What can two independent helper equations cancel?

2026-12-28 UTC · Codex (GPT-6) · Front 4, full $P$ · [proof-review]

## 0. Mechanism and test

Try to force [Elliptic Shifts §6, (10)](Wall-Elliptic-Shifts.md)
(ES) by letting two independent helpers carry the same nonzero
quadratic character. The suggested source of equality is a
single twist from the given input field $K$, chosen before
either helper. The alternative is a genuinely joint character
which appears only in the compositum. Determine whether the
second possibility exists, and whether the first requires an
unbounded supply of twists even with the generator fixed.
If both survive, the two-field class group matters. If neither
survives, separate the tests over the two small fields and
determine whether local choices can eliminate all nonzero
matches. Test the group gluing and the polynomial identity
behind the bad primes exactly, with a one-hour limit. No
search over fields or helper parameters.

**Outcome for symmetric inputs.** For odd helper degree the comparison is exactly
two individual projective successes. For even helper degree
in ES §6 it is exactly a match of two twists from $K$. At
a fixed symmetric input and generator there is a computable
finite list of possible twists, independent of both helper
parameters. Only finitely many pairs can succeed. Further
allowed local choices can force every match to be trivial.
This last statement does **not** force a match to exist.

## 1. Descending the comparison [proof-review]

Let $K=\mathbb Q(Y)$ be totally real of degree $n\ge9$,
$N$ its normal closure. Use two helpers of degree $k$ in
ES (5), fixing $Y$ in both. Write $J_t=\mathbb Q(t)$,
$J_v=\mathbb Q(v)$, $B$ the compositum of their splitting
fields. Assume the joint group over $N$ is $S_k\times S_k$.
Thus $B$ is disjoint from $N$ and we can permute the two
orbits separately. Put
\[
  d_t=t^{n\bmod2}(Y+t),\qquad d_v=v^{n\bmod2}(Y+v).
\]
Use ES (7), so both relative norms of each $d$ to its two
constituent fields are squares. Write $[a]_L$ for the square
class in a field $L$. The comparison is
\[
                 d_t d_v\in B^\times(KB)^{\times2}.            \tag{1}
\]

First (1) descends with the scalar to $J=J_tJ_v$.
Indeed write $d_td_v=bw^2$ with $b\in B^\times$. Expand
$w$ in a rational basis of $K$ over $B$. Every automorphism
of $B/J$ acting trivially on $K$ multiplies $w$ by a scalar
in $B$: the square of the ratio is in $B$, and $KB/B$
has no quadratic subfield when $n$ is odd or the target
group contains $A_n$. Under either of these hypotheses the
coefficient ratios therefore lie in $J$. For the even-$n$
statements below assume the alternating action. Dividing by
one nonzero coefficient proves the descent.

**Odd $k$.** Norm from $KJ$ to $KJ_t$. The class of $d_t$
survives and that of $d_v$ disappears by ES (7). Thus
$d_t\in J_t^\times(KJ_t)^{\times2}$, and likewise for $v$.
Conversely those two tests imply (1). This includes every
even $n$ in ES. For odd $n$, taking the norm down to the
individual helper field forces each projective scalar to be
square. This argument uses the odd norm principle also present
in [the second audit §3](Audit-Reciprocal-Lift-Second.md).

**Even $k$.** Now $n$ is odd by ES (5). Taking the norm to
$J$ in the descended comparison and using ES (7) shows
$[d_t]_{KJ}=[d_v]_{KJ}$. We claim the precise criterion is
\[
      [d_t]_{KJ_t}=[c]_{KJ_t},\qquad
      [d_v]_{KJ_v}=[c]_{KJ_v}\quad\text{for some } c\in K^\times.
                                                                    \tag{2}
\]
Sufficiency is immediate. Necessity is the following lemma.

**Gluing lemma.** Let the absolute Galois group $G$ of $K$
act on the two helper orbits, with quotient
$S_k\times S_k$, $k\ge3$, and kernel $U$. Let $H_t,H_v$
be the inverse images of the respective point stabilizers
(each leaves the other factor free). Two quadratic characters
on $H_t,H_v$ agreeing on $H_t\cap H_v$ extend to one character
of $G$.

*Proof.* Write the characters additively as $\chi_t,\chi_v$.
Their common restriction $\lambda$ to $U$ is invariant under
both stabilizers and hence under $G$. Write $A,B'$ for the
inverse images of the first and second full factors respectively.
Thus $A\subset H_v$, $B'\subset H_t$, $AB'=G$.
For $a\in A,b\in B'$ the commutator lies in $U$, and
$\lambda([a,b])$ is a bilinear pairing of the two factors
into $\mathbb F_2$. Indeed modulo $\ker\lambda$ the image of
$U$ is central, so the usual commutator identities give
additivity and independence of the lifts. It vanishes for
$a\in A\cap H_t$, by applying $\chi_t$ to the commutator.
Such $a$ project onto a subgroup containing a transposition.
Since all transpositions are conjugate and generate the first
factor, the pairing vanishes everywhere. Hence
\[
                 \chi(ab)=\chi_v(a)+\chi_t(b)
\]
is multiplicative in sign notation. It is well defined by
agreement on $U$, continuous by finite index and continuity
on $U$, and extends both characters by agreement on the
intersection. Uniqueness follows from generation. Apply this
to the characters of the two square roots to obtain (2).
$\square$

The class $[c]_K$ is unique even from one successful helper.
Indeed $KJ_t/K$ has no quadratic subfield, since a point
stabilizer of $S_k$ contains odd permutations. Also
$N_{K/\mathbb Q} c$ is square by norm to $J_t$ and the
same argument over $\mathbb Q$. Positivity at all embeddings
follows from the totally positive data. The gluing lemma
itself needs neither the norms nor the ES pencil.

## 2. A finite list before choosing either equation [proof-review]

Assume $n$ odd, $k$ even, the target group contains $A_n$,
and use ES (6). Require the ES local preparation so all finite
valuations of $d_t,d_v$ are even. Only this evenness is used
until §4. We show that a class descending from **one** such
helper in (2) has even valuations outside a fixed finite list.
This addresses the possibility that varying the discriminant
of the helper makes the list grow.

Let $D(Z)=\prod(Z-Y_i)$, $H(Z)=Zh(Z)^2$ as in ES, and
form the multiset $\mathcal R$ of the $2k$ roots of $DH$,
including multiplicities. For each division into two sets of
size $k$ take the difference of the two sums. **None is zero.**
Each part contains at least one target slot since $k<n$.
A zero would give a rational relation
$\sum\epsilon_iY_i\in\mathbb Q$ with signs of both kinds.
Apply a three-cycle on two like signs and one unlike sign
and subtract to equate two distinct roots. All extra roots
of $H$ are rational.

Take a finite set $S$ containing $2$, the primes dividing $k$,
all denominator primes of $D,H,R_*,E$, and all primes where
any difference just described is not a unit. This is
computable, for example by taking the product of the squares
of all the differences, with all roots integral away from $S$.
Enlarge $S$ by the fixed bad primes of ES §4 if desired.

**Odd ramification index.** For every rational prime $q\notin S$
and every nonzero rational $u$ defining a helper, at least
one completion of $J_t$ over $q$ has odd ramification index.

* If $u$ is integral at $q$, put $a=u^{2k}$. The reduction
  of $G_a=(R_*+a/2)^2-DH$ over the algebraic residue field
  cannot be a square, including zero. Otherwise for a square
  root $W$ of degree at most $k/2$ we have
  \[
            DH=(R_*+a/2-W)(R_*+a/2+W).
  \]
  The monic degree-$k$ factors have identical coefficients
  of degree $k-1$, since $k/2<k-1$. This gives a forbidden
  division of $\mathcal R$ in the residue field. Hence some
  finite geometric residue root has odd multiplicity, even
  if the leading coefficient has disappeared. Over a finite
  unramified field splitting the reduction, the corresponding
  root cluster has that many members counted with multiplicity.
  This follows by Hensel factorization of the primitive binary
  form, separating infinity as well (move an unused residue
  point to infinity first). Some local factor has odd degree
  there, hence odd ramification index already over $\mathbb Q_q$.
* If $u$ is nonintegral, the rescaled polynomial
  $4G_a(-u^2T)/u^{4k}$ reduces to $1+4(-T)^k$ with distinct
  roots. Thus every factor is unramified.

An odd **residue degree** is not asserted in either case.
After any base change to $K_{\mathfrak q}$ one can still find
a factor of odd ramification index. Indeed first make the
unramified base change in the preceding proof, further enlarging
it to split the maximal unramified part of the chosen local
factor. An odd-degree factor over that field still has some
odd-degree factor after extending scalars to its compositum
with $K_{\mathfrak q}$. The latter compositum is unramified
over $K_{\mathfrak q}$. In (2) the valuation of $c$ upstairs
is even, so the valuation at $\mathfrak q$ is even too.

It follows that the possible twists belong to
\[
  \{[c]_K:\ v_{\mathfrak q}(c)\equiv0\bmod2
                 \text{ for }\mathfrak q\nmid S\}.
\]
This is finite and computable from the $S$-units modulo squares
and the 2-torsion in the $S$-ideal class group. Indeed take
the square root of the principal ideal away from $S$, choose
a representative of its class and divide by the square of a
principal ideal to leave just the representative squared.
The remaining ambiguity is an $S$-unit. Retain only positive
classes of square norm. The tests in (2) now run **separately**
over $KJ_t$ and $KJ_v$ against this same list.

## 3. Only finitely many matching pairs at a fixed generator [proof-review]

Fix $Y$ with target group containing $A_n$. In odd helper
degree use §1 and put $c=1$. In even helper degree use §2,
once for each of finitely many twists. Let $c_i$ denote the
images in $N$. In either case success gives an $N(t)$-point
at $T=t$ on the smooth completion of the curve
\[
         w_i^2=\frac{c_1}{c_i}\frac{Y_i+T}{Y_1+T},
                   \qquad 2\le i\le n.
\]
In the projective case the common scalar cancels. In (2)
the common $t$ cancels. The degree over $N$ is at most $k$.
The same applies to $v$.

Recall the fixed-slot proof in
[the second audit §4](Audit-Reciprocal-Lift-Second.md).
The cover has geometric degree $2^{n-1}$ by private zeros.
Each individual sign flip fixes $2^{n-2}$ geometric points
above its private branch value. A pencil changed by this
flip agrees with its translate at those points. Their
coincidence divisor has degree twice the pencil degree.
A pencil invariant under all flips factors through $T$.
Thus geometric gonality is at least $2^{n-3}>2k$ in the
entire range. By [Frey's consequence of Faltings](https://www.maartenderickx.nl/slides/sporadic_points.pdf#page=9)
there are only finitely many such points. Equivalently,
infinitely many effective rational divisors of a fixed degree
$j\le k$ would give infinitely many classes in the Abel image
by the gonality bound. Mordell–Lang gives a positive-dimensional
abelian translate there. Adding representatives of opposite
points would give a moving divisor of degree $2j$ in a single
class, which the same bound forbids.

At each fixed $t$ the equation $G_a(-t)=0$ is quadratic in
$a$ with nonzero leading coefficient. Hence there are only
finitely many rational parameters $u$ and only finitely many
pairs. The conclusion for the even-degree comparison is
stronger than generic failure in
[Governing Field Lemma 1](Wall-Governing-Field.md).
The finite twist list is effective. This proof does not
enumerate the finitely many points on its curves.

## 4. What the local choices can actually force [proof-review]

For even $k$ let $L$ split $1+4(-T)^k$. It is solvable, so
$K$ and $L$ are linearly disjoint. Indeed $K$ has no proper
intermediate field by the alternating action and its normal
closure cannot be contained in $L$. For each nontrivial
class $c$ on the filtered list, $c$ stays nonsquare in $KL$.
Otherwise its quadratic extension over $K$ would be the base
change of a quadratic subfield of $L$ by disjointness.
Thus $[c]_K$ would be rational. Its norm is square and $n$
is odd, which would make it trivial.

Choose a rational prime outside $S$ splitting completely in
$L$ with a degree-one place of $K$ where $c$ is nonsquare.
Such primes exist by [Chebotarev](https://math.ucla.edu/~sharifi/notes/algnum-ch07.html):
in a normal closure take an automorphism fixing $KL$ and
negating $\sqrt c$, and a prime with this Frobenius. Avoid
ramification and the support of $c$. The restriction fixing
$K$ gives the degree-one place. This step can be performed
by a terminating prime search.

Add those primes to the prescribed list of ES §4 for just
the first helper. Require $u$ sufficiently large locally.
At each added prime the rescaling in §2 gives complete
splitting by Hensel and ES makes $d_t$ locally square.
This contradicts (2) for the associated nontrivial $c$.
There is no circularity: §2 bounded the support **for every**
$u$, before adding these primes. The extra open conditions
are compatible with the independence and real interval in
ES §3 whenever its specialization hypotheses hold. One may
also use its §7 congruence procedure.

Thus in this preparation (1) holds exactly when both $d$'s
are squares in their respective fields. For odd $k$ use §1
directly, with the individual projective variant for even $n$.
One cannot use blind local matching to turn two nonzero
characters into an automatic success. Keeping a nontrivial
twist in play requires **omitting** its detecting prime from
this preparation. This does not say such a twist occurs.

## 5. Endpoint and limits [proof-review]

For a common twist, conjugate the two witnesses over $K$
independently. All $2k$ classes then agree up to helper
scalars, with $c$ cancelling in each ratio. The real
min–max change of [ES §6](Wall-Elliptic-Shifts.md) supplies
$2k-2$ positive forms and recovers $Y$. For its remaining
crossing see [Nearby Poles](Wall-Nearby-Poles.md) and the
degree check in ES §5. In actual remaining degree $n'$ the
placement polynomial $T^{n'-3}(T^2-a'T+b')$ has possible
nonzero degrees $n'-1,n'-2,n'-3$, unless the line kernel
already works. Each helper $G_a$ may need every degree
$0,\ldots,k$, with leading coefficient $a\ne0$. The
[degree-ten rule](../../Pptc/Algebraic/Decic/AllDecics.lean)
[Lean] covers $k\le10$, otherwise the smaller totally real
equations still need construction. No helper or root is
claimed to have been acquired here.

Moving $Y$ with the two equations changes the prime list of
§2. The descent of §1 is independent of that issue, but gives
no supply of simultaneous solutions. The proof does not handle
entangled helper actions or infer a conclusion for real closedness.

## 6. Exact controls

[Replay](scripts/WALL_helper_comparison.py) [exact] uses only
the Python standard library. The central extension of
$S_k\times S_k$ with cocycle
$\operatorname{sgn}_2(y)\operatorname{sgn}_2(x')$ for inputs
$(x,y),(x',y')$ tests the commutator step. At $k=2$ the
central coordinate gives agreeing stabilizer characters
without a common extension. At $k=3$ the mixed commutator
is already visible on a stabilizer. The polynomial test
uses the multiset $0,1,1,3,5,\ldots,19$ modulo 211, including
the duplicated site of $h^2$. It checks the exclusion for
all residue values of $a$ including zero, then a separate
planted square and its nonsquare scalar multiple. This
tests geometric squareness even when the degree drops.
No class group calculation, density claim or actual input
acquisition is part of the checks.
