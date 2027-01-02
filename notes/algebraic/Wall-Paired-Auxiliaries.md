# What the auxiliary field must do in a paired sine crossing

2027-01-02 UTC · Codex (GPT-6) · Front 5 · Full $P$

## Main result. How much of the input must enter the generator?

**Theorem A [proof-review].** Let $K$ have degree $n$ and
split completely at 2. Use a nonzero Laurent equation
with at most five terms and **arbitrary frequencies**.
Suppose that on distinct nonzero roots it reads out all
$n$ conjugates of a generator of $K$ by a rational map
of degree $r\ge1$. With $k=\lceil\log_2(2r)\rceil$,
$$
                         n\le128r(1+k).                     \tag{A}
$$
Two distinct lifts for every slot halve this bound. There
is no limit on unused roots, on the coefficients of the
equation or readout (even complex), or on the Galois group
of $K$. This supersedes the frequency restriction in
[Paired Readouts, Theorem D](Wall-Paired-Readouts.md)
on this split class. The argument uses neither the
comparison of charts nor the common-zero estimate there.

**Changing the generator over an auxiliary.** Suppose
$[FK:F]=n$ and the output of the degree-$r$ map now
generates $FK$ over $F$. Allow arbitrary arithmetic to
recover the original input from it. Write the output as
$$
           x=\sum_{j=1}^d a_j e_j,\qquad a_j\in F,\ e_j\in K .
$$
Then, provided all $n$ slots occur on distinct roots,
$$
                  n\le32r(1+k)(d+1)2^d.                    \tag{B}
$$
Again two lifts halve the bound. More generally a quotient
of two such sums with a common list of $d$ elements $e_j$
allows $d$ in place of $d+1$ in the factor $D2^{D-1}$
below. A denominator can be important since field inversion
can increase the number of summands. The auxiliary need
not be solvable or even algebraic. For an actual readout
defined over the settings with all embeddings extending,
the slots are automatic. Here the conjugates over $F$ are
indexed by the embeddings of $K$.

**Even without a short map**, consider a quadratic extension
$F(t)/FK$ from a two-sine crossing, as in (1) below.
Write $t^2-u t+v=0$ over $FK$. Expand $1,u,v$ in a
common list of $D$ elements of $K$ with coefficients in
$F$. Then
$$
                         n\le96 D2^{D-1}.                   \tag{C}
$$
Thus a pair whose sum and product involve few independent
input elements cannot work universally. The proof also
allows a common projective rescaling of the three
coefficients by any nonzero element of $FK$. This is a
restriction on how the input and auxiliary are combined,
independent of the degree of the final arithmetic formula.

### Proof of A–C

Embed the finitely generated field of all data into
$\overline{\mathbb Q}_2$. This is possible even with
transcendental settings by sending a finite transcendence
basis to algebraically independent 2-adic numbers, then
extending algebraically. All images of elements of $K$
are in $\mathbb Q_2$ because of splitting. Write $v(2)=1$.

At most four valuations occur among nonzero roots of
the five-term equation by the Newton polygon. Treat one
level at a time. Divide the arguments by a chosen root
of that valuation and make the same substitution into
all equations. Our marked arguments $w$ are now units.
For each, suppose there is a nonzero polynomial $H_w$
of degree at most $r$ vanishing there, with its coefficient
vector in a **common $\mathbb Q_2$-space of dimension $D$**.

For (A), use numerator minus the conjugate value times
denominator. Only two coefficient vectors are needed.
For (B), substitute the sum for the value. Its coordinates
$e_{j,i}$ at each slot are in $\mathbb Q_2$ so $D\le d+1$.
Clearing a common denominator for a quotient gives the
stated variant. For (C) substitute $t=(z-1)/(i(z+1))$
into the quadratic and clear denominators. This is a fixed
linear transformation on coefficient triples followed
by a common change of scale in $z$, so the $n$ resulting
quadratics lie in a space of dimension at most $D$ and
vanish on the $2n$ marked roots.

**Counting coefficient classes.** Write $\nu(H)$ for
the minimum coefficient valuation. Multiply each vector
by an integral power of 2 to put
$0\le\nu(H)<1$. In a space of dimension $D$ these
normalized vectors have representatives $H_0$ in at most
$D2^{D-1}$ classes such that
$$
           \nu(H-H_0)\ge \nu(H_0)+1 .
$$
Indeed $\Lambda_s=\{H:\nu(H)\ge s\}$ is a full
$\mathbb Z_2$-lattice, by equivalence of norms in finite
dimension, and $\Lambda_{s+1}=2\Lambda_s$. The jumps
of the filtration from $\Lambda_0$ to $\Lambda_1$ have
positive dimensions $d_s=\dim_{\mathbb F_2}
(\Lambda_s/\Lambda_{>s})$ summing to $D$, by taking
subspaces modulo $\Lambda_1$. At the jump $s$ there are
$2^D-2^{D-d_s}\le d_s2^{D-1}$ classes of exact value $s$
modulo $2\Lambda_s$. Sum over the jumps.

**Counting arguments per class.** Put
$[a]_0^1=\max(0,\min(1,a))$ and allow $v(0)=+\infty$.
For any marked $w$ assigned to $H_0$ we have
$v(H_0(w))\ge\nu(H_0)+1$. Factor $H_0$ over the valued
field. By multiplicativity of the Gauss norm this implies
$$
                 \sum_{\beta}[v(w-\beta)]_0^1\ge1,          \tag{D}
$$
where $\beta$ ranges over its unit roots with multiplicity.
Indeed nonunit roots contribute zero after subtracting
the coefficient valuation. Truncation at 1 preserves the
lower bound. Set $\delta=2^{-k}\le1/(2r)$. Removing
distances up to $\delta$ costs at most $r\delta\le1/2$
per marked argument.

For **each** unit $\beta$ the whole sparse polynomial
can contribute at most $4+4k$ to the remaining sum over
$w$. To see this, clear its negative powers, translate the
variable by $\beta$ and write $\sum c_j U^j$ in $U=w-\beta$.
Normalize the first $s$ coefficients to have minimum
valuation zero, $s\le5$ the number of terms before
translation. By [Sine Audit §4.1, (6)](Audit-Sine-Settings.md)
[proof-review], valid also at this unit center,
$$
       v(c_j)\ge-\sum_{a\ge1}\min(4,\lfloor j/2^a\rfloor)
                  \ge -4k-j/2^k .
$$
Consequently $G(b)=\min_j(v(c_j)+jb)$ has $G(1)\le4$
and $G(\delta)\ge-4k$. Factoring the translated polynomial
and taking the Gauss norm at each radius gives
$$
 \sum_{\text{all roots }w}
    \big(\min(1,v(w-\beta))-\min(\delta,v(w-\beta))\big)
                  =G(1)-G(\delta)\le4+4k.
$$
Every summand is nonnegative. This counts the total
remaining contribution in (D), including the case
$w=\beta$. Summing first over the at most $r$ unit roots
of $H_0$ gives at most $8r(1+k)$ marked arguments per
class. Four levels give
$$
        \#\{\text{marked arguments}\}\le32r(1+k)D2^{D-1}.
$$
This proves all three assertions. In particular (C) uses
$r=2$ and counts *both* lifts.

### A linear cost for changing the generator [proof-review]

There is a stronger bound when a single rational generator
$y$ of $K$ parametrizes the readout. Let $y_i$ be its $n$
conjugates. Suppose each slot has a marked root $z_i$ of
the sparse equation satisfying
$$
                    H(y_i,z_i)=0,\qquad
             \deg_Y H\le m,\quad \deg_Z H\le r ,
$$
where $m,r\ge1$, $H(y_i,Z)$ is nonzero and the marked
roots are distinct. All coefficients may be complex.
Then
$$
                    n\le32(12m-2)r(1+k).                    \tag{E}
$$
As before count both lifts when present. In particular
if the quadratic giving the two half-angle lifts has
projective coefficients of degree at most $m$ in **any**
rational generator of $K$, then
$$
                         n\le96(12m-2).
$$
This allows arbitrary frequencies and postprocessing.
For a degree-$r$ rational readout of a new generator
$x=U(y)/V(y)$ over the settings, use
$H(Y,Z)=V(Y)A(Z)-U(Y)B(Z)$ for the readout $A/B$.
Thus even changing generators by rational functions of
growing but sublinear degree cannot suffice for fixed $r$.

*Proof.* At a fixed valuation level, after the common
rescaling in $Z$, write $P(Y)$ for the coefficient vector
of $H(Y,Z)$. We will cover the nonzero vectors $P(y_i)$
by at most $12m-2$ classes, allowing individual scalings
in the valued field. We only need the scaled vectors to
have minimum valuation zero and differences within a class
of valuation at least one. The count per class in (D)
then applies unchanged.

Choose linear forms $L_1,L_2$ over the valuation ring
such that both take each vector to a scalar of its minimum
valuation. Also arrange that the determinant of the two
forms on each independent pair of vectors has the minimum
valuation of the two-by-two minors of that pair. This is
possible by avoiding finitely many nonzero polynomial
conditions on the coefficients over the infinite residue
field $\overline{\mathbb F}_2$. For the determinant, divide
its expansion by a minor of minimum valuation before
reducing. The resulting polynomial is nonzero by the
distinct monomials of the minors.

The rational function $f=L_1(P)/L_2(P)$ has degree at
most $m$ and takes unit values on the marked inputs.
Normalize each vector by $L_2(P)$. If
$v(f(y_i)-f(y_j))\ge1$, all minors of the normalized
vectors have valuation at least one, so their difference
does too by contraction with $L_2$. It suffices to bound
the size of a set of distinct rational 2-adic arguments
where $f$ takes unit values separated by
$v(f(y_i)-f(y_j))<1$ pairwise.

Take one representative per such class. If there are
at least two, arrange these arguments in a binary tree,
splitting each nonsingleton node at the minimum pairwise
valuation $h$ there. The two children group arguments
with differences of valuation $>h$. There are exactly
two since the arguments lie in $\mathbb Q_2$. Splitting
depths are integers strictly increasing down paths.

Use the finite zeros and poles of $f$, at most $2m$
with multiplicity. At a node of depth $h$ call a zero
or pole $a$ active if $v(y-a)>h-1$ for one, equivalently
every, argument there. For an inactive factor the ratios
$(y-a)/(y'-a)$ within the node differ from 1 by valuation
at least one. So each internal node has nonempty active
set. The sets decrease down paths and are disjoint for
the two child subtrees by integrality of the splitting
depths.

Four successive internal nodes on a path cannot have
the same active set. Indeed write $h_1<h_2<h_3<h_4$
for their depths. Choose $y_1,y_2$ leaving the path at
the first and second split, and $y_*$ in the fourth node.
For each active $a$,
$v(y_*-a)>h_4-1\ge h_2+1$. Thus the two factors
$y_j-a$ have valuations $h_j$ and their quotients by
$2^{h_j}$ agree with 1 to valuation at least one, since
$(y_j-y_*)/2^{h_j}$ is a rational 2-adic unit. The unit
values of $f$ at both points force equal counts of active
zeros and poles, as the inactive factors keep their
valuations. The powers of 2 then cancel and
$v(f(y_1)/f(y_2)-1)\ge1$, impossible.

Contract chains of equal active sets. A tree of nonempty
subsets of a set of size $t$, strictly decreasing and
disjoint between siblings, has at most $2t-1$ nodes by
induction, including nodes with one child. Undoing the
contraction gives at most $3(4m-1)$ internal nodes in
the original binary tree. It therefore has at most
$12m-2$ leaves. Multiplying by the four levels and the
bound per coefficient class proves (E).

## 1. Testing arbitrary use of an auxiliary

In [Paired Readouts §§5,9](Wall-Paired-Readouts.md) the
split-at-2 obstruction concerns a short rational map to a
generator of the **rational input field**. Now let the
generator be chosen only after passing to an available
real number field $F$. Allow **arbitrary arithmetic** in
the crossing field to get back to the input. Does taking
a very high radical remove the obstruction?

Keep the useful squarefree test from [Paired Readouts
§5.1](Wall-Paired-Readouts.md). Let $K=\mathbb Q(\alpha)$
have degree $n\ge5$, normal closure group $S_n$ and split
completely at 2. We can require total reality and odd
squarefree field discriminant. Such fields exist in every
degree here, by the elementary pencil argument there.
Take a real embedding. Allow $F$ to depend on the input,
but assume $[FK:F]=n$. This holds for all algebraic
preparations with solvable normal closure, since their
intersection with the input splitting field leaves at
least $A_n$ acting transitively.

The exact target of this note is
$$
                 FK\ \subset\ F(t),\qquad [F(t):FK]=2,       \tag{1}
$$
where $t$ is a finite real half-angle readout from one
two-frequency crossing over $F$. In circle coordinates
$z=(1+it)/(1-it)$ the equation is
$$
 A z^p+B z^{-p}+C z^q+D z^{-q}+E=0,\qquad p>q>0 .          \tag{2}
$$
The coefficients are in $F(i)$ with the real symmetry,
and the equation is nonzero. We call $p=n$ full use of
the roots. An equation on $z$ of Laurent width less than
$2n$ cannot give (1), since extending the real field by
$i$ preserves the degree of $t$. No bound is placed on
the degree expressing $\alpha$ in $t$ or on the number of
powers of prior settings. As in [Front 5 §1.1](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean#L270), computing these
algebraic coordinates and carrying out the real crossing
are different operations. We allow all the field arithmetic
for free after that crossing.

**Test.** Try a long tower of odd real radicals and then
one parallel round of real radicals of unrestricted orders.
If the local degree alone controls (1), this can be as
large as desired. Test instead whether the *residue field*
can be forced to stay small at just one place over 2,
and whether a five-term equation whose roots all fit in
that residue field after quadratic lifting can have any
prescribed degree. If the answer is negative, reverse the
order of the radical operations and test the same local
algebra against an explicit setting. Success only locally
does not establish (1). Finally test whether a sparse use
of a field with very large residue degree can already work.

Allow one hour for checks of the proof steps. Test
the binary multiplicity rule including cancellation, the
degree gaps, the distinct disk depths, and a reversed
order example by exact finite field arithmetic. Failure
would invalidate the corresponding bound or example.
The claims concern classes of preparations.

## 2. A small residue field at one place [proof-review]

**Lemma.** Build a field $F_0$ from $\mathbb Q$ by arbitrarily
many odd real radical adjunctions. Then adjoin **in parallel**
any finite number of real radicals of elements of $F_0$,
of arbitrary orders, to obtain $F$. Any subfield is allowed
as well. At some place above 2 the residue degree of $F$
is at most two. Before the parallel round one can take
residue degree one and odd ramification index.

Here parallel means that no radicand uses another output
of that round. The bound includes all real radicals of
rational numbers used together. It permits arbitrary
field operations including all powers of the resulting
elements. The assertion is about these algebraic operations,
not about all solvable settings.

*Proof.* For an odd real radical $x^m=a\ne0$ over a real
field, let $d$ be its relative degree. The constant term
of its minimal polynomial gives $x^d$ times a real $m$th
root of unity up to sign, so $x^d$ is already in the base.
By Bézout and minimality $d\mid m$ and the minimal polynomial
is $T^d-x^d$. Over a local field with residue field
$\mathbb F_2$ every unit has a $d$th root by simple-root
lifting. Using a $d$th root of a uniformizer for the
valuation part therefore gives an embedding into a totally
ramified extension of odd degree. Iterate, choosing a
place as we go. Zero radicands need no adjunction.

In the parallel round take all odd parts first by raising
each output to its full 2-part power. The remaining
radicands for extraction of $2$-power roots now belong to
the resulting field. Let $L$ be its chosen completion, a
totally ramified odd extension of $\mathbb Q_2$. Write
$M=2^s$ for a common multiple of the remaining exponents.
Over $L$ put $C=L(\mu_M)$ and take a splitting field $J$
of the remaining radicals together with $C$.

The field $C/L$ is totally ramified, with the full action
on $\mu_M$. Indeed the cyclotomic extension over $\mathbb Q_2$
is totally ramified of 2-power degree by the translated
cyclotomic polynomial. The two ramification indices are
coprime, so the index of the compositum is their product.
For $M\le2$ the same assertion is trivial. The group
$H=\operatorname{Gal}(J/C)$ embeds in a product of groups
of $M$th roots of unity by the ratios on the radicals.
Conjugation by a lift of inversion on $\mu_M$ inverts
every element of $H$. This follows directly by applying
the lift to the ratios, as all radicands are in $L$.
For $M\le2$ the group already has exponent at most two.

The image of $H$ in the cyclic residue Galois group of
$J/L$ is surjective since $C/L$ is totally ramified.
In an abelian quotient inversion acts trivially by
conjugation. This residue group therefore has exponent
at most two, hence order at most two. Extending the chosen
embedding to the outputs and restricting to the required
field proves the lemma.

### 2.1. Where the unknown pairing enters

Let $L$ now be **any** completion of $F$ over 2 with
residue degree $f$. Since $K$ splits at 2, every image of
$FK$ over that embedding of $F$ lies in $L$. Under (1)
all $2n$ conjugates of $t$ therefore lie in quadratic or
trivial extensions of $L$. Include also $i$. Their common
compositum $J$ has elementary abelian 2-group over $L$,
so its residue degree over $L$ is at most two. For ratios
of two particular circle values one needs only the two
quadratics and $i$, a local degree at most eight over $L$.
This argument does not require a formula for exchanging
the two members or reading $\alpha$. The conjugates of $t$
give $2n$ distinct nonzero solutions of the same (2) by
using the extensions fixing $i$.

## 3. Binary digits of a sparse equation [proof-review]

For $m\ge0$ let $s_2(m)$ be its number of nonzero binary
digits. A direct count on the reduced polynomial must
allow high multiplicities in characteristic two. The
positions of their digits are constrained.

**Lemma.** For a set $I$ of distinct nonnegative exponents,
put $S(I)=\{v_2(i-j):i\ne j\text{ in } I\}$. Every nonzero
root of a nonzero polynomial in characteristic two with
support $I$ has multiplicity whose binary digits occur
only in $S(I)$. Moreover $|S(I)|\le |I|-1$.

*Proof.* Translate the root by writing $X=\beta(1+T)$.
Column $j$ of the coefficient transformation has entries
$\binom i j$ modulo two, which equal the product of the
bits of $i$ at the nonzero positions of $j$. This follows
by factoring $(1+T)^i$ into powers $1+T^{2^a}$.
If $a\notin S(I)$, then on $I$ the bit at $a$ is a
function of the lower bits. Otherwise two exponents would
agree below $a$ and differ there. Express this function
as a multilinear polynomial by summing indicator products
on the lower bit strings. For any $j$ having bit $a$,
replace that bit factor by this polynomial, using $b^2=b$
on bits. Its column is a linear combination of columns
of strictly smaller index. Thus $j$ cannot be the first
nonzero coefficient at the root. Lastly, each position
in $S(I)$ strictly refines the partition by congruence
modulo successive powers of two, from one part to $|I|$.

**Theorem 1.** In (1)–(2) at every such place of $F$ there
is an integer $W$ with
$$
                 2n\le W\le 2p,\qquad s_2(W)\le 8f .        \tag{3}
$$
In particular full use requires $s_2(n)\le 8f$.

*Proof.* Clear negative powers and divide out any monomial.
The lower Newton edges partition the width. For an edge
use a root on that valuation level to rescale the variable,
and scale the polynomial to Gauss norm one. In the reduction
the exponent set $I$ consists of the points on the edge,
including its endpoints. Its nonzero roots with multiplicity
are exactly the reductions of the ratios of roots on the
level to the chosen root. This follows by scaling and
reducing the individual linear factors. Only use levels
with marked roots, and always rescale by a marked root.
Then every residue class containing a marked root lies in
the nonzero part of the residue field of $J$ in §2.1.
There are at most $2^{2f}-1$ such classes per edge.

Sum the **entire** multiplicity of each such residue
class, including any unmarked roots that reduce into it.
Call the sum $W$. The bounds on its size follow at once.
On one edge the sum has the form
$\sum_{a\in S(I)} b_a 2^a$ with $0\le b_a\le 2^{2f}-1$,
by the lemma. Its binary digit sum is at most $2f|S(I)|$
since addition can only decrease total digit sum by carrying.
Successive edges share at most the common endpoint, and
$\sum_{\rm edges}(|I|-1)\le4$. This proves (3).

**Consequence.** The entire class of preparations of §2
fails for every split input as above with
$n=(2^{17}-1)2^j$, $j\ge0$, even if $n\le p<2^{17+j}$.
Every integer between $2n$ and $2p$ then has at least
17 leading ones. This permits an unbounded number of unused
roots. The statement is independent of the ramification
index, the orders of the radicals, and the recovery degree.

### 3.1. Using the actual frequencies

For full use with $n=2^m-1$ odd, (3) can be sharpened.
All differences of the five exponents have valuations in
$\{0,1,h,h+1\}$ for some $h\ge1$. If $q$ is even use
$h=v_2(q)$. If $q$ is odd use the larger valuation of
$n+q,n-q$, the smaller being one. Thus $2n$ is a sum of
at most $4(2^{2f}-1)$ coins of denominations
$1,2,2^h,2^{h+1}$ by the edge argument. For $1\le h\le m$
the minimum number of coins is
$$
                       2^{m-h}+2^{h-1}-1.
$$
Indeed each denomination divides the next so taking the
largest possible coins first is optimal. For $h>m$ only
the first two denominations are useful. For $m\ge11$ at
least 63 coins are needed, whereas $f\le2$ offers at
most 60. Thus **every** $n=2^m-1$ from 2047 onward fails
for §2 preparations at $p=n$.

## 4. Arbitrary unused roots when wild ramification is bounded [proof-review]

**Theorem 2.** At the place of §2.1 write $b=v_2(e)$ for
the 2-part exponent of the absolute ramification index
and set $Q=2^{2f}$. Even without a bound on $p,q$,
$$
                2n\le 2^{b+4}\,4(Q-1)Q^{b+9}\,34 .         \tag{4}
$$
In particular, any number of odd real radical adjunctions
alone fails in all sufficiently large degrees, allowing
arbitrary unused roots, arbitrary tame ramification and
arbitrary arithmetic recovery. The constant is coarse.
The bound uses the disk lemma in [Sine Audit
§4.1](Audit-Sine-Settings.md) [proof-review], independently
of its global descent arguments.

*Proof.* Normalize $v(2)=1$. Remove the common 2-part
$2^g$ of $p,q$ by setting $y=z^{2^g}$. At most $2^{b+4}$
marked values coalesce at any image. In fact their ratios
to one of them have 2-power order and each lies in a
field of relative degree dividing eight over $L$, by
§2.1. A primitive root of order $2^j$, $j\ge1$, has
$v(\zeta-1)=1/2^{j-1}$ by the translated cyclotomic
polynomial. Hence $j\le b+4$.

The equation in $y$ has at most four valuation levels.
On each, divide by a chosen marked image at that level
and group the ratios by their nonzero residues. There
are at most $Q-1$ groups. Within a group fix a center
$y_0$ among its images. We count the possible **shallow**
distances $\delta=v(y/y_0-1)$ with $0<\delta<1/2$.

The two frequencies after division have at least one odd
member $u$. If one is even take that one as $c$. If both
are odd, give the other a sign so it is $u+c$ with $4\mid c$.
Changing the sign only switches coefficients. With
$T=y^u,W=y^c$, the powers in the equation are now either
$T^{\pm1},W^{\pm1}$ or $T^{\pm1},(TW)^{\pm1}$ and a
constant. Multiply by $TW$ to obtain a nonzero polynomial
$P(T,W)$ of bidegree at most $(2,2)$. Write $h=v_2(c)$.

If $h=1$ we are in the first case. The five exponents
$0,\pm u,\pm c$ are distinct modulo eight. Clear negative
powers in the original equation in $y$, rescale by $y_0$
and normalize the Gauss norm to one. Its reduction at
$1+X$ has order at most seven by the digit lemma, since
no exponent difference is divisible by eight. Thus the
entire group has at most seven images by reduction of
the linear factors. In particular the distance bound below
also holds in this case.

For $h\ge2$, write
$$
 P(y_0^u(1+X),y_0^c(1+Y))=\sum d_{ij} X^iY^j .
$$
There is no constant term. For the ratio giving a shallow
distance, $v(X)=\delta$ and except at the values
$\delta=2^{-a}$, $0\le a<h$, one has
$$
           v(Y)=\Psi_h(\delta)
             =\min_{0\le j\le h}(2^j\delta+h-j).
$$
Odd powers preserve positive distances, as does inversion.
Squaring replaces a distance $d$ by $\min(2d,1+d)$
except for a possible tie at 1. This proves the formula.
Only $2\le a\le b+3$ can be exceptional here, by the
degree-eight bound on the field of a ratio, giving at
most $b+2$ such distances.

At a nonexceptional solution the minimum among
$$
                 v(d_{ij})+i\delta+j\Psi_h(\delta)
$$
must be attained at least twice. There are at most eight
functions. On the shallow interval all slopes of $\Psi_h$
are at least four. Thus at every linear piece the slopes
of these functions are strictly ordered by $(j,i)$ in
lexicographic order. Every difference is strictly monotone,
so as $\delta$ increases the minimizing index can only
decrease, strictly at each tie. There are at most seven
tie positions. Each center therefore sees at most $b+9$
distinct shallow distances.

To count images, split a group at its smallest pairwise
distance if that distance is shallow, grouping together
images closer than this. Each split has at most $Q$ parts
by subtracting a representative and dividing by a difference
of minimal valuation, then reducing in $J$. Recurse within
each part. On any path to a leaf, a point of that leaf
sees all splitting distances along the path, which proves
depth at most $b+9$. Each leaf is in a multiplicative disk
of valuation radius $1/2$. The cited disk lemma gives at
most 34 roots there. Multiplying the bounds proves (4).

## 5. The equation must use the auxiliary [proof-review]

**Theorem 3 (descent of the labels).** Suppose $F$ has
solvable normal closure and $B$ is a subfield over which
the half-angle equation itself is defined, up to scale.
In full use, (1) already holds with $B$ replacing $F$.
Any additional solvable field used only for recovery is
dispensable. For a monic degree-$n$ polynomial over $B$
with a root $x$ generating $FK/F$, one similarly has
$B(x)=BK$.

*Proof.* Put $N$ equal to the normal closure of $F$ over
$\mathbb Q$. The group fixing $N$ induces at least $A_n$
on the input labels. In full use the half-angle equation
has degree $2n$ and its roots form one orbit over $F$.
There is a map from those roots to the $n$ input labels
by taking the conjugate of $\alpha$ in (1). It commutes
with the group fixing $F$. In particular it commutes with
the group fixing $N$.

There is **at most one** map equivariant under the latter
group. If two differed anywhere their ordered pairs would
contain all $n(n-1)$ off-diagonal pairs by double
transitivity. The domain has size $2n<n(n-1)$. Every
conjugate of the map under the group fixing $B$ is again
equivariant under the group fixing $N$, by normality.
So the map descends to $B$. The stabilizer of $t$ over
$B$ fixes $\alpha$, giving $BK\subset B(t)$, and the
degrees are forced. The same proof with $n$ in place of
$2n$ on the domain proves the assertion for $x$.

This proof only needs that the group over the normal
closure of $F$ remains doubly transitive on the input.
The full-use assumption gives a domain preserved over $B$.
One cannot apply this argument verbatim to a factor chosen
over $F$ among extra roots. No descent of the actual
rational expression for the readout was assumed.

## 6. Reversing the order works locally [proof-review]

Take $n=3^r$, $r\ge2$, and construct
$$
 \varphi=(1+\sqrt5)/2,\qquad \eta=\varphi^{1/n},\qquad
 F=\mathbb Q(\eta).
$$
This takes a square root followed by an odd radical. The
polynomial $T^{2n}-T^n-1$ reduces at 2 to the cyclotomic
polynomial of order $3n$ and is irreducible there. Indeed
the order of 2 modulo $3^{r+1}$ is $2\cdot3^r$ by
$v_3(4^{3^j}-1)=j+1$, inductively by cubing. So $F$ has
one completion $L$ at 2, unramified of degree $2n$.
This covers infinitely many degrees with $s_2(n)>16$.
For $k\ge19$ the powers of 3 modulo $2^k$ exhaust the
classes 1 and 3 modulo 8, by squaring inductively to get
$v_2(3^{2^j}-1)=j+2$ for $j\ge1$. Take $3^r\equiv-7$
modulo $2^k$, whose bottom $k$ bits have $k-2$ ones.

Let $C_0=2,C_1=X,C_{j+1}=XC_j-C_{j-1}$. Use
$$
                 H=C_n+aC_{n-1}+b,                        \tag{5}
$$
where $a\ne0$, $a\equiv0,\ b\equiv1$ modulo 2, and
$2|a|+|b|<2$ in the chosen real embedding. Taking
$a=2\eta/11,b=1$ works and uses the whole field.
At $X=z+1/z$ the reduction after clearing powers is
$z^{2n}+z^n+1$. Its $2n$ primitive roots of order $3n$
all lie in the residue field of $L$. Inversion has no
fixed points there. Lifting gives $n$ distinct roots
of (5) in $L$, with the two $z$ values for each also in
$L$. The half-angle $t=(z-1)/(i(z+1))$ generates exactly
$L(i)$ over each slot since $L$ is unramified and $z\ne\pm1$.

Thus for **any** $K$ split at 2 there is a generator of
$K\otimes_{\mathbb Q}L=L^n$ with polynomial (5), by
assigning one root per factor. At infinity the signs at
$X=2\cos(j\pi/n)$ alternate, so there are $n$ real
roots in $(-2,2)$. These are actual crossings of the two
translated, scaled sines
$2\cos(n\theta)=-2a\cos((n-1)\theta)-b$, isolated in
successive intervals as in [Sine Audit §5.4](Audit-Sine-Settings.md).
All settings are in the real solvable field or obtained
by the permitted trigonometric operations. This still
leaves the global identification of the fields open.

### 6.1. Cost of globalizing this particular slice

Suppose some $x\in FK$ generating $FK/F$ has polynomial
(5) with those congruences. Then the following hold.

* $B=\mathbb Q(a,b)$ has degree at least $n$. Indeed
  Theorem 3 gives $B(x)=BK$. At the place below $L$ the
  polynomial must split over the completion of $B$ since
  $K$ splits at 2. Each reduced root has degree $n$ over
  $\mathbb F_2$ since the order of 2 up to sign modulo
  $3n$ is $n$. So the residue degree is a multiple of $n$.
* In **any** expression $x=\sum_{\ell=1}^d a_\ell e_\ell$
  with $a_\ell\in F,e_\ell\in K$ one has $d\ge2n/3$.
  In fact the $n$ values at the split slots belong to the
  $\mathbb Q_2$-span of the $a_\ell$. Their reductions
  have binary linear rank exactly $2n/3$. Independent
  reductions give independent integral lifts over
  $\mathbb Q_2$ by rescaling a putative relation.

To see the rank, write $\omega=\bar\eta$. The residues
are $\omega^j+\omega^{-j}$ for units $j$ modulo $3n$ up
to sign. A binary relation gives a polynomial of degree
below $3n$ with symmetric coefficients supported on the
units, divisible by $1+T^n+T^{2n}$. This is equivalent
to having coefficients constant on each triple modulo
$n$. The free choices are the unit classes modulo $n$
up to sign, numbering $n/3$. Subtract from $n$ to get
the rank. This is a cost for (5) in this congruence
class. It does not rule out dense generators.

## 7. Even matching any finite list of places can miss the field [proof-review]

The next test strengthens the local example. Can one
arrange the same completed algebras at every place on
a prescribed finite list, use genuine settings generating
the auxiliary, **and** keep the right global degrees and
symmetric group? If so, can this happen with the wrong
global field even after all solvable base changes?

**Theorem 4.** Let $K$ be any totally real $S_n$ input
of degree $n\ge5$ and $S$ any finite set of rational
primes, including ramified ones if desired. There exist
a real solvable auxiliary $F$, $a\in F$ with
$F=\mathbb Q(a)$, and a genuine two-sine crossing
$$
             C_n(x)+a C_{n-1}(x)=0,\qquad
             t^2=(2-x)/(2+x),\qquad |a|<1,\quad a\ne0,
$$
with all of the following properties.

1. $[F(x):F]=n$, $[F(t):F(x)]=2$, with $t$ real.
2. $F(x)$ and $FK$ have isomorphic algebras over the
   completions of $F$ at **all** places over $S$ and
   infinity. Both split there.
3. The splitting field of the displayed degree-$n$
   polynomial still has group $S_n$ over the compositum
   of the normal closures of $F$ and $K$. In particular
   **even $F(t)$ does not contain $K$**. This failure
   persists after any further solvable preparation over
   $\mathbb Q$.

The auxiliary and crossing may depend on $S$. This is
not a single pair of fields matching at all primes.
The local matches concern the generator algebras after
base extension. They impose no compatibility on the
different local choices of a generator.

### 7.1. Making the local input split

First take a finite solvable Galois extension $N/\mathbb Q$
containing $i$, the $4n$th roots of unity, and a positive
real $\sqrt d$ for some rational $d>0$ with $-d$ a square
in each $\mathbb Q_\ell$ for $\ell\in S$. Weak approximation
at $-1$ and at the real place gives $d$. Enlarge $N$,
still solvable Galois, so its completions above $S$ contain
the local splitting fields of $K$.

Here are details of the enlargement. Each local Galois
group is solvable by the wild inertia, tame inertia and
residue filtration (see [Wiese, Corollary 3.1.10](https://math.uni.lu/wiese/notes/GalRep.pdf#page=45)).
Work at one embedding per prime. Take a tower of cyclic
prime-degree steps in the local splitting field. Having
realized a layer inside the completion, adjoin globally
the roots of unity for the next prime degree $l$. After
base change to the new completion the step is trivial
or cyclic of degree $l$, hence generated by an $l$th
root by Kummer theory. Approximate the local radicand
by an element of $N^\times$ in the same $l$th-power
class, possible since sufficiently deep principal units
are $l$th powers by Hensel. Adjoin $l$th roots of that
element and all its global conjugates. This is an abelian
extension over the current $N$, normal over $\mathbb Q$.
Iterate. Normality supplies the same inclusion at every
place over the prime.

Take $F=N\cap\mathbb R$ in the chosen embedding. Then
$N=F(i)$ and $i$ is already in every completion of $F$
above $S$ by $\sqrt d$. Thus the local inclusions survive
passing to $F$. Also $F$ contains all roots of $C_n$,
the real parts doubled of the appropriate $4n$th roots
of unity. For $a$ sufficiently close to zero at all these
finite places the new polynomial still splits there
with simple roots. Impose $|a|<1$ at every real place
of $F$ as well. The same sign argument as in §6 works,
and complex places need no condition.

### 7.2. Forcing global independence and a genuine lift

Put $M=N K^{\rm nor}$. Use the rational reference
polynomial $C_n+a_0 C_{n-1}$ from [Sine Audit
§§5.1–5.3](Audit-Sine-Settings.md) [proof-review], choosing
its normal closure disjoint from $M$ by a fresh ramified
transposition there. By [Chebotarev's theorem](https://encyclopediaofmath.org/wiki/Chebotarev_density_theorem)
choose three distinct good rational primes outside $S$
splitting completely in $M$ at which the reference
polynomial has Frobenius types
$$
                    (n),\quad (n-1,1),\quad (2,1^{n-2}).
$$
Indeed the two Galois groups form a direct product, so
we can prescribe the identity in the first component.
At one place of $F$ over each prime impose $a\equiv a_0$
in the residue field. The same squarefree factorizations
hold over $M$ at extensions of those places. Thus the
group over $M$ is transitive, doubly transitive by the
second type, and contains a transposition. It is $S_n$.

At one further odd prime outside $S$, unramified in $M$
and prime to $2n-1$, impose $v(a+1)=1$ at a place of
$F$ in uniformizer units. At $X=2$ the polynomial
has value $2(1+a)$ and its derivative there
is a unit, reducing to $n^2-(n-1)^2=2n-1$ by the
recurrence. Hence a local root $x$ has $v(2-x)=1$
and $v(2+x)=0$. Irreducibility gives a place of $F(x)$
with this behavior. This proves the quadratic degree of
$t$. Weak approximation realizes all conditions together.
One can take $a$ primitive since the finitely many proper
subfields are proper rational linear subspaces, avoided
by an arbitrarily small rational perturbation in a
primitive direction. None of the open conditions is lost.

At the designated real place isolate any one of the
successive angle intervals of §6. This constructs an
actual $x$ and $t$ using full $P$. The field assertion
is independent of which slot was chosen. Indeed
$[M(x):M]=n$ forces $[FK(x):F(x)]=n$ by base change
and $[FK:F]=n$. A quadratic extension cannot supply
$K$. For any further preparation with solvable normal
closure, the two actions over the enlarged $M$ and
over the enlarged $F$ respectively still contain $A_n$
on the crossing and on the input, by the solvable
quotient argument. Both degrees stay $n$ and the same
conclusion follows.

## 8. Verification and decision

[Exact checks](scripts/WALL_paired_auxiliaries.py) [exact]
test the coefficient filtration for seven dimensions, 240
binomial interpolations and the sum in (D) on ten polynomials
$(w^{2^k}-1)^4$ with a root at the center. For (E) the
test includes the sharp chain of three internal nodes
at $1,2,4,0$ for $(Y-\pi^6)/(Y-\pi^6-\pi^7)$, $\pi^4=2$.
The script also checks the binary column rule on 6,868
supports, the degree gaps, slope orders, the rank 18 for
$n=27$ in §6, and the nonsquare lifting step in §7.
These are tests of proof steps. The uniform arguments are
[proof-review].

For the positive drawing statements, the real elements
of a field with solvable normal closure are available by
[RealRoots](../../Pptc/Algebraic/Solvable/RealRoots.lean#L54)
[Lean], applied to a nonzero rational minimal polynomial
with solvable Galois group. The sine graph and singleton
intersection use [Defs](../../Pptc/Defs.lean#L270).
Crop to $[j\pi/n,(j+1)\pi/n]$ with vertical range
$[-4,4]$ on the two graphs. Strict endpoint signs and
degree give uniqueness. From the angle read the cosine
and half-angle tangent by [SineCosine](../../Pptc/Elementary/SineCosine.lean#L214)
[Lean]. Nothing here requires a graph of a Chebyshev
polynomial.

**Decision.** Drop bounded combinations of input elements
and sublinear changes of a single generator for quadratic
pairs. Increasing frequency cannot repair them. Also
drop the §2 preparations as a universal full-use method.
The local bypass in §6 succeeds and §7 shows why further
finite matching is insufficient. The surviving question
is global. Can the settings produce the *same* labelled
permutation action as the input, with a dense quadratic
factor over $FK$? For a full crossing, §5 would then give
the field inclusion automatically. No such construction
for arbitrary $K$ is proved here. This leaves general
$P$, and even general solvable settings for the paired
problem, open.
