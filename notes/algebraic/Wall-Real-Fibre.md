# A real fibre for every first setting

2027-01-02 UTC · Codex (GPT-6) · Front 5 · Full $P$

## 1. What data are in hand?

There are two different inputs to the descent problem in
[Golden review §3.3](Audit-Golden-Slice.md).

* A **moving formula** gives a generator on the ordered
  first cover, as proposed in [Golden Slice Global
  §8](Wall-Golden-Slice-Global.md). Can we turn this into
  an explicit PowerPoint program, including selection of
  the prescribed input label, without ever solving a
  polynomial with nonreal settings?
* A **single value at infinity** gives only a generator
  after extending the constants by roots of unity. This
  forgets the formula on the first cover. Nothing says
  an arbitrary such point extends over that cover.

We solve the first problem here, for the adjacent cosine
slice and the totally real inputs used on the wall. The
first parameter can be arbitrary and real. The general
second problem and production of the moving formula are
open. In particular, no inference from a complex point
to existence of a family is made.

Already the original proposal permitted evaluating a
given formula at a generic real level where all the
first roots can be read. The gain here is a **specified
level** with two known roots, a drop in the required
auxiliary degree, no genericity condition on the formula
at that level, and an extraction of **all** target labels.
For equal degrees this also keeps the target action
intact before the final crossing.

**Decision tests.** To avoid the complex branch at infinity,
make two exact known values $q,-q$ solve the first equation
at once. This fails if the remaining roots leave the real
axis or if collisions force nonreal local parameters.
At the second stage test whether bad denominators, the
coalescence of input labels, or the designated root outside
the cosine range can defeat the program. Within one hour
check the interlacing and its double-root edge case, then
pass a disguised field through the extraction including an
exterior target. Failure in either parity or at the exceptional
setting would invalidate the uniform construction. The
example tests a proof chain, not the discovery of a new field.

## 2. The construction theorem [proof-review]

Let $B\subset P$ be a real field of available constants,
$K=\mathbb Q(\alpha)$ totally real of degree $n\ge5$ with
minimal polynomial $f$, and suppose that the input action
over $B$ contains $A_n$. We use $C_0=2,C_1=X$,
$C_j=XC_{j-1}-C_{j-2}$.

Take $l\ge4$, $a\in B$, and the first ordered cover with
function field $B(Y)$ the splitting field over $B(t)$ of
$$
              G(X)-t=C_l(X)+a C_{l-1}(X)-t .
$$
Use the following precise certificate. In the quotient
$B(Y)[U]/(f)$ give an element
$g=\sum_{j=0}^{n-1} g_j U^j$ whose multiplication matrix
has characteristic polynomial
$$
                 H(X)=C_n(X)-T C_{n-1}(X)+b                 \tag{1}
$$
with distinct roots, for $T,b\in B(Y)$. This is exactly
the ordered generator test. Multiplication matrices and
the [trace criterion](Audit-Golden-Slice.md) check it
without input roots. The formula can use rational functions
of all the first branches and can be of arbitrary degree.
Neither $T$ nor $b$ has to be regular at our chosen level.

**Theorem.** From this certificate one can construct every
root of $f$ in $P$. All the intermediate equations in the
program use real settings. Beyond $B$ the first field
requires only one real cyclotomic constant and the splitting
of an explicitly given totally real polynomial of degree
$l-2$ by first crossings and field arithmetic. If $l\le12$
one can use just the degree-ten theorem after the cyclotomic
step. If $l\le n+1$, the first field still has the full
alternating action on the input. Over that field there is
a generator for (1) **with constant real coefficients**.
For larger $l$ the only extra alternative is that the
first field already contains the entire input splitting
field.

The main case is $l=n$. For exact construction algorithms
we take presented real number fields with chosen embeddings,
as for the rational or solvable settings in the motivating
question. The membership proof works for general $B$.
As usual, effectiveness of tests on a general field of
settings presupposes arithmetic and equality tests there.

## 3. Two known roots and the rest of the first fibre

Let $m$ be the odd member of $\{l,l-1\}$. Set
$$
    \theta_0=\pi/(2m),\qquad q=2\cos\theta_0,\qquad
    t_*=G(q)=
    \begin{cases}
         2a\sin\theta_0 & l\ \text{odd},\\
         -2\sin\theta_0 & l\ \text{even}.
    \end{cases}                                            \tag{2}
$$
Because $C_m(q)=C_m(-q)=0$ and the other index is even,
$G(-q)=t_*$ as well. Put
$$
   R(X)=\frac{G(X)-t_*}{X^2-q^2},\qquad
   F=\text{splitting field of }R\text{ over } B(q).
$$
The value $t_*$ uses only $q$ and $a$ by the polynomial
recurrence. The constant $q$ belongs to the real
cyclotomic field of conductor $4m$.

**Interlacing.** The polynomial $R$ has $l-2$ simple real
roots. For odd $l=m$, use the two polynomials
$$
 C_m/(X^2-q^2),\qquad
 (C_{m-1}-2\sin\theta_0)/(X^2-q^2).
$$
Their degrees are $l-2,l-3$. At the zeros
$r_j=2\cos((2j-1)\theta_0)$ of $C_m$ we have
$C_{m-1}(r_j)=2(-1)^{j-1}\sin((2j-1)\theta_0)$.
At the internal zeros $2\le j\le m-1$ the absolute values
exceed $2\sin\theta_0$. Thus the second polynomial changes
sign at consecutive zeros of the first and has one root
in each intervening gap by degree.

For even $l=m+1$ the two polynomials in decreasing degree are
$$
 (C_{m+1}+2\sin\theta_0)/(X^2-q^2),\qquad
 C_m/(X^2-q^2).
$$
Now $C_{m+1}(r_j)=-2(-1)^{j-1}\sin((2j-1)\theta_0)$.
At the largest internal zero the first polynomial is
negative, and at the smallest it is negative as well
since $m-1$ is even. It is monic of even degree. There
is a zero on each outer side and one in every inner gap.
This proves strict interlacing also for $m=3$.

In either parity $R$ is the degree-$(l-2)$ monic member
plus $a$ times the other. Its signs at the zeros of the
smaller member and at the two infinities do not depend on
$a$. Therefore it has one simple real zero in every gap,
including both outer gaps (the degree-one case is direct).
This proves the claim with no smallness assumption on $a$.

**Possible collision.** One of $\pm q$ can also be a root
of $R$. Both cannot, because $C_m'$ is even and nonzero
there, whereas the other derivative is odd and nonzero
there. More explicitly the two exceptional values of $a$
are opposite with magnitudes
$$
        \frac{m}{(m-1)\cos\theta_0}\quad(l=m),
        \qquad
        \frac{(m+1)\cos\theta_0}{m}\quad(l=m+1).
$$
This follows by differentiating $C_j(2\cos\theta)=
2\cos(j\theta)$. A collision is exactly double since $R$
is squarefree. The repeated root is already known.

**Real expansion of the entire first field.** If no
collision occurs, set $t=t_*+u$ and lift every simple
root by the formal implicit function theorem in $F[[u]]$.
At a double root $r$ instead set
$$
             t=t_*+\tfrac12 G''(r)u^2 .
$$
Substitute $X=r+uW$ and divide by $u^2$. At zero the
equation is a nonzero scalar times $W^2-1=0$. Lift both
simple signs and the other simple roots. This embeds
$B(Y)$ over the indicated $t$ into $F((u))$ with **no
further constants**. In particular the sign of the
ramification coefficient is chosen by the real fibre,
and a complex square root never enters. If the branches
are presented with relations, choose an embedding respecting
them. Such a choice exists by the splitting-field property,
and for an $S_l$ first group any ordering is available.

**Why the input survives.** The input action over $B(q)$
still contains $A_n$ since adjoining $q$ is abelian.
Let $N$ be the rational input splitting field. Over $F$
the image on $N$ is normal in the image over $B(q)$.
It either contains $A_n$ or is trivial by simplicity
and the trivial centralizer of $A_n$ in $S_n$. In the
second case $F$ already contains $N$. This alternative
is impossible if $l-2<n$ since
$[F:B(q)]\le(l-2)!<n!/2$. In the general case use
factorization over $F$ to detect the split alternative.

## 4. Taking the value even at an apparent pole

Assume $A_n$ survives. Substitute the expansions in the
certificate. Working first in $F[U]/(f)$, write $x_i$
for the $n$ conjugate series represented by $g$. The
action permutes them transitively and they have a common
order. Two-transitivity makes equality of their leading
coefficients an all-or-nothing property.

A common pole of order $h>0$ would yield, after multiplying
(1) at $X=u^{-h}W$ by $u^{nh}$ and setting $u=0$,
$$
                   W^n-T_0W^{n-1}+b_0 .
$$
All $n$ leading coefficients are real and nonzero. They
cannot all coincide since a nonzero root has multiplicity
at most two by the derivative. They cannot be distinct
either, since the reciprocal polynomial is a trinomial
of degree $n$ with at most three real roots. Hence there
is **no actual pole**.

Consequently $T,b$ are regular by the coefficients of
the monic product. At zero the specialized $x_i$ remain
distinct. Otherwise (1) would be $(X-c)^n$. The next
three coefficients give
$T=nc$, $\binom n2 c^2=-n$ and
$-\binom n3c^3=(n-1)T$. Already the middle one contradicts
reality. Thus the specialization $g_*$ still generates
the entire input algebra over $F$.

This is effective even for a rational formula presented
as $0/0$ at the fibre. Each of the $n$ coefficients $g_j$
is regular, since the fixed evaluation matrix on the
distinct $s_i$ of $f$ is invertible and all values are
regular. For each nonzero denominator compute its first
nonzero series term by recurrence. Take the numerator
through that order and divide the coefficient at that
order by the leading denominator coefficient. Zero
numerators require no equality oracle on infinite series.
All these computations are in $F$. The evaluation matrix
is used only in the proof and no $s_i$ is needed to
take the value.

## 5. Actual PowerPoint readout, including the designated label

Here is a useful distinction between constructing one
interior coordinate and obtaining the specified root.
For **any** real $c,d$ in $P$ and $j\ge4$, all roots
of a completely real equation
$$
                     C_j(X)+c C_{j-1}(X)+d=0               \tag{3}
$$
are available. Indeed all simple interior roots are read
from the two graphs
$$
  2\cos(j\theta),\qquad -2c\cos((j-1)\theta)-d
                   \quad(0<\theta<\pi).
$$
A horizontal line suffices when $c=0$. Isolate each
distinct interior crossing in a rational interval, crop
with a common vertical range containing both values and
use the singleton intersection. Tangencies can be isolated
in exactly the same way. Read $2\cos\theta$.
Endpoints are known numbers. Multiplicities, if needed,
are detected by polynomial arithmetic.

There are at most three roots on the exterior rays together,
counting multiplicities. For $X=2\cosh s>2$ the derivative
ratio of the two Chebyshev polynomials is
$j\sinh(js)/((j-1)\sinh((j-1)s))$, strictly increasing
since $s\coth s$ is strictly increasing on $s>0$. On
the opposite ray it has opposite sign by parity. Thus
there is at most one derivative zero on the two open rays
together, and it is simple if present. Apply Rolle's
theorem with multiplicities. Divide out all the known
linear factors including endpoints and solve the remaining
polynomial of degree at most **three**. Hyperbolic functions
here only count roots. The program draws no hyperbolic
graph.

Apply this procedure first to $G-t_*$, or simply to
the roots remaining after the known pair using the
same graphs. Hence $F\subset P$. It also applies to the
constant specialization $H_*$ since every $x_i(0)$ is
real. For the inverse change form the matrix over $F$
with columns
$$
              1,g_*,g_*^2,\ldots,g_*^{n-1}\pmod f
$$
in the power basis in $U$. Solve against the vector for
$U$ to get a polynomial $J$ of degree below $n$.
It exists by distinctness. Evaluate $J$ on **all** the
roots of $H_*$. The results are precisely the roots of
$f$, including the prescribed one. Select by isolating
intervals for the input. No graph of $J$ is involved.

The operations are [two scaled sine graphs and
intersection](../../Pptc/Defs.lean#L270), [singleton
readout](../../Pptc/Defs.lean#L112), [cosine at a known
number](../../Pptc/Elementary/SineCosine.lean#L214) [Lean],
and the field operations. Availability of $q$ follows also
from [real solvable closure](../../Pptc/Algebraic/Solvable/RealRoots.lean#L54)
[Lean]. For $l\le12$, $R$ is a nonzero polynomial of
degree at most ten over $P$ with only real roots, so
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
[Lean] can replace all first sine readings. The same
declaration covers the residual cubic.

**More signatures.** If the input has at most three
nonreal conjugate pairs and a real target, the same
construction works. In the pole case the leading
coefficients are distinct, so reciprocating gives an
ordinary real trinomial for the designated real generator.
For each positive root apply [trinomial_root_pos_Pconstructible](../../Pptc/Algebraic/Trinomial/Roots.lean#L190)
[Lean] after dividing by the nonzero leading coefficient.
For negative roots first reflect the variable and make
the polynomial monic again. Then invert the generator as
above. In the regular case
the three coefficient identities in §4 exclude total
coalescence even over the complex numbers. A separated
generator over the real field has the same signature as
the input. Removing the known interior and endpoint roots
leaves degree at most $3+6=9$, so AllDecics supplies any
remaining real roots. For the pole case take the common
order by the first nonzero coefficient among the finitely
many $g_j$ in the power basis, rescale first, and use
that leading vector in the recovery matrix.

## 6. Without the moving formula. A recognizable class of inputs

**Test.** A single complex point at infinity loses the
first-cover formula. Try instead to recognize a large power
of the hidden coordinate from the input alone. A complex
solution whose real output genuinely required nonreal
settings would defeat the descent. A spurious input with
matching first moments must fail the final check. Verify
the first affected Newton sum, especially its coefficient
of $b$, and the full characteristic polynomial with a
perturbed control as part of the §1 proof test.

### 6.1. A complex presentation that must be real [proof-review]

Let $f\in\mathbb Q[Y]$ be monic irreducible of degree
$n\ge9$, totally real with group $S_n$ or $A_n$. Suppose that for
**one** prescribed root $y$ there are complex algebraic
settings $T,b$ in an extension with solvable normal
closure, an $x$ satisfying (1), and a positive integer
$k$ with
$$
                            y=C_k(x).                      \tag{4}
$$
In particular these settings could be cyclotomic.
Then $x$, all its conjugates over the enlarged settings,
and both $T,b$ are real. The argument does not assume a
formula expressing $x$ in terms of $y$.

Indeed take a finite normal solvable field $E$ containing
the settings, $i$ and $\mu_{2k}$. Then $[E(y):E]=n$
by transitivity of $A_n$, so $E(x)=E(y)$ by degree
and (1) is irreducible over $E$. The $n$ maps sending $y$
to its real conjugates commute with complex conjugation
on $E(y)$ in the sense that $\overline{\sigma(v)}=
\sigma(\bar v)$. This follows by writing $v$ in the
power basis of $y$ with coefficients in $E$.

Choose $z$ with $x=z+z^{-1}$. If $|z|=1$ then $x$ is
real. Otherwise $z^k+z^{-k}$ real implies $z^k$ real
by taking imaginary parts, so $\bar z=\xi z$ for
$\xi\in\mu_k$. For $\xi=1$, again $x$ is real. For
$\xi=-1$, $\bar x=-x$, so all $n$ conjugates are purely
imaginary and every one has two purely imaginary inverse
lifts. Otherwise
$$
              z=\frac{\bar x-\xi^{-1}x}{\xi-\xi^{-1}}
                  \ \in E(y).
$$
All $n$ images of $z$ are then on the same line through
zero since $\bar z_i=\xi z_i$, and they are distinct.
The pure imaginary case also puts at least $n$ arguments
on one line. This contradicts
$$
                 z^{2n}-Tz^{2n-1}+bz^n-Tz+1=0.            \tag{5}
$$
After rotating the line to the real axis, the real part
of (5) has constant coefficient one and at most five
terms. It has at most four positive and four negative
roots by Descartes' rule. Thus $x$ is real, hence all
$x_i$ are real by commutation, and the coefficients in
(1) are real as well.

This result uses the relation (4) essentially. For a
general expression of $y$ in $x$, reality of $y$ need
not put $z$ on a line or the unit circle.

### 6.2. Recover the settings from the given polynomial [proof-review]

For $1\le k<n$ there is a finite constructive recognition
algorithm. No $T,b,x$ or prior change of generator has to
be supplied. Try all $k$ if unknown. Set
$$
       j=\lceil n/k\rceil,\qquad r=jk,\qquad n\le r\le2n-2 .
$$
Compute the two rational numbers $S=\operatorname{Tr}y$
and $U=\operatorname{Tr} C_j(y)$ by arithmetic modulo $f$.
In (5) write $p_h$ for the power sum of the $2n$ lifts.
Newton's identities, or the logarithm of
$1-Tw+bw^n-Tw^{2n-1}+w^{2n}$, give
$$
 p_h=T^h\quad(1\le h<n),\qquad
 p_h=T^h-h b T^{h-n}\quad(n\le h\le2n-2).
$$
Since $C_j(C_k(X))=C_{jk}(X)$, take all real candidates
$$
                 T^k=S,\qquad b=\frac{T^r-U}{rT^{r-n}} .   \tag{6}
$$
Here $T\ne0$ in §6.1. Otherwise (5) is quadratic in
$z^n$ and all its roots have solvable normal closure,
contradicting the input group. The real candidates in
(6) take only real radicals and arithmetic. Each has
solvable normal closure.

**Verify before drawing.** In the algebra of (1) compute
the characteristic polynomial of multiplication by
$C_k(X)$ and require exact equality with the monic input
$f$. This is a test of **all** coefficients over the
candidate field. Equivalently compute
$\operatorname{Res}_X(H(X),Y-C_k(X))$. If it passes,
the primitive degree argument and §6.1 apply, so (1)
is totally real. Use §5 and evaluate $C_k$ on all $n$
outputs by arithmetic. Select the prescribed label of
$f$. If every candidate fails, (4) with these degrees
and solvable settings is impossible.

In particular $k$ can be $\lfloor n/2\rfloor$ or $n-1$.
For $k\ge\lceil n/2\rceil$ only the ordinary first two
power sums of the input are required to **propose** the
settings. These classes allow growing readout degree
but reach fields already represented by the adjacent
slice. They do not bypass a field-level exclusion for
that slice.

### 6.3. More general high-degree changes with real settings

One can retain actual coefficient recovery with a low
polynomial tail. Take $R=C_k+\sum_{h=1}^d c_h C_h$ with
known real $c_h\in P$, $d\le6$, $d<k$, $n/2\le k<n$,
$k+d<n$. Assume a real slice with $T\ne0$ and all $x_i$
real. A match $y_i=R(x_i)$ requires
$$
                 S=T^k+\sum_{h=1}^d c_h T^h .
$$
Read all real solutions by crossing the power curve with
a polynomial graph of degree at most six. Reflect for
negative arguments. In the expansion $R^2=\sum d_h C_h$,
using $C_j C_h=C_{j+h}+C_{|j-h|}$, only $C_{2k}$ reaches
index $n$ or higher and its coefficient is one. Thus
$$
 b=\frac{2n d_0+\sum_{h=1}^{2k}d_h T^h-\operatorname{Tr}(y^2)}
          {2k T^{2k-n}} .
$$
Check the full resultant and total reality, then use §5.
The underlying [power and polynomial primitives](../../Pptc/Defs.lean#L226)
draw only the equation for $T$. There is no assumption
that one can draw the graph of $R$. No claim of automatic
complex descent is made for this extension.

## 7. Arbitrarily large hidden powers, even when the exponent is unknown

The following strengthens §6.1. It is independent of the
moving-cover hypothesis. Keep the assumptions of §6.1,
including (4), but put **no upper bound on $k$**.

### 7.1. Descent up to a sign [proof-review]

**Claim.** With $K=\mathbb Q(y)$ one has $x^2\in K$,
$T^2\in\mathbb Q$ and $x/T\in K$. For odd $k$ one even
has $x\in K$. The coefficients $T,b$ require at most
one real quadratic extension.

Keep $E$ as in §6.1. For any automorphism $\sigma$ of
$\overline{\mathbb Q}$ fixing $y$, write $x'=\sigma x$.
Since $C_k(x')=C_k(x)$, after exchanging inverse lifts
if necessary we have
$$
             x=z+1/z,\qquad x'=\lambda z+1/(\lambda z),
                         \quad\lambda^k=1 .
$$
If $\lambda\ne\pm1$, solve the two linear equations
for $z,1/z$ over $E(y)$, which contains $x,x'$ since
$E$ is normal. Taking the $n$ embeddings over $E$ now
gives $n$ distinct points in the torus, with
$U=z^n,V=z^{n-1}$, satisfying
$$
 \begin{aligned}
  U+1/U -T(V+1/V)+b &=0,\\
  \lambda^n U+\lambda^{-n}/U -
      \sigma(T)(\lambda^{n-1}V+\lambda^{1-n}/V)+\sigma(b)&=0 .
 \end{aligned}
$$
Indeed $U/V=z$ and the distinct input labels are
recovered by (4).

Here is the small intersection argument of [Paired
Readouts §6](Wall-Paired-Readouts.md) in this case.
We have $T\ne0$ as before. The first equation is
irreducible in the torus unless $b=0$ and $T^2=1$.
Its discriminant as a quadratic in $V$ after clearing
$V^{-1}$ is $(U+1/U+b)^2-4T^2$. The two factors
have disjoint zeros, so being a square would require
both quadratics $U^2+(b\pm 2T)U+1$ to have double
roots. The exceptional case would give only cyclotomic
lifts by factoring (5) as
$(z-T)(z^{2n-1}-T)$, impossible for our input.
Clearing by $UV$ gives two curves of bidegree $(2,2)$
without boundary components. Their intersection number
is eight on $\mathbb P^1\times\mathbb P^1$. Since
$n\ge9$, the two equations must be proportional. Compare
the two $U$ coefficients and then the two $V$ coefficients.
We obtain $\lambda^{2n}=\lambda^{2n-2}=1$, a contradiction.

Hence $x'=\pm x$, proving $x^2\in K$. The minimal
polynomial over $E$ is (1), so $T=\operatorname{Tr}_{E(y)/E}x$
transforms by the same sign. This gives $x/T\in K$.
Moreover
$$
                  T^2=\operatorname{Tr}_{K/\mathbb Q}(x^2)-2n
                                                                  \tag{7}
$$
by the second trace equation. The coefficients of the
characteristic polynomial of $T(x/T)$ are in $\mathbb Q(T)$.
For odd $k$ a negative sign would change $y$ to $-y$,
which is impossible.

### 7.2. A coefficient-only decision procedure [proof-review]

For a specified $k$ factor the ordinary polynomial
$f(C_k(X))$ **over the rationals** before drawing anything.
The desired $x$ has degree $n$ or $2n$, since
$y=C_k(x)$ and $x^2\in K$. Try each monic irreducible
factor $J$ of either degree.

* At degree $n$, $\mathbb Q(x)=K$ and $J=H$. Read $T$
  from the next-to-leading coefficient with sign reversed,
  and require $J-C_n+T C_{n-1}$ to be constant.
* At degree $2n$, the two conjugates over $K$ are
  $\pm x$. Thus $J$ is even and
  $J(X)=L(X^2)=(-1)^n H(X)H(-X)$, where $L(V)$ is
  the characteristic polynomial of $x^2$ in $K$.
  Equation (7) computes $T^2$ by negating the next-to-leading
  coefficient of $L$ and subtracting $2n$. Discard
  nonpositive values and try both real signs.

In the second case, for
even and odd $n$ respectively we must have
$$
 \begin{split}
    L(X^2)&=(C_n+b)^2-T^2 C_{n-1}^2,\\
    L(X^2)&=C_n^2-(T C_{n-1}-b)^2 .
 \end{split}
$$
Read $b$ from the coefficient of $X^n$ in the even case
after subtracting $C_n^2-T^2 C_{n-1}^2$, dividing by
two. In the odd case use $X^{n-1}$ and divide by $2T$.
Require the full resultant check of §6.2. A success
supplies a real drawing. A failure for every factor
excludes this power even with arbitrary solvable
settings. This is where descent from the nonreal
presentation is used to find the coefficients, in
addition to checking their reality.

### 7.3. A finite stopping rule if $k$ is not given [proof-review]

There is also a finite bound computable from $f$, though
far too large for a routine scan. Let $f_0$ be its
primitive integral multiple,
$$
               P(W)=W^n f_0(W+1/W),\quad A=\|P\|_1,
               \quad D=4n,\quad H_0=2^D A^4 .
$$
Write $w=z^k$, so $P(w)=0$ and $[\mathbb Q(w):\mathbb Q]
\ge n$. The lift $z$ has degree at most $D$ by §7.1.
It is nontorsion by nonsolvability of $y$. For
$1\le j\le k$ the powers $z^j$ are distinct, have degree
at most $D$ and absolute logarithmic height at most
$h(w)\le (\log A)/n$. Indeed the Mahler measure of a
primitive irreducible factor of $P$ is at most that of
$P$ by multiplicativity, and the latter is at most $A$
by its circle integral. The primitive minimal polynomial
of each $z^j$ therefore has all coefficients at most
$H_0$ in absolute value by the elementary symmetric
function bound. Counting integral coefficient lists and
their roots gives
$$
                       k\le D(2H_0+1)^{D+1}.
$$
This is a termination proof, not a suggested search
budget. The cheap trace test of §6.2 covers the entire
initial range $k<n$.

## 8. Exact replay and a prescribed exterior root

[Checks](scripts/WALL_real_fibre.py) [exact] verify the
two derivative identities for the first fibre and the
nonvanishing second derivative at a collision for
$4\le l\le35$. Uniformity comes from §3. The checks
also test (6) throughout its range on one disguised
input and check the low tail $C_7+5C_3-2C_2$.

**A complete drawing from coefficients.** Give the
following coefficients of $f$ in **ascending** order
and prescribe the root in $(-128,-127)$.
$$
 (1115,-4519,3844,5179,-7632,-1617,4732,-12,-1266,45,128,1).
$$
For $k=7$ the traces $S=-128$, $U=16272$ give
$T=-2$, $b=-1$. The multiplication characteristic
polynomial of $C_7$ modulo $C_{11}+2C_{10}-1$ is
exactly $f$. Changing just the constant term of $f$
by one preserves both traces and fails this check.

Draw the two graphs
$$
            2\cos(11\theta),\qquad 1-4\cos(10\theta).
$$
Crop to $[j\pi/10,(j+1)\pi/10]$ and $[-6,6]$ for
$j=0,\ldots,9$. The difference has sign $(-1)^j$
at $j\pi/10$. There is also an $X$-root in $(-3,-2)$
by direct signs. Degree eleven gives uniqueness in
every crop. Read the ten intersection abscissae
$\theta_j$. Construct
$$
                \boxed{\alpha=-128-\sum_{j=0}^{9}
                                      2\cos(7\theta_j)} .
$$
Indeed the ten interior outputs lie in $[-2,2]$.
Their complement has this value by the trace and is
the only root outside $[-2,2]$. The signs of $f$ at
$-128,-127$ are opposite [exact]. This selects the
requested label even though its hidden coordinate
cannot be written as $2\cos\theta$ for real $\theta$.

**Rational factorization test.** The second test makes an
input using $D_0=2$, $D_1=X$, $D_{j+1}=X D_j-2D_{j-1}$,
$r$ a root of $D_{11}-D_{10}+1$, and
$y=C_{14}(r/\sqrt2)$. The script passes only the rational
input polynomial and $k=14$ to the reconstruction. It
recovers $T^2=1/2$, $b/T=1/32$ [exact], with all eleven
slots interior by $2|T|+|b|<2$. In both tests the input
and source polynomials are irreducible of degree eleven
and define the same field. The source discriminants
are nonsquare and squarefree reduction at 13 and 17
respectively supplies a 7-cycle after taking a power.
Prime degree gives primitivity, so Jordan's theorem
gives $S_{11}$ in both tests. No group test is needed
for the sufficiency of the drawings.

**Reuse.** Run the [recognizer](scripts/RECOGNIZE_real_fibre.py)
with Python and python-flint. From the repository root

```text
python notes/algebraic/scripts/RECOGNIZE_real_fibre.py --k 7 1115 -4519 3844 5179 -7632 -1617 4732 -12 -1266 45 128 1
```

Omitting the exponent tests $1,\ldots,n-1$. The script
takes a primitive irreducible integral polynomial with
positive leading coefficient. It implements §7.2. For an
even power one sign of $T$ suffices in the quadratic case
since reflection preserves the output. The equality of
characteristic polynomials is exact. Certified root
balls, cosine inversion and ordering from Arb [interval]
give rational crops in radians labelled by increasing
rank among the input roots. Only the rational bounds
enter the drawing. The replay checks the ranks left over
in both examples. A regression test of the other parity
uses $D_{12}-D_{11}+1$ and $k=2$ to check the coefficient
of $X^{12}$ giving $b=1/64$. A miss bears only on the tested
powers, with completeness under the hypotheses of §6.1.

## 9. Descent of a single complex value of small rational degree

There is another sufficient condition when only the
specialization at infinity is available. It is on the
**forward** formula, independent of §6. The argument
uses the real input labels and Rolle's theorem. In
particular the degree bound is linear in $n$.

**Theorem [proof-review].** Let $E$ be a finite normal
solvable field of constants, containing any required
roots of unity, and keep the totally real $S_n$ or
$A_n$ input of §6.1. Suppose a separated specialization
gives
$$
                  x=g(y),\qquad g\in E(Y),\qquad \deg g=d ,
$$
where degree is the maximum of the reduced numerator
and denominator degrees. Here $y$ may be any given
totally real generator of the input field. A nonconstant
fraction of degree $d<n$ automatically gives an element
outside $E$, hence a generator over $E$ by primitivity.

1. If $x$ solves (1) over $E$ and $n>80d$, the entire
   specialization descends to **real** constants. In
   particular the prescribed root is drawable.
2. If $x^n-Tx^{n-1}+b=0$ over $E$, then $n\le9d-2$.
   This also treats the ordinary trinomial at infinity
   by reciprocating the generator.

The hypothesis on $E$ includes the cyclotomic case over
a solvable first setting. The test takes a specific
specialized generator as data. One can look for a
fraction of the indicated degree by linear equations
modulo $f$, clearing the denominator. For a known
complex constant in $E(y)$ no arithmetic in the
unknown root is required.

### 9.1. The real count

Here is the counting rule we use. On a disjoint union
of smooth projective complex curves with a real structure
take meromorphic functions $\rho,\eta$ real for that
structure. Mark real points off their zeros and poles
at which $\rho^a=\eta$, for a positive integer $a$.
On each component where
$$
                \omega=a\,d\rho/\rho-d\eta/\eta
$$
is nonzero, count the marked points by the zeros of
$\omega$ plus the number of **real** points in the
support of $\rho,\eta$ (their zeros and poles).
Indeed on a real circle without cuts, consecutive
marks give intervening critical points of
$\rho^a/\eta$, including the wraparound. After cutting
at support points at most one mark per open interval
goes uncharged. The total number of zeros of $\omega$
is at most $2g_C-2$ plus the number of support points
on the complex component $C$, since logarithmic poles
are at most simple. Components exchanged by the real
structure have no real points.

### 9.2. Trinomial outcome

Here $b,T\ne0$ by irreducibility and nonsolvability.
Use a bar on rational functions for coefficient
conjugation, fixing the variable. Set
$$
       \rho=g\bar g,\qquad
       \eta=\frac{b\bar b}{(g-T)(\bar g-\bar T)}.
$$
All $n$ real input labels are marked with $a=n-1$.
The union of supports has size at most $6d$ and at
most $3d$ on the real line, including infinity.
Indeed it lies over $0,T,\infty$ under $g$ and the
conjugate list under $\bar g$. The rule gives $9d-2$.
If $\omega$ vanishes identically then
$\rho^{n-1}=\eta$ identically, and for $n>9d-2$
both must be constant by $\deg\eta\le2d$. On the
real line $g$ would be at constant distances from
both $0$ and $T$, impossible for a nonconstant
rational function. This proves the second assertion.

### 9.3. Adjacent cosine outcome

Use a variable $Y$ and write $x=g(Y)$. Adjoin $z,h$ by
$$
 z+1/z=x,\qquad
 (1-T/z)h^2+b h+(1-Tz)=0.                                 \tag{8}
$$
The second equation is chosen so that at a marked
input we can put $h=z^n$ by (1). Adjoin $w,k$ by the
conjugate equations with $\bar g,\bar T,\bar b$.
Take **all** components of the normalized cover of
the $Y$-line, with the real structure exchanging the two
pairs under conjugation. This is the product of four
quadratic covers over the generic point, since the
second discriminant in (8) is
$$
                   \Delta(x)=b^2-4(1+T^2-Tx).
$$
The four radicands are $g^2-4,\Delta(g)$ and their
conjugates. Use the full separable algebra even if
some of the square roots already belong to another
factor. Its total degree is 16. As in §7.1 we have
$T\ne0$ and the cyclotomic factorization case is
impossible.

Every input label gives **two real marked points** on
this cover. Each inverse choice of $z$ specifies
$h=z^n$, $w=\overline z$, $k=\overline h$.
There is no ambiguity from normalization. At a marked
point $x$ has degree $n$ over $E$, so avoids
$\infty,\pm2,T+1/T$ and the zero of $\Delta$, and
similarly on the other side. Thus all four quadratic
extensions are unramified there. Take
$$
                    \rho=zw,\qquad \eta=hk,\qquad a=n.
$$

Here are the counts, summed even over disconnected
covers.

* Each quadratic radical has at most $2d$ branch
  values. The total ramification is at most $64d$.
  Indeed each branch value in a quadratic step costs
  at most eight after counting the other three choices,
  by pullback or by ramification index at most two in
  the multiquadratic cover. Riemann–Hurwitz bounds the
  sum of $2g_C-2$ on **any subset** of components by
  $64d$, dropping the negative degree terms.
* Zeros and poles of $z,h$ lie above
  $g=\infty$ or $g=T+1/T$, by (8). The same holds for
  the conjugate pair. The total support is at most
  $16\cdot4d=64d$. Its real part lies over at most
  $2d$ base points because the two lists agree on
  real arguments, hence has at most $32d$ points.
* On any component $\deg z\le8d$, by the degree of
  $z+1/z$. Also $\deg h\le2\deg z$ by clearing (8)
  to a relation of bidegree at most $(2,2)$.
  The same bounds hold for $w,k$. Thus $\deg\eta\le32d$.

By §9.1 at most $160d$ marks lie where the differential
is not identically zero. If $n>80d$, some component with
a real mark has $\omega=0$ identically. There
$\rho^n=\eta$ identically by the mark, so the last degree
bound forces both $\rho,\eta$ constant.

It remains to decide whether that constant modulus
can give a nonreal solution. Set $U=h,V=h/z$. The
first equation in the torus of §7.1 holds. The conjugate
one holds with
$$
                 U'=\eta/U,\qquad V'=(\eta/\rho)/V .
$$
Since $z$ varies, this gives infinitely many common
points. Irreducibility and coefficient comparison as in
§7.1 force $\eta^2=(\eta/\rho)^2=1$. At the real mark
both constants are positive. Thus $\rho=1$, so
$|z|=1$ and this $x$ is real. Consequently $g=\bar g$
modulo $f$, and even as rational functions since $2d<n$.
All $x_i$ are now real, so $T,b$ are real too.

**The drawing.** Real elements of $E$ are available by
real solvable closure. In particular one can take the
real parts of the supplied coefficients using
$(g+\bar g)/2$ for the fraction. This does not require
separately real numerator and denominator in a given
presentation. Invert the change in the input algebra
as in §5, draw (1) and recover the prescribed input
label. The proof of §9 uses no common-zero estimate
from the earlier bounded-degree arguments.

## 10. Decision

For the adjacent slice with a supplied moving generator,
the complex place can be avoided entirely. Given a
single complex specialization, the power relation and
the small rational degree test give separate ways to
recover a real drawing. The first of these can be
tested from the input polynomial alone. The second
applies to supplied cyclotomic presentations within the
degree bound of §9.

The remaining gap is existence for a prescribed field.
A general element of $E(y)$ can have rational degree
near $n/2$. The estimate in §9 cannot force reality
there. There is also no reason so far that a prescribed
generator has the special form (4). Neither criterion
covers an arbitrary point at infinity, and the existence
of a moving formula on the first cover remains open.
