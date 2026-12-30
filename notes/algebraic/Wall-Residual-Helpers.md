# Can one square identity produce both helper orbits by division?

2026-12-28 UTC · Codex (GPT-6) · full $P$, Front 4 · [proof-review]

## 0. The constructive test

Start with a prescribed real input $s$ over the available
field $F$, and $K=F(s)$ of degree $n\ge9$ with no proper
intermediate field. This includes the alternating and symmetric
targets. Seek two or more smaller equations in $T$ with
product $G\in F[T]$, supplying distinct positive definite
quadratics $Q(T,X)$ at their roots. To make the ratios at
$s$ square as in [Helper comparison](Wall-Helper-Comparison.md)
and [Offset Ampleness §2](Wall-Offset-Ampleness.md), try a
single polynomial $W\in K[T]$ with a common twist $c\in K^\times$,
\[
              W(T)^2-c Q(T,s)=G(T)L(T).                         \tag{1}
\]
Try to obtain $G$ by division, leaving only a small factor
$L$ over $K$. At a helper root $\tau$ this supplies the actual
representative $W(\tau)$, so shared $c$ cancels. For $n+1$
distinct positive forms and available helper roots the
[guarded crossing](../generalization/ALGEBRAIC-LENGTH-BOUND.md)
§6 gives the input. This is a prospective mechanism, with
no claim that a general helper is drawable.

Test whether the missing coefficients at infinity constrain
$L$ independently of the size and factorization of $G$. If
the constraint bounds $n$ uniformly for bounded residual
degree, this excludes recovering both orbits by such division,
including with a moving generator. If the conditions have
positive-dimensional fibres, check whether varying the roots
there changes the square ratios. Check the multiplicity
calculation by truncated series, including repeated roots,
and test where the coefficient gap disappears. One hour
of computation for these proof steps. No target search.

## 1. Bound [proof-review]

Work in characteristic zero. Write $Q\in F[T,X]$ of degree
two in $X$. Its coefficient vector as a quadratic in $X$
is projectively nonconstant in $T$, and its discriminant in
$X$ is not identically zero. These are necessary for the
intended distinct positive definite forms. Rational
parametrizations with cleared square denominators are allowed.
Put $d=\deg W$, $h=\deg_T Q$, $\ell=\deg L$. Suppose
\[
                         d\ge h+\ell+1.                         \tag{2}
\]
Normalize $G,W,L$ to be monic, adjusting $c$ by a square.

**Theorem.** A constant residual factor is impossible. For
$\ell\ge1$, (1) implies
\[
                 n\le\min\{(4\ell)^\ell,(8\mathrm e)^\ell\}
                   \qquad\text{if }d\ge2(h+\ell+1).             \tag{3}
\]
Thus no fixed residual degree works in unbounded input
degrees in this range, even with $G$, $s$ and the coefficient
functions chosen separately on each input. In particular
fixed $h,\ell$ cannot work for all degrees by supplying $n+1$
distinct forms, since $2d=\deg G+\ell$ would grow.

Here is a sharper bound that also covers (2) alone. Cancel
the largest monic $C$ with $C\mid W,\ C^2\mid L$, writing
$W_0=W/C$, $L_0=L/C^2$. Put
\[
   a=\deg W_0,\quad b=\deg L_0,\quad H=h-2\deg C .
\]
Then $b>0$. Write $m_1,\ldots,m_j$ for the multiplicities
of the distinct roots of $L_0$ and $v_e$ for the number of
these multiplicities equal to $e$. Put
\[
       q=\left\lfloor\frac{a-H-1-j}{b}\right\rfloor,\qquad
       A=a+qb .
\]
Then
\[
         n\,(q+1)^j\prod_e v_e!\ \le\ \prod_{i=1}^j(A+i).       \tag{4}
\]
For example $\ell=1$ gives $n(d-h-1)\le2d-h-1$ for $d\ge h+2$.
For $\ell=2$ with distinct roots and fixed $h$, the upper bound
for $n$ in (4) tends to eight as $d$ grows.

## 2. The constant case [proof-review]

We first rule out $W^2/L\in F(T)$. Otherwise (1) makes
$c Q(T,s)/W^2$ rational over $F$. Remove the content of
$Q$ in $F[T]$ and call the primitive part $P$. At every
conjugate $s_i$ the polynomials $P(T,s_i)$ have the same
square class over $\bar F(T)$, since ratios are squares
after extending constants. An odd-order finite zero would
therefore occur on every slot. This contradicts primitivity,
since a quadratic cannot vanish at all the $s_i$ unless all
its coefficients vanish. Hence every $P(T,s_i)$ is a square
over $\bar F[T]$.

Let $m=\deg_T P>0$. This degree is preserved at each $s_i$
because its leading coefficient has degree at most two in
$X$. The discriminant of $P$ in $T$ is nonzero. Indeed a
repeated factor of positive $T$ degree in the bivariate
polynomial would either depend on $X$, contradicting the
nonzero quadratic discriminant, or divide the content.
The discriminant in $T$ has $X$-degree at most $4m-4$ by
homogeneity. But at each $s_i$ it vanishes to order at least
$m/2$: the Sylvester matrix with the $T$ derivative has
corank at least $m/2$ there, and the leading coefficient is
a unit locally. Thus $nm/2\le4m-4$, impossible.

It follows that the coefficients of the rational function
$W_0^2/L_0$ generate $K$ over $F$ by primitivity of the
extension. In particular its $n$ conjugates are distinct.
Cancellation is legitimate since $C^2$ divides the remainder
in (1), whose degree is exactly $h$. We have
$W_0^2-G L_0$ of degree $H$ and $a\ge H+b+1$.
If $b=0$, $W_0$ is the monic polynomial part at infinity
of $\sqrt G$, contradicting the preceding conclusion.

## 3. Amplifying the missing coefficients [proof-review]

Write $z=1/T$ and reverse monic polynomials in their own
degrees, so $w,g,l$ reverse $W_0,G,L_0$ and have constant
term 1. Then
\[
                   w=\sqrt{gl}\pmod {z^{2a-H}}.                 \tag{5}
\]
Only the formal series of constant term 1 is used. Introduce
$j$ variables $x_\nu$ for the distinct roots, so that
$l_x=\prod_\nu(1-x_\nu z)^{m_\nu}$. Take the $j$ polynomials
\[
       P_i(x)=[z^{A+i}]\sqrt g\, l_x^{q+1/2},
                             \quad i=1,\ldots,j .               \tag{6}
\]
Their degrees are at most $A+i$ and $A+j<2a-H$ by choice
of $q$. Each ordered root tuple of a conjugate is a common
zero of order at least $q+1$ in **each** equation. Indeed
at such a tuple write $l_x=l+\Delta$ where $\Delta$ lies
in the maximal ideal of the tuple. Modulo its $(q+1)$st
power and modulo $z^{2a-H}$ the series in (6) is
\[
      w\sum_{u=0}^q {q+1/2\choose u}l^{q-u}\Delta^u.
\]
Its $z$ degree is at most $a+qb=A$. This explains why the
multiplicity increases with the witness degree.

**Isolation.** Suppose a positive-dimensional irreducible
component through that tuple survives (6), and work over
its function field over $\bar F$. Let $V$ be the truncation
of $\sqrt g\,l_x^{q+1/2}$ through degree $A$. By (6) it
agrees through degree $A+j$. For every derivation $\partial$
on the parameter field fixing $\bar F$, the polynomial
\[
 \prod_\nu(1-x_\nu z)
     \left(\partial V-(q+1/2)V\,\partial l_x/l_x\right)
\]
has degree at most $A+j$, since the logarithmic derivative
has just the indicated simple denominators, including the
formula $-z\,\partial x_\nu/(1-x_\nu z)$ at a zero root.
It vanishes modulo $z^{A+j+1}$ by differentiation, so is
identically zero. Hence $V^2/l_x^{2q+1}$ is constant in
the parameters. Here one can use a separating transcendence
basis in characteristic zero and the common kernel of its
partial derivatives. Since the denominators have constant
term 1, the identity specializes at our original tuple.
There $V=w l^q$, so the constant rational function of $z$
is $w^2/l$.

Reverse again, now padding $V$ to degree $A$ and $l_x$ to
degree $b$. The two sides have the same reversal factor
since $2A-(2q+1)b=2a-b$. Each distinct root of $L_0$ must
remain among the $x_\nu$. At a repeated root $W_0$ is
nonzero by maximal cancellation, so $W_0^2/L_0$ has a pole.
At a simple root the order is odd, even when $W_0$ vanishes.
In either case an expression as a square divided by an odd
power requires the root in the denominator. There are exactly
$j$ variables for those $j$ distinct constants. They cannot
vary, a contradiction.

**Counting.** Each isolated zero contributes at least
$(q+1)^j$ to the local length. For example, if $I$ is the
ideal of the $j$ equations in the regular local ring with
maximal ideal $\mathfrak m$, then $I^r\subseteq
\mathfrak m^{(q+1)r}$. The successive quotients $I^i/I^{i+1}$
are generated over the residue algebra by at most
$\binom{i+j-1}{j-1}$ monomials. Compare the resulting upper
bound $\binom{r+j-1}j\operatorname{length}(R/I)$ with the
length of $R/\mathfrak m^{(q+1)r}$ and let $r$ grow.
The [isolated-zero Bézout inequality](https://openmaths.org/courses/intersection-numbers-and-positivity/bezouts-inequality-for-isolated-zeros.html)
(also Fulton, *Intersection Theory*, Thm 12.3) gives the
upper bound in (4) even with other components. Different
conjugates give different $L_0$ since (5) determines $w$
from $l$, and roots with equal multiplicity can be permuted
freely. This proves (4).

Finally if $d\ge2(h+\ell+1)$ then $a\ge2(H+b+1)$ as well.
Thus $q+1\ge a/(2b)$ and $A+j<2a$. This gives
$n\le(4b)^j/\prod_e v_e!$. The $j!/\prod_e v_e!$ orderings
of the multiplicities are compositions of $b$, hence at most
$2^{b-1}$. Also $(4b)^j/j!\le(4b)^b/b!\le(4\mathrm e)^b$.
This proves both estimates in (3), with $\mathrm e$ Euler's
number. In particular residual degree must grow at least
logarithmically in this range.

## 4. Scope

The obstruction applies to any number of independent or
entangled helper orbits satisfying (1)–(2). It needs no
Galois hypothesis on the helpers and no fixed initial shifts.
It does **not** rule out the unrestricted Chinese remainder
representative of the square roots: typically its degree is
close to $\deg G$ and $\ell$ grows with that degree. Nor does
it bound arbitrary towers or cover an unrestricted rational
witness whose denominator removes the gap (2). It decides
the proposed division mechanism in the bounded residual range.

**Replay [exact].** [Standard-library script](scripts/WALL_residual_helpers.py).
Take $W=T^{14}+T+3$ and $L=(T-1)^2(T+2)$ and obtain $G$
as the quotient of $W^2$ by $L$. The two equations of degrees
at most 24 and 25 both vanish through order three at the
ordered pair, and at least one has order exactly four.
The script tests jets in five directions and checks the
truncated square by multiplication. With $G=T^5-1$,
$L=T+x$ and $W$ the polynomial part of $\sqrt{GL}$, the
remainder has degree $2=d-1$ for every nonzero $x$, with
leading coefficient $5x^4/64$. There is no coefficient gap.
These controls are identities for division and multiplicity.
No positivity or acquisition example is inferred from them.
