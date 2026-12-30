# Independent auxiliary equations for all critical shears

2026-12-27 UTC · Codex · full $P$

**Test.** For every totally real squarefree input $f$ of degree
$d\ge5$, seek offset witnesses over the fields of independent
equations of degree $2^{d-2}-1$ having just one real root.
Project to the squares $w_i^2=A+B p_i$ on all conjugate slots,
with $p_i=(x_i-a)^{-2}$. Use a tangent hyperplane through the
all-ones point to forbid other real points by strict concavity.
Then keep the point but tilt the hyperplane. The remaining
real intersection must give $B/A>0$ and supply exact coefficients
from the one real root. If another sign choice survives, or a
required functional cannot be specified over the input field,
this approach fails. Success gives a uniform parallel reduction
to unique real roots at every Legendre index. Test the resulting
norm polynomial exactly in a small case, with no input root used
as a coefficient.

**Target check.** At 23 and 24 use the nine centers $-1$ through
$-9$. Try the centered reciprocal-square weights at a rational
pole, adjusted by a linear combination of $1,p$ to meet the
moment conditions. Test signs by exact characteristic polynomials
in the unsplit input algebra. If the bounds hold, write the nine
equations as symmetric products with rational settings. If signs
fail use rational interpolation instead.

## 1. Uniform result [proof-review]

Let $f$ be monic with $d\ge5$ distinct real roots, over a real
field $F\subseteq P$. There is a list of $d-2$ **independent**
polynomials over $F$, each of odd degree at most $2^{d-2}-1$
and with exactly one real root, which is positive. If those
roots are in $P$, then **every root of $f$ is in $P$** by
explicit offset drawings. Independent here means that writing
each polynomial uses only $f$ and rational choices. No claim
of probabilistic or field-theoretic independence is intended.

In particular take $f(c^2)\propto P'_n(c)/c^{[2\mid n]}$ with
$d=\lfloor(n-1)/2\rfloor$. The inputs have $d$ distinct roots
in $(0,1)$ by the simple roots of the Legendre polynomial,
interlacing and parity. This works at **every** index with $d\ge5$.
Through $d=10$ use [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
[Lean] directly. When $d=0$ there is no nonzero critical point.
The test at $d=11$ is made completely explicit below. It trades
the smaller [degree-35 auxiliary](LEGENDRE-SHEARS.md) for parallel
equations **over the original rational field**. Acquiring the
auxiliary roots in $P$ above the known range is open in both
constructions.

## 2. The signed product [proof-review]

Write $x=X\bmod f$ in $K=F[X]/f$ and use $T$ for trace.
Take a rational $a$ smaller than all roots and put
$p=(x-a)^{-2}$. Use subscripts for values at the real slots.
For $C\in K$ with $T(C)=0$ define
\[
 N(u)=\prod_{\sigma_1=1,\ \sigma_2,\ldots,\sigma_d=\pm1}
          \left(\sum_i \sigma_i C_i\sqrt{1+up_i}\right).            \tag{1}
\]
As a polynomial in $z_i=C_i\sqrt{1+up_i}$ the product is even
in each variable. Flipping the first sign negates an even number
of factors. Exchanging the first index with another negates
$2^{d-2}$ factors, also even. Thus (1) is a symmetric polynomial
in $z_i^2$, with integer coefficients, of total degree $2^{d-2}$.
Compute it using the characteristic polynomial of multiplication
by $C^2(1+up)$ in $K$. This uses no roots of $f$. The degree
in $u$ is at most $2^{d-2}$.

Choose one interior slot $j$ of the ordered $p_i$. Require only
one negative $C_j$, with all others positive. Write
$b_i=C_i/(-C_j)$ for $i\ne j$, so $\sum b_i=1$. Impose
\[
 \begin{split}
 \delta&=T(Cp)>0,\qquad T(C/(x-a))<0,\\
 \delta/(2p_j)&<2\min_{i\ne j} C_i
                     \min_i\left(1,\sqrt{p_i/p_j}\right).          \tag{2}
 \end{split}
\]
These data always exist. Start with a strictly positive convex
combination of the other $p_i$ equal to $p_j$. At this unperturbed
choice the square-root moment is strictly negative by strict
concavity. Shift a little mass toward a larger $p_i$. The
inequalities are now open on the trace hyperplane. The $F$-points
there are dense using any basis and the invertible real evaluation
matrix. For rational input, enumerate rational choices and test
the strict signs by rational root isolation. See §4 for settings
that need no approximations.

**Counting real solutions.** Consider real projective vectors
$[w_i]$ with $w_i^2=A+Bp_i$ and $\sum C_iw_i=0$. If $w_j=0$
then all are zero by interiority. Normalize $w_j=1$ and put
$v=B/(A+Bp_j)$ using the pre-normalization values. The other
squared entries are $1+v(p_i-p_j)$. On their joint nonnegative
interval consider
\[
 L(v)=\sum_{i\ne j} b_i\sqrt{1+v(p_i-p_j)}-1.
\]
It is strictly concave, with $L(0)=0$, $L'(0)>0$ and
$L(1/p_j)<0$. Thus it has just one further zero, simple and
in $(0,1/p_j)$. On the whole interval where $L\ge0$ the excess
is bounded above by $L'(0)/p_j$. Reversing even one sign costs
strictly more than that by (2). Outside that interval reversing
signs only decreases the sum. This proves there are precisely
two real projective solutions, at $u=B/A=0$ and
$u_*=v/(1-vp_j)>0$. No solution was lost at $A=0$.

**Discarding spurious real parameters.** A real parameter at which
some radicals are imaginary could still give a nonreal vector.
At a nonbranch value $u$ with both positive and negative radicands,
vanishing of a signed sum forces its real and imaginary parts to
vanish separately. Conjugate sign patterns then occur in distinct
pairs of equal vanishing order. The multiplicity of such a zero
of $N$ is even. At a branch value with one zero radicand group
the two signs there first. Each resulting factor is
$S(u)^2-C_i^2(1+up_i)$, where $S$ sums the remaining terms.
If all remaining radicands have one sign a zero would give a
real projective solution, already excluded there. Otherwise
the same conjugate pairing of the remaining patterns works.
All $C_i$ are nonzero. At $0$ and $u_*$ there is just one
vanishing sign pattern, of order one by the derivative test.

Divide $N$ by $u$. Keep each irreducible factor of odd multiplicity
once and discard the even multiplicities. This takes just squarefree
decomposition by gcds. The result has exactly one real root $u_*$,
and is squarefree, hence of odd degree at most $2^{d-2}-1$.

## 3. Recovering the squares and drawing [proof-review]

Take the gradient of (1) in the **unconstrained** slot weights
at $u_*$. At a single vanishing factor it equals
$\gamma(\sqrt{1+u_*p_i})_i$ with one nonzero real common multiplier,
up to simultaneous sign. The gradient is an element $g$ of
$K\otimes_F F(u_*)$. To compute it, differentiate (1) at fixed $u$
along each basis vector of $K$, then solve for $g$ using the
nondegenerate trace pairing. In particular
\[
                    ((x-a)g)^2=\lambda((x-a)^2+u_*),\qquad
                    \lambda=\gamma^2>0 .
\]
Recover the scalar by division in this algebra. Division by
$\sqrt\lambda$ now gives the desired square root in the extended
algebra. All slots have the same sign, and a common reversal
can be chosen by the trace.

Choose $d-2$ distinct centers and suppose the auxiliary roots
are in $P$. Work over the common coefficient field inside $P$
after the positive square roots. Each of the positive definite
quadratics $Q_j=(X-a_j)^2+u_{*,j}$ now has a square root in the
input algebra, positive at every slot. Thus the $d+1$ columns
\[
              1,\ x^2,\ x^3,\quad
        (a_j x-a_j^2-u_{*,j})/\sqrt{Q_j(x)}
\]
are dependent in a space of dimension $d$. At every real root
this gives a relation of precisely the type of
[Offset Ampleness §1, Lemma 1](../algebraic/Wall-Offset-Ampleness.md).
Use the cubic Bézier base and the affine images of signed offsets
there, with a large circular offset added and removed to keep all
intermediate arcs regular. The horizontal intersection and the
circle on the penultimate arc recover the slope even at a singular
endpoint. This uses the full toolkit in
[Defs](../../Pptc/Defs.lean), with no closure assumption on
irreducible factors of the input after adjoining the data.

## 4. The two lists of rational equations [proof-review, exact]

At $n=23,24$ use $a=-k$, $1\le k\le9$. Let $b$ be the entry of
the table divided by 100. For each column use
\[
 \begin{aligned}
 R&=(x-b)^{-2}, &D&=1-11R/T(R), &U&=p-T(p)/11,\\
 C&=D+U\frac{10^{-6}-T(Dp)}{T(Up)} .
 \end{aligned}                                                     \tag{3}
\]

| $n$ / $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|23|18|19|29|29|29|29|29|29|29|
|24|22|22|24|33|33|33|33|33|33|

[shear_settings.py](scripts/shear_settings.py) checks $T(C)=0$,
$T(Cp)=10^{-6}$ and $T(C/(x-a))<0$. The characteristic polynomial
of $1/8-C$ has one sign variation and nonzero constant term.
Thus exactly ten $C_i$ exceed $1/8$, and the remaining one is
negative by trace. The two strict moment signs force the negative
slot to be interior. Since $1/100<p_i<1$, the left side of the
last inequality in (2) is below $1/20000$ and the right side
exceeds $1/40$. This certifies all eighteen equations (1), (3)
in product form. Each residual odd part has degree **at most 511**.
The equations are specified without expanding them or claiming
irreducibility.

[shear_offsets.py](scripts/shear_offsets.py) tests the complete
algebraic recovery in degree five at $n=11$. It constructs the
symmetric polynomial in (1), then checks each of three residual
septics by exact root counts. At **all seven** parameter roots in
each case the gradient gives the square identity with invertible
scalar, by remaindering in the parameter algebra. This is a test
of the formula. The target settings above use the general proof.

## 5. Are the rational equations smaller than the bound?

**Test.** Force exact degree and squarefreeness in the full
eighteen equations by evaluating the signed product modulo
several primes. Try to isolate a common small factor degree
in the Frobenius cycle patterns. A factor containing the only
real root with degree at most ten would solve that offset column.
If no reduction in degree survives, record the consequence for
the actual equations. The test concerns these settings only.

**Field test.** If irreducible, test for the full symmetric group
and whether the eighteen splitting fields retain independent
alternating actions. Small groups or equal fields could allow
reuse across centers. Full independence would mean that any
attempt using the equations as written must acquire separate
fields. This concerns the cost of this auxiliary choice only.

### 5.1 Results [proof-review, exact mod p]

All eighteen $N(u)/u$ have degree **exactly 511**, are irreducible
and have group $S_{511}$. No further multiplicity removal is
needed. All eighteen splitting fields are different. The field
generated by the nine positive roots for either input has degree
$511^9$ and exactly one real embedding. Jointly the degree is
$511^{18}$. This is a limitation of these particular settings.

[shear_norms.py](scripts/shear_norms.py) avoids a large formal
expansion. At a good prime above 1024 with a simple rational slot
numbered 1, put $a_i=C_i^2(1+up_i)$ at each of 514 consecutive
values starting at zero. Remove the first linear factor from
the characteristic polynomial of the $a_i$ and reverse to give
$Q(Z)=\prod_{i>1}(1-a_i Z)$. Read $s_j=\sum_{i>1}a_i^j$ from
$-ZQ'/Q$. Compute truncated series through $D=512$ using
\[
 E(Z)=\exp\left(\sum_{j=1}^D s_j [t^j]\log\cosh(\sqrt t)\ Z^j\right),
 \qquad
 G(Z)=\exp\left(-D\sum_{j=1}^D \frac{(2j)!}{j}[Z^j]E\ Z^j\right).
\]
Indeed $E$ is the product of the ten cosh series, hence the
exponential generating series of the even moments of the signed
sums $L=\sum_{i>1}\pm\sqrt{a_i}$. For one representative per
pair $\pm L$ the sum of $L^{2j}$ is $D(2j)![Z^j]E$. Therefore
$G=\prod(1-L^2Z)$ for the 512 representatives. Evaluate its
degree-512 reversal at $a_1$ to obtain $N$. The use of signed
symbols here needs no extraction of finite-field square roots.
All needed denominators are units. Interpolate by finite
differences, checking the extra value and $N(0)=0$. Series
recurrences reduce products before summing at most 512 terms,
well within the signed 64-bit range for the primes used.

For each row the replay retains full-degree squarefree reductions
and intersects the subset sums of the factor degrees. Only 0 and
511 remain, proving irreducibility. The table lists the last
prime used, a prime with an isolated prime cycle and its length,
and a prime with odd Frobenius.

| $n$ | $k$ | last | cycle prime | length | odd |
|---:|---:|---:|---:|---:|---:|
|23|1|1187|1051|113|1051|
|23|2|1097|1033|379|1049|
|23|3|1063|1049|83|1033|
|23|4|1069|1069|239|1051|
|23|5|1061|1049|283|1061|
|23|6|1097|1097|89|1033|
|23|7|1063|1051|173|1033|
|23|8|1051|1051|113|1033|
|23|9|1097|1049|277|1097|
|24|1|1051|1039|79|1031|
|24|2|1063|1049|461|1039|
|24|3|1049|1031|103|1031|
|24|4|1051|1031|173|1031|
|24|5|1063|1063|499|1039|
|24|6|1061|1049|163|1039|
|24|7|1061|1031|167|1049|
|24|8|1049|1039|449|1031|
|24|9|1061|1051|457|1061|

Since $511=7\cdot73$, a prime cycle longer than 73 excludes
every nontrivial block size. It cannot move a block or fit in
a block. Each displayed length is at most 508, hence
[Jordan's theorem](https://arxiv.org/pdf/1209.5169#page=1)
applies. For every two rows the script finds distinct cycle
types at a common good prime, separating the fields as in
[Legendre shears §4.1](LEGENDRE-SHEARS.md).

For independence, let the joint group be the subgroup of the
product with surjective coordinate projections. In each pair of
coordinates the kernel of one projection maps onto at least
$A_{511}$ in the other, since the fields differ. For a fixed
coordinate take iterated commutators of these kernels for all
other coordinates. They are supported only at that coordinate
and still give $A_{511}$ there by perfectness. Thus the joint
group contains the entire alternating product. This gives
transitivity on all $511^{18}$ tuples as claimed. At each
coordinate there is only one real choice. No conclusion about
how to draw those choices follows from their unique reality.
