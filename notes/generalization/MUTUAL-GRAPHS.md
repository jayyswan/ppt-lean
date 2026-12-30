# Two polynomial graphs through a prescribed root set

2026-12-27 UTC · Codex · Full $P$ · [proof-review]

## Test

Try to acquire the degree-eleven critical squares in
[Legendre shears](LEGENDRE-SHEARS.md) by two **distinct** sextic
graphs. The intermediate coordinate will be a nonlinear polynomial
in the root. Thus this can evade a term bound on the original
coordinate. Target the following uniform statement. Every monic
polynomial of degree $2d-1$ has an inverse pair of degree-$d$
graphs modulo that polynomial, with both graphs defined over the
input field after allowed steps. Test the degeneration to two
coincident lines by separating the first nonzero composition term.
If its Jacobian is invertible there is a genuine real branch for
every input. If the coefficients descend along this branch, set
$d=6$ and draw. A high-degree obstruction along a section requires
a different way of leaving the coincident lines.

## 1. A branch through the identity

Let $f$ be monic of degree $2d-1$, $d\ge2$, and work in the free
algebra $A=F[X]/f$ over a characteristic-zero real field $F$.
With a parameter $s$, take a monic $U$ of degree $d$, with zero
constant and linear terms, and an arbitrary $V$ of degree at most
$d$. Put
\[
        G=X+sU,\qquad H=X-sU+s^2 V.
\]
Both graphs can be drawn when $d\le6$ and the data are in $P$.
The equations after canceling $s^2$ are
\[
 0=V(X+sU)-\sum_{j=1}^d s^{j-1} U^j U^{(j)}(X)/j!\pmod f.         \tag{1}
\]
At zero they reduce exactly to
\[
                        V=UU'-d f.                               \tag{2}
\]
Indeed the leading coefficient of $UU'$ is $d$. Setting degrees
$2d-2$ down to $d+1$ to zero on the right gives $d-2$ equations,
triangular in $[X^i]U$ for $i=d-1,\ldots,2$, with diagonal $d+i$.
The coefficients of $V$ are then forced. The Jacobian of (1) in
these $2d-1$ unknowns is invertible at the resulting $F$-point.
Hence this is a smooth point of a unique algebraic curve component
defined over $F$, étale over $s$ there. The implicit function
theorem gives real solutions for **every sufficiently small real
nonzero $s$**. They have exact degrees $d,d$. The $X^d$ coefficient
of $H$ is $-s+O(s^2)$. For algebraic input and small rational $s$
these solutions are algebraic by the isolated-point property.

For every such solution $H(G(X))-X$ has degree $d^2$ and contains
$f$ as a factor. All real roots of $f$ are isolated crossings of
$Y=G(X)$ with $X=H(Y)$. The residual factor after division by
$s^2 f$ specializes to the nonzero constant $-d$, so on any fixed
bounded interval the real crossings are precisely the desired
ones for small $s$. For $d=6$ both graph constructors are covered
by [Defs](../../Pptc/Defs.lean) and the axes can be interchanged by
[Transforms](../../Pptc/Geometry/Transforms.lean). The conclusion
in $P$ requires coefficients in $P$. Algebraicity, smoothness and
formal power series over the input field alone do not give that.

**Tests of the branch.** For the two shear inputs check the actual
composition support through its first possible nonzero terms. Try
to recover the quadratic coefficient of $U$ by a low-degree
equation over the parameter $s$. If a relation of degree at most
ten and coefficient degree at most 30 appears, check it exactly
and try to recover the remaining coefficients. If not, record
the rank obstruction with those bounds. Independently, instead
of a power-series approximation, certify isolated real algebraic
graph data at an explicit rational $s$ and bound all extraneous
crossings on the shear interval. This tests the geometry, not
membership of the algebraic coefficients in $P$.

**Alternative specialization.** Allow the intermediate coordinate
to be $G=(X-a)^j+bX$, $2\le j\le6$, with independent center and
linear term. Test *all* specializations over algebraic coefficients
by asking for rank loss of the seven columns $1,G,\ldots,G^6$
modulo $f$ together with $X$. If the minors have a common point,
isolate its coordinate field and recover the outer sextic. If not,
it excludes this slice only. This test allows $b=0$ and is
independent of the perturbative ansatz. It includes all quadratic
and cubic intermediate polynomials after affine normalization.

## 2. An explicit algebraic solution and its limitation [proof-review, exact]

Use $d=6$ and replace the original square polynomial by
$f(X)=16^{-11} f_{\rm square}(16X)$. This simply divides every
target abscissa by 16. Take $s=2^{-320}$, or any real $s$ with
$0<|s|\le2^{-320}$. For each of 23 and 24 there is exactly one
solution of (1) in the closed coefficient ball of radius $2^{-240}$
about the rational seed (2). Its graphs have exactly the eleven
prescribed crossings over $[0,1]$. This is an existence and
isolation result over the real numbers. At rational $s$ it specifies
algebraic coefficients without first specifying any shear root.

Here and below use the sum of absolute coefficients as norm,
adding the two norms on pairs. The script
[mutual_graphs.py](scripts/mutual_graphs.py) verifies rationally
that $\|f-X^{11}\|<1/2$. Remaindering cannot increase the norm.
Indeed replacing a highest power by its reduction cannot increase
it. At the seed $\|U\|<5/4$, $\|V\|<1/4$, and the inverse of
the Jacobian $J$ of (1) has induced norm 1. These checks use
exact arithmetic, including the column sums of the inverse.

Call the left-hand polynomial on the right of (1) $R$ before
reduction. On the ball, $\|U\|\le3/2,\|V\|\le1/2$. The sum of the
norms of all its coefficients in $s$ is at most
$2(1+2)^6<2^{11}$ by expanding the two compositions, taking
account of the canceled factor $s$. The corresponding bound on
their first derivatives in the coefficient variables is $2^{14}$.
For a unit input the outer coefficient variation costs at most
$3^6$ and the inner variation costs at most $2\cdot6\cdot3^5$.
The derivative at $s=0$ varies from its value at the seed by
at most $12\rho$ for radius $\rho$ since the nonlinear part is
$-UU'$. Thus the iteration subtracting $J^{-1}(R\bmod f)$
from the current coefficient pair is a contraction with constant
$12\rho+2^{14}|s|<1/2$, moving the center by at most
$2^{11}|s|<\rho/2$. The Jacobian remains invertible. This proves
the claimed isolation and, for rational $s$, algebraicity.

In the ordinary polynomial ring $\|R+6f\|\le2^{14}\rho+2^{11}|s|$.
Since $\|f W\|\ge\|W\|/2$ by the tail bound, $R/f$ cannot vanish
on $[0,1]$. Moreover the actual cleared composition $H(G)-X$
has **every degree from 0 to 36 present**. For degree $i$ the
first possible term in $R$ has $s$-order
$j=\max(0,\lceil(i-11)/5\rceil)$. At the seed the coefficient
is the degree-$i$ term of
\[
  V^{(j)}U^j/j! - U^{(j+1)}U^{j+1}/(j+1)! .
\]
All 37 absolute values exceed $2^{-180}$ on each input by the
replay. Later terms and movement of the seed cost at most
$2^{14}\rho+2^{11}|s|$ after removing $s^j$, proving nonvanishing.
The engine here is the actual composition of two sextics as
an intersection. It does not require a degree-36 graph.

### 2.1 An auxiliary field independent of the target

For number field input, the coefficient solution can be chosen
arbitrarily near (2) with its field **linearly disjoint from any
specified finite extension of the input field**. In particular
over $\mathbb Q$ the two degree-eleven shear splitting fields can
both keep their entire groups after adjoining the graph data.
This assertion varies $s$ and does not certify disjointness at
the particular value $2^{-320}$.

Indeed the smooth rational point belongs to a unique geometric
component, defined over the input field by uniqueness. Its function
field is regular over that field. The projection to $s$ is
nonconstant and generically finite of some degree $D$. After
extending constants by the specified finite extension of degree
$r$, the same function field with the extra constants has degree
$rD$ over the original rational function field. Use
[Hilbert irreducibility, Serre §3.4](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=40)
on this combined cover, outside the finitely many bad fibres.
For $\mathbb Q$, $s=1/N$ with arbitrarily large positive integers
$N$ suffices by the thin-set bound there. For a number field one
can instead apply the rational version to the composite cover of
the rational line, multiplying the degree again by the degree of
the number field over $\mathbb Q$. The specialized field on the
original curve must have degree $D$ with the full extra factor
$r$ after adjoining constants. Use its embedding at the real
branch. This proves the disjointness assertion for the coefficient
field itself, without claiming disjoint normal closures.

### 2.2 Can the solutions be prepared by a small formula?

For $u(s)=[X^2]U$ on the normalized branch, there is **no**
nonzero polynomial $A(s,u)$ over $\mathbb C$ of bidegree at most
$(30,10)$ vanishing identically on the branch for either shear
input [exact mod p]. Compute the first 350 coefficients of (1)
successively modulo 1000003 and 1000033, using the same invertible
Jacobian at each order. The script rechecks the resulting series
by a separate Horner substitution. At both primes on both inputs
the 341 columns $s^j u(s)^i$, $0\le i\le10$, $0\le j\le30$, have
rank 341 modulo $s^{350}$. The seed denominators and the diagonal
of the triangular solves are units. This proves full column rank
over $\mathbb Q$ and thus over $\mathbb C$. The bound is on a
single algebraic formula, not on towers or exceptional values of
$s$.

## 3. A specialization away from the formal branch [proof-review, exact mod p]

Return to the original monic degree-eleven square polynomial $f$.
For either Legendre input the following smaller family fails,
even over complex coefficients. No graph with intermediate
coordinate
\[
         G=bX+U_a,\qquad
         U_a=(X-a)^j-(-a)^j-j(-a)^{j-1}X,\quad 2\le j\le6
\]
has $H(G)=X\bmod f$ for $\deg H\le6$. This includes all
quadratic and cubic intermediate graphs, by an affine change of
their output. For $j\ge4$ it is strictly more restrictive. In
particular the full graph pairs of §2 need not have this form.

Here are the details ensuring that the finite-field test excludes
characteristic-zero solutions. A complex solution would give
an algebraic one by the Nullstellensatz. Work at either of
10009 and 10037 in the algebraic closure of the local field.
The monic input is integral of good reduction. Use the absolute
value normalized by $|p|<1$. The
[replay](scripts/shifted_graphs.py) checks both primes.

**Integral parameters.** In the quotient by $f$ take the nine
rows of degrees 2 through 10 of $G,G^2,\ldots,G^6$. A solution
requires all maximal minors to vanish, since the nonconstant part
of $H$ is nonzero. Scaling columns by units to clear denominators
does not matter. The six chosen row sets in the replay already
exclude this. For $j=2$ the univariate gcd is one. For the other
degrees, eliminate $b$ in three pairs. The table gives successive
degrees of the gcd in $a$ on both inputs at both primes. Stop
at a constant.

| $j$ | first | second | third |
|---:|---:|---:|---:|
| 3 | 396 | 1 | 0 |
| 4 | 824 | 0 | |
| 5 | 1257 | 3 | 1 |
| 6 | 1690 | 0 | |

The linear gcd is $a$, and at zero the six minors in $b$ have
gcd one. This also covers nonintegral $a$ with $|a|>1$ and
$|b|\le |a|^{j-2}$. Divide $G$ by $(-a)^{j-2}$ and reduce.
The result is a quadratic with nonzero leading coefficient, so
the first test applies. This argument uses only rank loss, which
survives reduction without any bound on $H$.

**Near-linear parameters.** In the cases left divide $G$ by $b$
and put $\delta=1/b$. We can use the following two observations
on any monic integral degree-eleven modulus $g$.

1. If the new inner polynomial reduces to a polynomial with
   invertible linear term and zero constant modulo $X^{11}$,
   and $g$ reduces to $X^{11}$, its first eleven powers starting
   at 1 are a basis modulo $g$, with integral inverse matrix.
   Thus a sextic inverse must reduce to the ordinary compositional
   inverse through degree ten. For an inner polynomial reducing to
   $X$ this basis assertion works for any such $g$.
2. For $X+\eta U$ with $U$ integral and $|\eta|<1$, the inverse
   series in $\eta$ has constant term $X$ and coefficient
   $(-1)^h (U^h)^{(h-1)}/h!$ at order $h\ge1$ by formal
   reversion. All coefficients are integral by recursive substitution.
   Up to the first term of degree above six this also computes the
   coefficients of the inverse **in the quotient basis**. At that
   first term one must take its remainder modulo $g$. This follows
   by matching orders in the basis equation, whose matrix at zero
   is the identity. The integral series converge here. A nonzero
   coefficient modulo $p$ above degree six in that first remainder
   precludes the desired inverse.

If $|a|\le1$ we have $|\delta|<1$ and use observation 2 with
$U=U_a$. For $j=2,3,4,5$ the first relevant orders are respectively
$6,3,2,2$. Their top degrees $7,7,7,9$ have unit coefficients.
For $j=6$ the second coefficient is $U_a U_a'$ of degree 11.
After reduction its degree-ten coefficient $-66a-6[X^{10}]f$
forces a unique residue of $a$. The degree-nine coefficient there
is nonzero at both primes on both inputs.

Finally take $|a|>1$ and $|\delta| |a|^{j-2}<1$. Change $X=aZ$
and divide the output by $a$. The modulus, made monic, reduces
to $Z^{11}$. The new inner polynomial is
$Z+\lambda D(Z)$ with $\lambda=\delta a^{j-1}$ and
$D=(Z-1)^j-(-1)^j-j(-1)^{j-1}Z$.

* For $|\lambda|<1$ observation 2 still applies. For $j=6$ the
  order-two coefficient in degree ten now reduces to $-66$.
* For $|\lambda|=1$ use observation 1. In degrees $k=7,\ldots,10$
  ordinary inverse coefficients are
  $[Z^{k-1}](1+\lambda D/Z)^{-k}/k$. Their gcd as polynomials in
  $\lambda$ equals $\lambda^{\lceil6/(j-1)\rceil}$ at both primes,
  so no unit works.
* For $|\lambda|>1$ use $X=(a/\lambda)Z$ instead. The new scale
  has absolute value above one, so the modulus still reduces to
  $Z^{11}$. The inner polynomial reduces to $Z+uZ^2$ with $u$
  a unit. The degree-seven inverse coefficient is $132u^6$,
  again impossible.

This exhausts the parameters including the boundary at infinity.

## 4. A different specialization with actual rational drawings

[Rational graph data and certified intervals](shear-crossings.json).
Run `python notes/generalization/scripts/legendre_crossings.py --check`
to verify the saved bounds against the two original Legendre
derivatives and both graph compositions. Use `--export` to regenerate.

**Test.** Freeze the rational seed instead of using the implicit
branch. Can *one pair* of drawn rational sextics give simultaneous
arbitrarily close approximants to every real shear of one input,
with all abscissae members of the same full symmetric orbit,
independent of the unknown splitting field? Without this last
condition ordinary rational approximations already suffice. Test
for irreducibility and a long prime cycle as the rational parameter
varies, and certify simultaneous errors from the graph formula.
Failure of the first test may instead reveal a special factor
to check for exact recovery. None of the limiting arguments here
assumes that $P$ is closed in the real topology.

**Result [proof-review, exact, exact mod p].** For each of the
indices 23 and 24, one rational graph pair gives all eleven
positive shears with error below $10^{-100}$. Any smaller error
can be prescribed. The *abscissae* are conjugates of a single
degree-36 number with group $S_{36}$, with splitting field linearly
disjoint from the two target splitting fields together. These
numbers are in $P_{\rm Alg}$ by actual crossings. They are
provably different from the targets.

Use $X=y/16$ as in §2 and take $U,V$ exactly from (2).
These are now fixed rational polynomials. Construct
\[
               Y=X+sU(X),\qquad X=Y-sU(Y)+s^2 V(Y).
\]
Read $4\sqrt X$ at each of the eleven crossings above
$0<X<1/16$. The settings below work simultaneously for all
the positive critical points at their indicated index. Take
negatives for the other signs.

| $n$ | $s$ | $s\bmod53$ | degrees at 53 | $s\bmod67$ | degrees at 67 |
|---:|---:|---:|---|---:|---|
| 23 | $2625/2^{570}$ | 6 | 1,1,7,8,19 | 34 | 36 |
| 24 | $2227/2^{570}$ | 4 | 1,2,3,7,23 | 23 | 36 |

Each pattern is squarefree. The irreducible reduction and a prime
cycle obtained by powering the other pattern give primitivity
(the prime exceeds half the degree). By
[Jordan's theorem](https://arxiv.org/pdf/1209.5169#page=1) the
group contains $A_{36}$ and the 36-cycle is odd. At 67 the two
shear-square patterns are $11$ and $1,3,7$, both even. Hence
the sign of this 36-cycle cannot come from their compositum.
Indeed the two $S_{11}$ fields have distinct discriminant
classes, checked at 53 by the opposite signs of $2,3,6$ and
$1,1,1,2,2,4$. Their intersection would otherwise have to admit
the common quadratic quotient, so the compositum group is the
product. Every quadratic character of it is a product of signs.
As a common quotient with $S_{36}$ could be at most quadratic
by order and simplicity, the stated disjointness follows.

For the errors, $R=-6f+O(s)$ with coefficient norm of the
remainder at most $2^{11}|s|$ by §2. The
[replay](scripts/legendre_crossings.py) produces eleven disjoint
intervals with rational endpoints $c_-,c_+$ of width $3/10^{102}$.
At $X=c_\pm^2/16$ both $f$ and $H(G)-X$ change sign across
the interval by exact evaluation. There are at most eleven
crossings on $[0,1]$ since after eleven differentiations and
division by $11!$ the error is at most
$2^{11}|s|\binom{36}{11}<6$. The sign changes give all eleven.
The replay checks that the actual composition has support
$0,1,\ldots,36$. For smaller error take a higher power of two
in the denominator and the appropriate positive numerator below
$53\cdot67$ by CRT. Choose it so $2^{11}|s|$ is less than
$6|f|$ at all the new endpoints. Only isolation and error checks
use these intervals. **The graphs themselves need no root
estimates.**

At one of these crossings the logarithmic residue in
[Power inversion §1.1](POWER-INVERSION.md) is nonzero however
small $s$ is. This alternate specialization therefore does not
activate the exact length inverse.

## 5. A different parameter with a single real branch

**Test.** Keep the full sextic family, with $G=X+\sum_{i=2}^6 q_iX^i$.
Try the parameter $q_6/\sum q_i^2$ instead of the leading coefficient.
All real solutions over a large positive value must be near the
identity. Can a different degeneration reach that value? Rescale
the variable to test all possible orders of the first nonlinear
term. A second pole would defeat the one-real-root reduction.
If there is just one simple pole, compute the degree bound for the
isolated solutions, verify the exceptional rescaled Jacobian, and
give a rational elimination procedure. This would reduce all
degree-eleven inputs, including the two critical squares, to a
single real root with exactly one real embedding and two graphs.
It would not by itself allow a general one-real-root equation in $P$.

### 5.1 The real fibre [proof-review]

**Theorem.** For every monic real polynomial $f$ of degree eleven and
all sufficiently large real $T$, the system
\[
 H(G)=X\bmod f,\quad T\sum_{i=2}^6 q_i^2=q_6,\qquad q_6\ne0,
 \quad\deg H\le6                                                \tag{3}
\]
has exactly one real solution. Its twelve by twelve Jacobian is
invertible. For both scaled Legendre inputs of §2, $T\ge2^{5000}$
suffices.

On the branch of §1 the equation for $T$ reads
$1/T=s\|U(s)\|_2^2$. Here the subscript 2 denotes the Euclidean
norm of the coefficient vector. The right side has positive
derivative at zero. This supplies one solution, nonsingular by
§1 and the invertible change of variables away from $s=0$.

To account for every other possibility set
\[
 s=q_6>0,\quad r=\max_{2\le i\le6}|q_i|^{1/(i-1)},\quad
 b_i=q_i/r^{i-1}.
\]
We have $s\le1/T$, $|q_i|\le\sqrt{s/T}\le1/T$, $r\le T^{-1/5}$,
$s\le r^5$ and $|b_2|,|b_3|\le T^{-1/2}$ for $T\ge1$.
Take any sequence with $T$ tending to infinity and pass to a limit
of the $b_i$. Work with
\[
 Z=rX,\quad g=rG(Z/r),\quad h=rH(Z/r),\quad \tilde f=r^{11}f(Z/r).
\]
Now $\tilde f$ tends to $Z^{11}$ and $g$ tends to $g_0=Z+W$,
$W=aZ^4+bZ^5+cZ^6$. Substitution in degrees 0 through 10, reduced
modulo $\tilde f$, tends to a unipotent lower triangular matrix.
Thus $h$ converges to the compositional inverse modulo $Z^{11}$.
By direct substitution that inverse is
\[
 Z-W+WW'-22a^3 Z^{10}\pmod {Z^{11}} .
\]
Degrees 7 and 9 must vanish, giving $4a^2=10ac+5b^2=0$.
Hence $a=b=0$ and $c=1$ by the maximum condition and positivity.
In particular $b_6=1$ exactly for large $T$, so $s=r^5$.

At $r=0$, $g=Z+Z^6$, $h=Z-Z^6$, the Jacobian for fixed $r$ in
the seven outer coefficients and $b_2,\ldots,b_5$ has columns
$g^i$ for $0\le i\le6$ and $(1-6g^5)Z^j$ for $2\le j\le5$,
modulo $Z^{11}$. Subtracting column $g^j$ gives diagonal entries
$-(6+j)$ in rows $j+5$. The low block is invertible. For fixed
small $r$ the implicit function theorem leaves just one solution
near the limit. The scaled §1 branch at $s=r^5$ tends to this
limit since $b_j=r^{6-j}[X^j]U$. This excludes every competing
sequence and proves the assertion for general $f$.

### 5.2 Explicit constants [proof-review, exact]

Use §2 and the sum norm. Write $\epsilon=2^{-1000}\ge r$.
Reduction by $\tilde f$ has norm at most one and differs from
truncation by at most $r$ in operator norm by reducing each high
monomial once and then continuing. Use $a=b_4,b=b_5,c=b_6$
in $g_0$ at finite $T$. The substitution matrix $M_0$ at
$(g_0,Z^{11})$ satisfies $(M_0-I)^4=0$ by the gap of three,
so $\|M_0^{-1}\|\le\sum_{j=0}^3(4^{10}+1)^j<2^{64}$. The matrix
at $(g,\tilde f)$ differs by at most
$(6^{10}+20\cdot6^9)\epsilon<2^{30}\epsilon$. The inverse changes
by less than $2^{-800}$ by the geometric series bound. Thus rows
7 and 9 force $|a|<2^{-400}, |b|<2^{-198}$, whence $b_6=1$.
Now $\|g-(Z+Z^6)\|<2^{-195}$. The low seven by seven substitution
matrix at $Z+Z^6$ modulo $Z^{11}$ has inverse norm at most 2,
and the perturbation is at most $E=3^6\epsilon+6\cdot3^5 2^{-195}$.
Thus $\|h-(Z-Z^6)\|\le8E<2^{-150}$.

On the ball of radius $2^{-100}$ around this limiting pair the
Jacobian at fixed $r$ differs from its limiting value by at most
$2^{16}(2^{-100}+\epsilon)$. Indeed with both norms bounded by 3
one can bound the first and second variations of substitution by
$3^6+12\cdot3^5+90\cdot3^4$. The limiting inverse has norm 2.
Preconditioning by it gives injectivity on the ball by integrating
the derivative on segments. The scaled solution from §2 lies in it
by the powers of $r$ above and the extra factor $s$ on $V$. Finally
in §2 the perturbed inverse norm is at most 2 and
$\|\partial_s R\|\le6\cdot2^{11}$, so $\|U'(s)\|\le2^{15}$.
Consequently $s\|U(s)\|_2^2$ has derivative at least
$1-4\cdot2^{15}/T>0$ on $[0,1/T]$, and the endpoint values bracket
$1/T$. This verifies all size assertions. See
[one_real_graph.py](scripts/one_real_graph.py) for the identities,
norms and rational bounds.

### 5.3 A univariate construction [proof-review]

Take $T$ in the coefficient field, for example $2^{5000}$ for
the two inputs. Adjoin a variable inverting the product of $q_6$
and the Jacobian determinant of (3). Every geometric solution
retained is isolated and simple, so the resulting coordinate
algebra is finite and reduced. Choose a rational linear form
separating the tuples by trying integer vectors until its
multiplication characteristic polynomial is squarefree. Such
vectors exist outside finitely many hyperplanes. That polynomial
has **exactly one real root**, since nonreal tuples come in
separated conjugate pairs. The powers of the linear form up to
one below the dimension are a basis by the Vandermonde determinant.
Solve linear equations in this basis to recover every coordinate
from the one root.

Its degree is odd and **at most 45653**. Indeed projectivize the
nonconstant coefficients $[q_1:\cdots:q_6]$ of $G$ on $\mathbb P^5$
with $q_1=1$ on our chart. Modulo $\langle 1,X\rangle$ in $A$,
the columns $G^j$, $1\le j\le6$, have a projective dependence.
Retained points have rank exactly five since the seven columns
including 1 were independent before projecting (otherwise the
Jacobian has a kernel). The dependence specifies $H$ uniquely by
scaling the coefficient of $X$ in $H(G)$ to 1 and canceling the
constant. These eliminations are reversible on open charts,
preserving simplicity.

Use the bundle of lines in $\bigoplus_{j=1}^6\mathcal O(-j)$,
with relative hyperplane class $\xi$ and base class $D$.
The dependence gives nine equations of class $\xi$, the quadric
$T\sum_{i=2}^6q_i^2=q_1q_6$ one of class $2D$. Both linear
systems are base point free. Simple points persist under a small
general perturbation, so their count is at most the intersection
number. By the [projective bundle formula, §§36–37](https://stacks.math.columbia.edu/download/chow.pdf#page=73),
$\prod_{j=1}^6(\xi-jD)=0$ and $\xi^5$ integrates to one on a
fibre. Thus $\int 2D\xi^9=2[t^4]\prod_{j=1}^6(1-jt)^{-1}=45654$.
Use parity to finish. This is an elimination prescription and
a bound, without computing the large eliminant.

For number fields the disjointness argument of §2.1 works also
with $T$ since it has a simple pole on the rational branch. Use
arbitrarily large rational values, restricting to the component
through (2). This component already has exactly one real solution.
The prescription over $\mathbb Q$ singles out algebraic graph
data. **Constructing the unique real auxiliary root in $P$ is open.**
