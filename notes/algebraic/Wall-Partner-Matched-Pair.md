# A matched pair in the circle construction

## 1. Question and test

In [Rational Kernels §2](Wall-Rational-Kernels.md) the drawing
is a single signed sum
$$
 Z(t)=\sum_{i=1}^k h_i\,\frac{(t,-b_i)}{\sqrt{t^2+b_i}},
 \qquad X=t^2>0,
$$
with distinct positive shifts and nonzero real weights over a
setting field $K\subseteq P$. The desired crossing lies on
$A x^2+B y^2=R^2$ with $A,B,R^2\in K$ positive. The square
roots of the constants for drawing the ellipse are available.
Use the guard and the isolated slope readout of
[Partner Nodes §2](Wall-Partner-Nodes.md#L33), which needs
no smoothness. An isolated crossing at a generator $X$ from
which the prescribed input is recovered by field operations
would finish that input.

A matched pair means $(X+b_i)/(X+b_j)$ is a square **in
$K(X)$**. Test two proposals.

* Can a tower of these crossings exploit arbitrary relations
  among products while avoiding matched pairs at each step?
  The test is whether the constant part of the ellipse equation
  can have a large irreducible factor after imposing the other
  sign equations. A uniform small-degree bound would confine
  every such tower to solvable extensions.
* Make one matched pair deliberately by a rational change of
  generator. Can the constant part now be made exact for every
  prescribed input, with positive squared weights? Test the
  remaining sign equations on the same construction. Success
  there would acquire the root. A nonzero sign coefficient would
  expose a false positive even if all the arithmetic of the
  constant part succeeded. Check the entire calculation on a
  totally positive input beyond the decic cutoff with rational
  arithmetic, including an independence certificate or a direct
  full sign test. Time box one hour. The input is a control for
  the argument only.

**Result in brief [proof-review].** Without a matched pair the
whole tower in §2 stays solvable. One pair permits the correct
average with $n-1$ extra shifts. But in this same normalized
family, even allowing other choices of weights, shifts and
product relations, §4.2 forces at least order $n^2$ extra
shifts for a true crossing when the average is prescribed at
the $n$ conjugates near the mark. This rules out a linear-size
repair in that family.

## 2. Without any matched pair the whole tower is solvable [proof-review]

**Theorem 1.** If there is no matched pair, an isolated crossing
with the indicated centered ellipse has $[K(X):K]\le3$.
There is no restriction on products of three or more shift
classes, or on the number of shifts. In particular, any finite
tower of these crossings with this condition at each step,
together with field operations and real square roots, gives
only solvable extensions of its starting field. The assertion
concerns this class of drawings. It does not restrict the
other operations of $P$.

*Step 1. A rational equation.* Put $E=K(X)$ and
$R_i=\sqrt{X+b_i}$. Divide the first coordinate by $t$ and
write $v_i=h_i(1,-b_i)/R_i$. In these coordinates use the
positive definite inner product with diagonal $(AX,B)$.
The squared norm of $\sum_i v_i$ is $R^2$. Average in
$E(R_1,\ldots,R_k)/E$. Distinct square classes mean distinct
characters, including possibly the trivial character. Thus
all pair terms disappear even when the remaining relations
are numerous. The result is $D(X)=0$ for
$$
 D(x)=A\sum_i h_i^2-R^2+
       \sum_i\frac{h_i^2 b_i(Bb_i-A)}{x+b_i}.                \tag{1}
$$
This averaging proves a consequence of a real crossing. It
is not a drawing operation. If all residues vanish, only a
single shift $A/B$ can occur. The corresponding arc lies on
the ellipse when (1) vanishes, contradicting isolation.

*Step 2. Most roots are forced into different gaps.* Retain
only the $l\ge1$ nonzero residues in increasing shift order.
Their signs change at most once. In each gap between successive
poles with residues of the same sign the one-sided limits
are opposite infinities. The numerator of (1) has degree
at most $l$, and at least $l-2$ distinct negative roots
in separate gaps (use zero as lower bound for $l<2$).
The gap containing a discarded pole $-A/B$ could only be
between opposite signs. So the indicated roots really lie
in separate gaps of the **full** list. At most two roots
counting multiplicity remain after reserving one root from
each indicated gap.

*Step 3. Two occupied gaps are impossible.* A real conjugate
$X'$ of $X$ in a gap gives an automorphism over $E$ that
negates exactly the $R_i$ with $X'+b_i<0$. Indeed extend
the embedding $X\mapsto X'$ to the radicals, apply complex
conjugation and transport back. Every square root changes
by the recorded sign. This action preserves the norm equation
at the original positive $X$. There is no need to transport $t$.

Two different occupied gaps give nested proper nonempty
prefixes of shifts. Taking the product of the two flips
also flips the middle block alone. For the three consecutive
nonempty blocks let $U,V,W$ be the sums of their $v_i$.
The norm of $\pm U\pm V+W$ is constant for all four choices.
Taking the three nonconstant sign coefficients makes $U,V,W$
pairwise orthogonal. All three are nonzero since the first
coordinates in any nonempty block belong to distinct
characters. This contradicts positive definiteness in dimension
two. At most one of the reserved roots can therefore be a
conjugate of $X$. The two unreserved slots give the claimed
degree bound, with no signature assumption.

Adjoining $X$ now costs at most a cubic, followed by square
roots for the slope and coordinates. Each such extension
has solvable normal closure. On composition take the normal
closures over all conjugates of the previous stage. The new
kernel embeds into a product of solvable groups. This proves
the tower assertion. In particular, starting over the rationals
all real outputs here already belong to $L$. The bound applies
over the actual settings at each step, even if they include
transcendentals. The last assertion about $L$ uses algebraic
starting data and only the listed operations.

## 3. One pair solves the averaged problem for every input [proof-review]

**Theorem 2.** For every real algebraic $\alpha$ of degree
$n\ge 3$ over $\mathbb Q$, one can construct a positive
generator $X$ of $\mathbb Q(\alpha)$ and a list of $n+1$
positive rational shifts. Exactly two shifts share a class
over $K(X)$, where $K$ contains all the drawing settings
and can be taken multiquadratic over $\mathbb Q$. All the
squared weights and the squared radius are positive rational
numbers. The constant sign coefficient of the circle equation
is exactly zero at $X$. The construction can simultaneously
force **every** signed circle crossing to miss $X$.

This separates the two tasks in the proposed mechanism. The
constant coefficient can be prescribed without supplying any
unknown root. Fulfilling all sign coefficients is essential.

### 3.1. The parameter and the required linear system

Work in the presented algebra of $\alpha$, never evaluating
it to choose the settings. Take a small rational $\epsilon>0$
and set
$$
 r=3/2+\epsilon\alpha,\qquad
 X=\frac{4-r^2}{r^2-1},\qquad
 r=\sqrt{\frac{X+4}{X+1}} .                                \tag{2}
$$
Take $\epsilon$ small enough that every conjugate of $r$
lies in $|z-3/2|<1/2$, using any rational polynomial root
bound. The squares are still distinct, and $1<r<2$ at
every real place. Thus $X>0$ at the target and $X$ generates
the field. A reading of $X$ would recover $\alpha$ by (2).

Use shifts $1,4$ with weights $-L_0/2,1$ respectively and
$n-1$ further rational shifts $c$ in $(1,4)$. Seek rational
coefficients
$$
 r=p_0+\frac{w_4}{X+4}+\sum_c\frac{w_c}{X+c},
 \qquad w_4,w_c>0 .                                        \tag{3}
$$
Set
$$
 L_0=12/w_4,\qquad h_c^2=\frac{L_0w_c}{c(c-1)},\qquad
 R^2=L_0^2/4+1+\sum_c h_c^2-L_0p_0 .
$$
In the squared norm the pair contributes the cross term
$-L_0(X+4)/\sqrt{(X+1)(X+4)}=-L_0r$. Its shift $4$ contributes
$12/(X+4)$ beyond its constant. Thus (3) is precisely the
desired averaged relation when the extra shifts have
independent signs relative to the pair. The radius squared
is positive since it is the squared norm of the pair plus
the positive squared lengths of the extra terms at the target.

### 3.2. Producing positive residues

Write $m=n-1$, $a=3/2$ and $z=r^2$. First work modulo
$(r-a)^n$. For $w_4=0$ use the even rational function
$$
 J(r)=r\,\frac{(r+a)^{2m}-(r-a)^{2m}}
                {(r+a)^{2m}+(r-a)^{2m}} .
$$
It agrees with $r$ to order $2m\ge n$ at $a$. As a function
of $z$ it is bounded at infinity with simple poles
$-d_j^2$ for
$d_j=a\tan((2j-1)\pi/(4m))$, $1\le j\le m$.
Indeed the ratio $(r-a)/(r+a)$ at $r=i d_j$ has $2m$-th
power $-1$. The residue in $z$ is
$-d_j^2(d_j^2+a^2)/(ma)$, obtained by differentiating that
ratio in the denominator. In particular every residue is
negative. The function
$$
 \frac{1}{X+c}=\frac{z-1}{(c-1)z+4-c}
$$
has the same pole and a negative residue for
$c=(4+d_j^2)/(1+d_j^2)$. Partial fractions therefore give
a constant and $m$ **positive** coefficients at distinct
shifts in $(1,4)$.

For any such distinct shifts the constant and these $m$
functions form a basis modulo $(r-a)^n$. Clear the common
denominator. The numerator has degree at most $m$ in $z$,
and $z-a^2$ has a simple zero at $r=a$. Vanishing to order
$n=m+1$ forces the zero polynomial, then taking residues
kills all coefficients. This also proves invertibility at
the displayed real shifts.

Now take a sufficiently small **positive** rational $w_4$,
subtract its term from the right-hand side to be represented
and perturb all the interior shifts to rationals. The unique
coefficients stay positive by continuity. The same holds
when $(r-a)^n$ is replaced by
$\epsilon^n f((r-a)/\epsilon)$ for the monic minimal
polynomial $f$ of $\alpha$. Reduction modulo a monic
polynomial varies polynomially in the coefficients, and
inversion of a nonsingular matrix is continuous. All needed
parameters can be found by exact rational enumeration with
strict inequality tests. The trigonometric nodes only prove
that the good open set exists.

### 3.3. Keeping the new signs independent

The good open set of rational interior shifts persists after
fixing $\epsilon,w_4$. In $E=\mathbb Q(X)$ choose a positive
integer $M$ so that $\theta=MX$ is integral and write $g$
for its monic minimal polynomial. For each interior shift
choose a different prime $p$ away from $M$, the discriminant
and $g(-M)g(-4M)$, such that $g$ has a root modulo $p$.
There are infinitely many. For a proposed finite list of
primes with product $D$, choose an integer $u$ with $g(u)\ne0$.
Then $g(u+Dg(u)v)/g(u)$ is an integer congruent to one
modulo $D$ and unbounded as $v$ runs over the integers.

At its own prime prescribe $-Mc$ to be a simple root modulo
$p$ but not a root modulo $p^2$. At all other chosen primes
prescribe $c=1$ modulo $p$. These conditions still allow
arbitrarily close real approximations by the Chinese remainder
theorem, using arbitrarily large positive denominators coprime
to the moduli. Thus the norm of $\theta+Mc$ has valuation
one at its assigned prime and the other norms there are units.

Here is why the test survives adjoining the weights. In the
power basis of $\theta$ localized at $p$, reduction modulo
$p$ is a product of fields, since $g$ is separable there.
A product involving the designated factor once and any of
the other unit factors has nonzero reduction. The designated
linear polynomial cannot vanish on the entire degree-$n$
algebra. If the product were $d y^2$ with $d\in\mathbb Q^\times$,
scale $y$ by a power of $p$ to make it integral in that basis
with nonzero reduction. Its square still has nonzero reduction.
Hence $d$ must be a unit, contradicting the odd norm valuation.
Multiplication by $M$ only changes a rational factor.

This proves independence of the $X+c$ modulo rational factors,
squares and the class of $X+1$. That last class also contains
$X+4$ by (2). Passing to the multiquadratic field $K$ generated
by the real setting square roots cannot destroy the independence.
Indeed any element of $E$ becoming square in $EK$ has class
generated by the rational radicands, by expanding its square
root in the simultaneous sign eigenspaces. Thus the only
matched pair is the designated one.

### 3.4. Why the actual drawing fails

Each interior radical can now be flipped alone over $K(X)$
while fixing the pair. At any proposed crossing take the
coefficient of the product of the signs of two different
interior terms $c,d$. It would have to vanish, yet it is
$$
 2h_c h_d\,\frac{X+cd}{\sqrt{X+c}\sqrt{X+d}}\ne0 .
$$
The same argument works for any initial sign choices.
Thus the construction achieves (3) and cannot acquire the
input by the intended circle crossing. Importantly, even if
one later enlarges the setting field, the already constructed
real numbers do not start satisfying a previously false
equation.

## 4. Can extra product relations repair the drawing? [proof-review]

The obstruction below works without the private primes of §3.3.
Assume exactly one pair $1,4$ in one class and all other classes
distinct from each other and the pair. Relative to $[X+1]$
write the singleton classes as
$\chi_c=[(X+c)/(X+1)]$, using additive notation for square
classes. Put $V_c=(t,-c)/\sqrt{X+c}$ and let $U=h_1 V_1+h_4V_4$
be the combined pair, $u_c=h_c V_c$ the other summands. Include
any signs in the weights. Write $E_0=\sum_c\|u_c\|^2$.

**A balance test.** For a circle hit, each singleton must satisfy
$$
 U\cdot u_c+
 \sum_{\substack{d<e\\\chi_d+\chi_e=\chi_c}}u_d\cdot u_e=0,
 \qquad
 2|U\cdot u_c|\le E_0-\|u_c\|^2 .                         \tag{4}
$$
Indeed, take the $\chi_c$ coefficient of the squared norm over
$K(X)$. The factor $t$ in each abscissa occurs twice in dot
products and disappears. Each $d$ in the sum has at most one
partner $e$, since the singleton labels are distinct. Neither
can equal $c$, since no singleton has label zero. Apply
$2|u_d\cdot u_e|\le\|u_d\|^2+\|u_e\|^2$ to this matching.

For the weights of §3, the estimates
$V_1\cdot V_c=\sqrt{(X+c)/(X+1)}\ge1$,
$\|V_c\|\le\sqrt c$ and $|V_4\cdot V_c|\le4$ give the
necessary condition
$$
 (L_0-8)\max_c|h_c|\ \le\ \sum_c c h_c^2 .                 \tag{5}
$$
Thus **every** choice sufficiently near the interpolation in
§3.2 with sufficiently small $w_4>0$ fails even if products of
arbitrary length are allowed to become squares, provided no
second pair is matched. In a small neighborhood of the fixed
interior nodes and the confluent solution, the positive
$w_c$ stay bounded above and away from zero and the shifts
stay separated from the endpoints. The left side grows as
$L_0^{3/2}$ and the right as $L_0$. This argument allows any
relative signs on the pair. It leaves balanced solutions open.

**How many product relations a balanced solution needs.**
In any centered diagonal ellipse crossing of §2, fix a
nontrivial class $\xi$ represented by some
$(X+b_i)(X+b_j)$ with $i<j$. Let $d$ be the number of
unordered pairs representing it. For $N=[K(X):K]$ one has
$$
                     d\ge2,\qquad N\le d\,2^{d-1}.          \tag{6}
$$
In particular the number of representations of **each**
occurring nontrivial product class must grow with $N$.

To check (6), the coefficient of $\xi$ is a signed sum of
$d$ terms
$$
 F_{ij}(x)=\frac{h_i h_j(Ax+B b_i b_j)}
                    {\sqrt{(x+b_i)(x+b_j)}}
$$
vanishing at $X$. A single term cannot vanish there. For
$d\ge2$ take the product of all sign variants keeping the
first sign positive. Changing the first sign in this product
only permutes the factors and introduces $2^{d-1}$ minus
signs. Thus the result is even in every term separately.
It is rational in $x$, with denominator dividing
$\prod_{ij}((x+b_i)(x+b_j))^{2^{d-2}}$. It is bounded at
infinity. No factor is identically zero since the unordered
pairs are distinct characters over the rational function
field, by the independent signs of $\sqrt{x+b_i}$ there.
Hence its numerator is nonzero of degree at most $d2^{d-1}$
and vanishes at $X$. This is a degree bound, not a claim
that this polynomial can be solved by a drawing.

With one matched pair, for a singleton label $\chi_c$ two
terms are supplied by pairing $c$ with $1$ and $4$. All
others must come from the matching in (4). Thus, if
$d_N$ is the first $d\ge2$ with $d2^{d-1}\ge N$, each
singleton needs at least $d_N-2$ disjoint pairs of other
singletons. This concerns products at a specific algebraic
value, beyond the functional test in [Rational Kernels §2](Wall-Rational-Kernels.md).

### 4.1. Moving the other shifts all the way to the endpoints

There is a loophole in using (5) by itself. One can move
$c$ very close to $1$ to give $h_c^2=L_0w_c/[c(c-1)]$ a
large value even at a moderate residue. The next argument
allows both the shifts and the residues to vary.

**Theorem 3 [proof-review].** Take a circle crossing with
exactly the matched pair $1,4$, and $m\ge1$ other distinct
shifts strictly between them. Normalize $|h_4|=1$ by scaling
the radius and all weights. Put $L_0=2|h_1|$ and choose the
sign of $r$ in (2) so that the mixed pair term is $-L_0r$.
Then (3) follows by averaging, with $w_4=12/L_0$ and
$w_c=c(c-1)h_c^2/L_0$. Assume (3) holds with the same
coefficients at three distinct values $r_j$ satisfying either

* $1<|r_j|<2$ with all three real, or
* $|r_j-3/2|\le1/10$ for all three.

For example, three positive conjugates of $X$ over the
settings suffice in the first case, using the conjugate
values of the signed $r\in K(X)$. The second case covers
the construction of §3 with sufficiently small $\epsilon$,
including complex conjugates. Then
$$
                   L_0\le 5\,000\,000\,m^2 .                \tag{7}
$$
The constants are deliberately loose. In particular no fixed
number of extra shifts can rescue the small-$w_4$ limit,
even by letting shifts coalesce or approach either endpoint.

*Two moment estimates.* Write $z_i=r_i^2$,
$D_{ci}=3+(c-1)(z_i-1)$, including $c=4$ in the sums.
First and second divided differences of (3) in $z$ give
$$
 \frac1{r_i+r_j}=\sum_c\frac{3w_c}{D_{ci}D_{cj}},\qquad
 \frac1{(r_1+r_2)(r_1+r_3)(r_2+r_3)}
     =\sum_c\frac{3(c-1)w_c}{D_{c1}D_{c2}D_{c3}} .
$$
Opposite values of $r$ are impossible by (3). In the real
case the first identity gives positive pair sums, so some
two $r_i$ exceed one. Use that pair and $3\le D_{ci}\le12$.
In the disk case $|z_i-9/4|\le0.31$, so $|D_{ci}|<8$,
$\Re D_{ci}\ge3$ and $|\Im D_{ci}|<1$. The real part of
$3/(D_{ci}D_{cj})$ is at least $3/(2\cdot8^2)$, by bounding
each argument by $\arctan(1/3)$. Also $|r_i+r_j|\ge2.8$.
Using $|r_i+r_j|\le4$ in the second identity gives in both cases
$$
           \sum_c w_c\le24,\qquad
           \sum_c(c-1)w_c\ge9/64 .                         \tag{8}
$$

*Projection onto the direction of $V_1$.* At the intended
real slope, the signs realized by conjugating the radicals over
$K(X)$ preserve the squared norm. Divide all signs by the
sign on the first term. Both members of the pair now stay
fixed, and the other signs are the $m$ distinct nontrivial
characters $\chi_c$ of a finite elementary abelian group $G$.
Use orthonormal coordinates along and perpendicular to $V_1$.
Denote the coordinates for a sign choice $g$ by $x_g,y_g$.
For the term at $c$, the parallel coordinate has magnitude
$|a_c|=|h_c|\sqrt{(X+c)/(X+1)}$ and the perpendicular one
has squared magnitude
$$
 h_c^2\frac{X(c-1)^2}{(X+1)(X+c)}
 \le \frac{L_0 w_c(c-1)}{c(1+\sqrt c)^2}
 \le L_0w_c/4 .
$$
The first inequality uses $(X-\sqrt c)^2\ge0$. The $1$ term
has no perpendicular component. Orthogonality of characters
and (8) give $\mathbb E_G y_g^2\le 6L_0$, counting $4$ as
the constant contribution. Also $R\ge L_0/2-2$ by the
averaged norm of the fixed pair. Assume $L_0\ge384m$, since
otherwise (7) already holds. Then $R\ge L_0/4$ and there are
signs $\delta_g=\pm1$ with
$$
       |x_g-\delta_g R|=R-|x_g|\le y_g^2/R .
$$

*Separating a single coefficient.* For any singleton $\chi_c$
there is a subgroup $H\subseteq G$ of size at most $2m$ on
which $\chi_c$ differs from the restrictions of every other
label, including the constant. Choose the least $j$ with
$2^j>m$. On $j$ independent uniform draws from $G$, each of
the $m$ possible collisions has probability $2^{-j}$.
Take the subgroup generated by a successful choice.
Some coset of $H$ has mean $y_g^2$ at most $6L_0$. On that
coset the mean of $x_g\chi_c(g)$ gives exactly $a_c$ by
character orthogonality. Hence $a_c$ differs by at most 24
from an integer multiple of $R/|H|$, using the signs $\delta_g$.
The spacing is at least $L_0/(8m)$. Consequently
$$
 |h_c|\le24 \qquad\text{or}\qquad |h_c|\ge L_0/(32m) .
$$
Here $1\le |a_c/h_c|\le2$ and $L_0/(8m)\ge48$.

*Contradiction for large weights.* For each small term use
$(c-1)w_c=c(c-1)^2 h_c^2/L_0\le36\cdot24^2/L_0$.
For the large terms use instead
$(c-1)w_c=L_0 w_c^2/(c h_c^2)\le 1024m^2 w_c^2/L_0$.
Adding $3w_4=36/L_0$ gives
$$
 \frac9{64}\le\sum_c(c-1)w_c
 \le \frac{36+36\cdot24^2m+1024\cdot24^2m^2}{L_0}.
$$
This proves (7). The proof uses only distinctness of the
singleton characters and permits arbitrary relations among
them. It applies to moving pole configurations.

### 4.2. A quadratic lower bound on the number of shifts

**Theorem 4 [proof-review].** Keep the single matched pair
and circle normalization of §4.1. Suppose the averaged equation
(3) holds at $N\ge4$ distinct slots, closed under complex
conjugation, all with $1<r_i<2$ or all with $|r_i-3/2|\le1/10$.
An actual circle crossing requires
$$
                  m=\Omega(N^2).                           \tag{9}
$$
Here $N$ counts slots satisfying the same averaged equation.
For the construction in §3 one may take all $n$ slots by
choosing $\epsilon$ sufficiently small. For an actual crossing
with at least five **positive real conjugates of $X$ over
the settings**, all but at most one of those conjugates work,
since the first divided difference in §4.1 gives positive
pair sums of the signed $r_i$. In particular even balancing
the free residue and choosing moving interior shifts with
arbitrary product dependencies cannot make $m=O(N)$ work
in growing degree. The proof compares two different moments
of the same positive weights with the sign equation.

**A positive integral.** Put $x_i=(4-r_i^2)/(r_i^2-1)$.
Then $\Re x_i>0$. For the disk case use
$\Re(3/(r_i^2-1))\ge 3(1.25-0.31)/(1.25+0.31)^2>1$.
On this half-plane, with the square root positive on the
positive axis,
$$
 \sqrt{\frac{x+4}{x+1}}=1+\int_1^4\frac{d\mu(c)}{x+c},
 \qquad d\mu(c)=\frac1\pi\sqrt{\frac{4-c}{c-1}}\,dc .
$$
Indeed substitute $c=1+3\sin^2\phi$ and then $\tan\phi$
in the integral for real $x>0$, and continue analytically.
At $x_i$ the branch is precisely $r_i$. Write
$D(c)=\prod_i(x_i+c)$, which is positive on $[1,4]$.
Partial fractions express $Q(c)/D(c)$ for $\deg Q\le N-2$
as a combination of $1/(x_i+c)$ with coefficient sum zero.
Combining (3) at the slots kills both constants and gives
the exact positive quadrature rule
$$
 \sum_c w_c\frac{Q(c)}{D(c)}
        =\int_1^4\frac{Q(c)}{D(c)}\,d\mu(c),
                   \qquad \deg Q\le N-2 .                  \tag{10}
$$
The sum includes $4$. Conversely, taking pairwise differences
of the kernels in (10) recovers (3) up to its constant.

**The endpoint weight is at most cubic inverse in $N$.**
Set $v=(4-c)/(3c)$ and take
$Q(c)=c^{N-2}P(v)$ for $\deg P\le N-2$. After multiplication
by $\prod_i(1+x_i/4)$ the test function becomes
$$
 c^{-2}P(v)\rho(v),\qquad
 \rho(v)=\prod_i\left(1+\frac{3x_i}{x_i+4}v\right)^{-1}.
$$
We have $\rho(0)=1$ and $0<\rho(v)\le1$ on $[0,1]$ by
conjugation and positivity of the real parts of the fractions.
Also $c^{-2}d\mu$ becomes
$\frac{3}{2\pi}\sqrt{v/(1-v)}\,dv=\frac{3}{2\pi}v\,d\theta$
with $v=\sin^2(\theta/2)$ on $[0,\pi]$.

Let $d=\lfloor N/2\rfloor$ and
$S=\sum_{j=0}^{d-1}(2j+1)^2=d(4d^2-1)/3$. The polynomials
$$
 B_j(v)=\frac{\sin((j+1/2)\theta)}{\sin(\theta/2)}
       =1+2\sum_{i=1}^j\cos(i\theta)
$$
have degree $j$ and value $2j+1$ at zero. With weight
$v\,d\theta$ they are orthogonal of squared norm $\pi/2$ by
integrating pairs of sines. Use
$P=(\sum_{j<d}(2j+1)B_j/S)^2$, a nonnegative polynomial of
degree $2d-2\le N-2$ and value one at zero. Keeping only the
endpoint atom in (10) and dropping $\rho$ from the upper bound
gives
$$
       \frac{w_4}{16}\le \frac{3}{4S},\qquad
       L_0=\frac{12}{w_4}\ge S\ge N^3/27 .                 \tag{11}
$$
Together with (7) this already excludes linear growth of $m$.

**Every weight is at most $3072/N$.** We give the extra
argument because a bound on $\sum w_c^2$ makes (9) stronger.
Fix a node $c_0$. In (10) we may work in either variable
$u=c$ or $u=1/c$. In the first case keep $D$, the weights
and $\mu$. In the second replace the denominator by
$\widetilde D(u)=\prod_i(1+x_i u)$, the weights by $w_c/c^2$
and the measure by the pushforward of $c^{-2}\mu$. This
uses $Q(c)=c^{N-2}\widetilde Q(1/c)$. Write $D_u$ for the
chosen denominator, $u_0$ for the chosen node coordinate.

In either case $\log D_u(e^t)$ is convex in $t$. A conjugate
pair contributes the log of a sum of exponentials with
positive coefficients, since $\Re x_i>0$. The same holds for
a real factor. The second derivative is a weighted variance.
The logarithmic slopes at the node in the two coordinates
sum to $N$, since $\widetilde D(u)=u^N D(1/u)$.
Choose the coordinate with slope $\lambda\le N/2$, and put
$b=\lfloor\lambda\rfloor\ge0$. The tangent inequality gives
$$
    \frac{D_u(u_0)}{D_u(u)}(u/u_0)^b\le (u/u_0)^{b-\lambda}\le4 .
$$
The expression is one at the node. Its numerator costs at
most $\lfloor N/2\rfloor$ polynomial degrees in (10).

Write $u$ as an affine function of $\cos\theta$ filling its
interval, $0\le\theta\le\pi$, with node angle $\theta_0$.
Both measures above are bounded by $6\,d\theta/\pi$.
For the first this follows from
$d\mu=(4-c)dc/(\pi\sqrt{(c-1)(4-c)})$. Under inversion the
arcsine probability measure acquires the factor $1/(2u)\le2$,
and $c^{-2}\le1$.
For $h=\lceil N/2\rceil-1\ge N/4$ put
$$
 K_h(s)=h^{-2}\left|\sum_{j=0}^{h-1}e^{ijs}\right|^2,\qquad
 P(u)=K_h(\theta-\theta_0)+K_h(\theta+\theta_0).
$$
The sum is an even trigonometric polynomial, hence a
polynomial in $u$ of degree at most $h-1$. It is nonnegative,
at least one at $u_0$, and has mean $2/h$ on $[0,\pi]$
by integration of cosines. Multiply the tangent test by $P$.
The numerator degree $b+h-1$ is at most $N-2$. Thus the
chosen atom in its current coordinate has mass at most
$4\cdot6\cdot2/h$. Undoing the possible $c^{-2}$ factor costs
at most 16. This proves the asserted bound.

**Conclusion.** If $L_0<384m$ use (11) directly. Otherwise
the last estimate of §4.1 before bounding $\sum w_c^2$ gives
$$
 \frac9{64}L_0\le36+36\cdot24^2m+
            1024m^2\frac{24\cdot3072}{N},                 \tag{12}
$$
since $\sum w_c\le24$. Combining with (11) gives (9).
For instance $L_0\le 6\cdot10^8(m+m^2/N)$ in both cases,
so one of $m$ and $m^2/N$ must exceed $N^3/(4\cdot10^{10})$.
No generic position, assumed abundance of rational points,
or independence of the singleton signs enters (9).
The constants do not exclude a particular small degree.

## 5. Exact control and decision

[WALL_matched_pair.py](scripts/WALL_matched_pair.py) [exact]
uses $f(T)=\prod_{j=1}^{11}(T-4j)-2$. The script checks
Eisenstein at two and opposite endpoint signs on all eleven
disjoint positive intervals. It sets $\epsilon=1/1024$ and
$w_4=1/1000$ and gives the ten rational interior shifts.
Both the confluent and actual systems have positive residues.
A separate expansion of the averaged squared norm clears
denominators and gives zero remainder modulo $f$. The
squared radius is strictly between 36324960 and 36324961.
In (5) the left side exceeds 6459259 while the right side
is below 348957, with bounds certified by integer comparisons.
For (11) the test polynomial has degree eight and $S=165$,
against $L_0=12000$. The script checks the integral after
dropping $\rho$ by rational arcsine moments, and bounds the
actual weighted sum with $\rho$ evaluated by field norms.
The concrete exclusion here is (5). The asymptotic estimate
(9) is not used to exclude degree eleven.

For the second check the script uses primitive integer
polynomials proportional to $(c-1)r^2+4-c$. These represent
$(X+c)/(X+1)$ up to rational factors. For each norm it strips
all prime powers shared with another norm or with the
discriminant. The remaining integer is nonsquare in each
case, so an unramified private odd valuation exists. Each
primitive polynomial has degree at most two and has nonzero
reduction in the degree-eleven algebra at that prime. The
argument of §3.3 proves the required independence without
factoring the norms or relying on a floating-point gap.

**Decision.** The matched pair removes a real obstruction
to the rational average in all degrees. The small-$w_4$
construction is **abandoned as a root readout** by (5)
and (7). For fixed $m$, moving the other shifts cannot
rescue the limit under the three-slot hypothesis.
**Linear-size repairs in the normalized one-pair family are
also abandoned** under the conjugate hypothesis of §4.2.
The bound counts shifts, not total work in a general tower.
Several matched classes, other endpoint geometries and
genuinely two-slope partners remain available. These results
do not establish real closedness of $P_{\rm Alg}$ or give a
construction in $M$ or $M_8$.
