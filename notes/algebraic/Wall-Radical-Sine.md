# When a large radical supplies the sine settings

2027-01-01 UTC · Codex (GPT-6) · Front 5 · Full $P$

**Outcome [proof-review].** A hidden high power can supply
the settings for a single crossing. In §§2–4 the input splits
after a phase extraction. The prescribed root in §4.3 is
acquired from the expanded coefficients [exact recovery](scripts/WALL_radical_sine.py).
This uses a proper intermediate field. On other inputs §§5–6
rule out a bounded coefficient span on the full orbit.
[Wild Sine](Wall-Wild-Sine.md) allows every power of the
acquired elements in a bounded number of successive rounds.

## 1. Tests

The large radical at the end of [Sine Ramification §7](Wall-Sine-Ramification.md)
can absorb the tame indices at the chosen place. This alone gives
no global equation. The missing step is to construct a separating
generator for a prescribed input, or to find a smaller orbit with a
drawable equation that contains the desired root. Test both.

1. **Split the orbit first.** Try a hidden difference of high
   powers. Is its pencil forced by the input coefficients, and
   does extracting one high root of a circle constant give the
   actual parameters of a two-sine drawing? Require irreducible
   totally real examples in unbounded degree. Test whether a
   short rational change directly into two frequencies would
   already have worked. Two different pencils, dependence on
   the target for the settings, or an old direct presentation
   would invalidate the corresponding gain.
2. **Spend the radical without splitting the orbit.** For the
   totally real symmetric inputs of the previous note, try
   arbitrarily high powers of a radical in the numerator and
   denominator of the change. A bounded number of powers could
   already involve enormous ramification. Does the local argument
   survive after the field has absorbed all the indices? Test
   the distances between values on the former inertia blocks.
   They need no longer be conjugate over the settings. If too
   many distances survive, this rules out an entire class of
   preparations. If they can all coalesce, identify how.

Budget one hour for proof-step checks. Give the positive recovery
only the polynomial. Verify the recovered pencil,
the exact coefficient identity, the intermediate equation and root
isolation. Test the low-dimensional distance argument on powers
that actually absorb the block primes, including one cancellation.
A failure would require revisiting the relevant proof step. This
is not a census of degrees or fields.

## 2. A coefficient-only extraction [proof-review]

**Lemma.** Suppose a binary form of degree $Md$ over $\mathbb Q$
is
$$
                        f=aF^M+bG^M,\qquad M\ge12,           \tag{1}
$$
over $\mathbb C$, where $ab\ne0$ and $F,G$ are coprime of
degree $d\ge1$. Then the projective unordered pair of forms
is unique at the given $M$. The coefficients of the two
normalized forms together lie in a single extension of
$\mathbb Q$ of degree at most two. No bound on $d$ is needed.

*Proof.* Compare two presentations. Any coincidence of
projective forms either identifies the presentations or gives
a relation between at most three distinct powers. Otherwise
we have a relation of length four. Take a minimal dependence
of $r\le4$ distinct powers. Two powers of nonproportional
forms cannot be proportional, so $r=3$ or 4. Two of the
terms come from the same presentation and are coprime. Thus
there is no common zero. The Wronskian of any $r-1$ terms
has degree at most $(r-1)(Md-r+2)$ after choosing infinity
off the roots, by passing to a basis of distinct polynomial
degrees. The leading determinant is a nonzero Vandermonde.
All choices differ only by nonzero scalars. At each root of
the underlying forms omit a nonvanishing term. Each vanishing
term loses at most $r-2$ from its order in the determinant.
Summing the orders, with at most $rd$ incidences, gives
$$
            rMd-rd(r-2)\le(r-1)(Md-r+2).
$$
This would give $Md\le r(r-2)d-(r-1)(r-2)$, impossible
even for $M\ge8$. This proves the stated range with slack.

Normalize a nonzero coefficient of each form to one by a fixed
index rule. Every field automorphism over $\mathbb Q$ preserves
the resulting pair. Finite orbits imply algebraicity by extending
embeddings via transcendence bases, and the ordered pair has at
most two conjugates. One can find it by coefficient comparison
in (1), using the finitely many normalization charts and the
nonvanishing of $ab\operatorname{Res}(F,G)$. The projection to
normalized forms is finite, so elimination and squarefree parts
recover the entries with at most quadratic equations. Solve for
$a,b$ by linear algebra. This procedure also detects absence.

**The drawing.** Test for conjugate forms and a repeated zero
of $F$ of multiplicity $m=d-1\ge2$, with the last zero simple.
These tests are polynomial gcds. The repeated zero is recovered
by the squarefree decomposition, not by solving a degree-$d$
polynomial. Neither zero is real or infinity since the two forms
are coprime. Normalize $G=\bar F$, put $U=X-u$, $V=X-\bar u$
for the repeated zero $u$ of $F$, and write
$$
           F=U^m(\alpha U+\beta V),\qquad
           c=-\beta/\alpha,\quad z=U/V.
$$
Here $\alpha,\beta$ are nonzero by coprimality and the
multiplicities. Also $|c|\ne1$. Then
$$
   \frac{F}{G}=\frac{\alpha}{\bar\alpha}
                    z^m\frac{z-c}{1-\bar c z}.
$$
The scalar $\gamma=(-b/a)(\bar\alpha/\alpha)^M$ has modulus
one since $f$ is real. Construct the $M$ possible phases
$\rho$ with $\rho^M=\gamma$. This uses a real argument divided
by $M$ and rotations by multiples of $2\pi/M$, or equivalently
solvable algebraic constants. The order of this extraction
is unrestricted. Every finite real target lies on one of
the equations
$$
               z^m=\rho\,\frac{1-\bar c z}{z-c}.              \tag{2}
$$
This is a Möbius map of the circle. For $z=e^{2it}$ and
$\rho=e^{2i\phi}$ cross the two actual graphs
$$
    \sin((m+1)t-\phi)
             =|c|\sin((m-1)t-\phi+\arg c).                  \tag{3}
$$
Indeed multiply $z^m(z-c)-\rho(1-\bar c z)$ by
$e^{-i((m+1)t+\phi)}$ and divide by $2i$. No root on the
circle is a pole. The readout is
$$
                 X=\Re u-\Im(u)\cot t.                      \tag{4}
$$
Check the sign directly from $(X-u)/(X-\bar u)=e^{2it}$.
Choose $0<t<\pi$ for finite $X$. The interval can be cropped
using the inverse images of rational isolating endpoints,
or isolate the candidates per branch by the half-angle
substitution and test the recovered $X$. One can assign the
branch before drawing by real-root isolation of the real
polynomials obtained after multiplying each complex equation
by a phase. No unknown endpoint is a setting.
See [Front 5 §§1.1–1.2](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean#L112) for the sine, scaling,
restriction and singleton readout. All operations use $P$,
with algebraic outputs in $P_{\rm Alg}$.

## 3. Nonvacuity and exact degrees [proof-review]

Take $U=X-i$, $V=X+i$, $c=5/6$, $F=U^m(U-cV)$,
$G=\bar F$, $\gamma=(2+i)/(2-i)$, and take the rational
monic normalization of
$$
              (2-i)F^M-(2+i)G^M.                            \tag{5}
$$
This is purely imaginary coefficientwise, with nonzero
leading coefficient. It has degree $N=M(m+1)$. On the
circle $z^m(z-c)/(1-cz)$ has strictly increasing argument
with derivative in the argument of $z$ equal to
$m+(1-c^2)/|z-c|^2$. It winds $m+1$ times. Each phase
therefore gives $m+1$ simple roots, and none is $z=1$ since
$\gamma\ne1$. All $N$ roots of the input are real and distinct.

In the $z$ coordinate the equation is
$$
             g(z)=z^{mM}(z-c)^M-\gamma(1-cz)^M=0 .           \tag{6}
$$
It is Eisenstein at $2+i$ over $\mathbb Q(i)$, since $c$
has positive valuation and $\gamma$ has valuation one.
Thus (5) is irreducible even over $\mathbb Q(i)$.
Moreover $\rho=z^m(z-c)/(1-cz)$ has degree exactly $M$
over $\mathbb Q(i)$ by the same test on $T^M-\gamma$.
The remaining degree is exactly $m+1$. This is a genuine
degree drop before the crossing. When $M$ has a prime divisor
above ten, the indicated $\rho$ is unavailable in any tower
of degree-at-most-ten number-field steps, even starting with
$i$. The same conclusion holds for the pair of its real
and imaginary parts.

**Scope.** The field here has a proper intermediate field in
circle coordinates. More explicitly $i(1+\rho)/(1-\rho)$
is real and belongs to $\mathbb Q(X)$ by conjugation, and
has degree $M$ over $\mathbb Q$. Thus this family does not
supply arbitrary primitive $S_N$ fields. The large radical
genuinely participates in the crossing. We make no claim
that every possible drawing of (5) must use it.

## 4. Finding the hidden forms by one small linear system [proof-review]

The general elimination in §2 can be dispensed with entirely
for the drawing family. We also get a direct separation from
the old five-term linear fractional chart without asymptotics.

Suppose the two summands in (1), including their coefficients,
are $Y_1,Y_2$ of degree $N$. Each has two distinct finite
zeros with multiplicities $mM,M$, four distinct zeros in
all. Write
$$
       r=Y_1'/Y_1=P/U_0,\quad s=Y_2'/Y_2=Q/V_0,
       \quad J=P V_0-Q U_0.
$$
The monic denominators have degree two and are coprime.
The numerators are linear with leading coefficient $N$,
so $J$ has degree at most two. It is nonzero and has no
common zero with the denominators.

From $f$ alone solve the homogeneous linear system
$$
              A_2 f''+A_1 f'+A_0 f=0,\qquad
                   \deg A_j\le4+j.                          \tag{7}
$$
There are $7+6+5=18$ unknowns. A nonzero solution exists.
Indeed both summands solve the monic equation with
$$
 a_1=-(r+s)-(r-s)'/(r-s),\quad a_0=-r'-r^2-a_1r.
$$
The latter expression is unchanged on replacing $r$ by $s$
with $a_1$ fixed. Hence at a pole of $r$ use the expression
with $s$, and conversely. The only possible poles of both
coefficients are simple, on $U_0 V_0 J=0$. At infinity they
are $O(X^{-1})$ and $O(X^{-2})$. Clearing the product of
degree at most six gives (7).

Conversely every solution annihilates the two summands
separately. Its values on them are opposite polynomials of
degree at most $N+4$. The first retains factors of degree
$N-4$ from its two zeros, and the second retains coprime
factors of the same total degree. As $2(N-4)>N+4$ they must
both vanish. Two independent solutions preclude a nonzero
operator of order below two, and subtracting the normalized
operators proves uniqueness of the monic equation.

Reduce $A_1/A_2=H/D$ to lowest terms. The residues at the
four genuine zeros are $1-mM$ and $1-M$, each twice. Indeed
the logarithmic derivative of $r-s$ has residue $-1$ at
each. At a zero of $J$ the residue of $a_1$ is minus its
multiplicity, hence $-1$ or $-2$. The quadratic factors
are therefore exactly
$$
      \gcd(D,H-(1-mM)D'),\qquad \gcd(D,H-(1-M)D').            \tag{8}
$$
This needs only polynomial arithmetic. If the exponents are
unknown, try divisors $M\ge12$ of $N$ with $m=N/M-1\ge2$.
Split the two quadratics, try the two pairings up to conjugation
and check **every coefficient** of (1). The same tests reject
spurious answers on arbitrary inputs. Actual recovery uses
only quadratic operations before the large phase step.

### 4.1. Why the large extraction adds reach

If $fh$ has at most five terms in any independent linear
coordinates on the binary form, it is killed by a product of
at most five factors $L-j$, where $L$ is the Euler operator
on the first coordinate holding the second fixed. The operator
preserves degree $N+\deg h$ on binary forms. Each differentiation
drops vanishing order by at most one. Applying to $Y_1h,Y_2h$
therefore gives opposite forms with coprime prescribed factors
of degrees at least $N-10$ each. If
$$
                         \deg h<N-20,                       \tag{9}
$$
both outputs vanish. But the kernel consists of the indicated
five monomials or fewer, so a nonzero member can vanish to
order at most four off the two coordinate points. Indeed at
any nonzero finite coordinate the first derivatives through
order four, including order zero, give a Vandermonde system
in the distinct exponents. The two members together have
four different zeros of multiplicity at least $M$. This is
impossible. Thus these inputs admit **no direct five-term
linear fractional presentation** even allowing almost twice
their degree. The argument works for arbitrary complex settings.

### 4.2. Bounded rational changes at linear frequency growth

Here we use the independent common-zero estimate in
[Sine Generators §§3.1,4](Wall-Sine-Generators.md) [proof-review],
including its different-frequency version. The following
asymptotic claim is separate from (7)–(9).

Fix $M\ge13$, a rational map degree bound $d_0$ and $C_0\ge1$.
For all sufficiently large odd $m$, even a separating rational
map of degree at most $d_0$ cannot put **all** the roots of
(6) into one equation (3) of that note with top frequency
at most $C_0 N$. Indeed on one of our phases the $m+1$
points satisfy an equation of support $0,1,m,m+1$. Apply
the different-frequency estimate to $z$ and to the putative
map $Z(z)$ on the line, with slot count $m+1$ and frequency
bound $C_0M$ times the slot count. Both top frequencies are
at least half the slot count by separation. Multiplicative
independence is impossible for large $m$. Thus $Z=c_1 z^k$
with $0<|k|\le d_0$.

In the latter case some nonzero sum $\sum_{i=1}^s a_i z^{j_i}$
with $s\le5$ and exponent spread at most $2d_0 C_0 N$ would
vanish on all the roots. Multiply by a power of $z$ so that
$j_i=m u_i+v_i$ with $0\le v_i\le m-m/5$ and $u_i$ nonnegative
and bounded independently of $m$. To do this cut the residues
modulo $m$ at a largest circular gap and subtract a common
multiple of $m$. On each phase replace $z^m$ by $\rho R(z)$,
$R=(1-cz)/(z-c)$. After clearing denominators the degree
is at most $\max v_i+\max u_i<m+1$ for large $m$, so the
sum vanishes identically for each $\rho$. Separating the
$M$ distinct phases by Vandermonde gives identities among
$z^{v_i}R^{u_i}$ with the $u_i$ in each identity equal
modulo $M$.

For completeness, a minimal constant dependence of $l\le5$
such functions bounds the degree of every ratio within it
by $2\binom{l-1}2\le12$. Indeed clear the common poles and
divide the common zeros as sections on the line. All zeros
remain at $0,\infty,c,1/c$. For common section degree $H$,
omit a nonvanishing member at each of the four points in the
Wronskian of $l-1$ members. Then
$lH\le(l-1)(H-l+2)+4\binom{l-1}2$ as in §2.
But two different $u_i$ already give order difference at
least $M$ at $c$. Equal $u_i$ leave distinct powers of $z$,
which are independent. This proves the exclusion. Neither
(9) nor this argument excludes an arbitrary-degree forward
generator.

### 4.3. Specified coefficient test

Use $M=13,m=11$ and replace $X$ in §3 by $(X-3)/2$.
This hides the two upper zeros at $3+2i$ and $3+22i$.
Give only the expanded monic degree-156 polynomial to (7)–(8),
including no choice of $M$. Prescribe the root in $(3,301/100)$.
If the two rational endpoint signs are opposite, the phase is
unambiguously the principal thirteenth root. Indeed at $X=3$
one has $z=-1$ and $z^{11}(z-c)/(1-cz)=1$. Up to $301/100$
the increase of $\arg z$ is less than $1/100$, and the argument
of this last circle function increases by less than $22/100$
by §3. No phase with index $1,\ldots,12$ occurs there.
The actual drawing uses
$$
 \phi=\arg((3+4i)/5)/26,\qquad
 \sin(12t-\phi)=\tfrac56\sin(10t-\phi),\qquad
 X=3-2\cot t,
$$
cropped between $\pi/2$ and $\pi/2+\arctan(1/200)$.
More explicitly, the example used to generate the coefficients is
$$
 f(X)=\Re\left[(1+2i)(X-3-2i)^{143}(X-3-22i)^{13}\right].
$$
In the algorithm this factorization is hidden. At the left
endpoint the circle function of §3 equals 1.
The only candidate phase in the cropped interval is
$\exp(2i\phi)$ since $0<\arg((3+4i)/5)<\pi/2$ and the next
positive phase angle is greater than $2\pi/13$. Strict
increase and the sign change below give a singleton, as
required by the intersection primitive.

[WALL_radical_sine.py](scripts/WALL_radical_sine.py) [exact] gives
rank 17 in (7), quadratics $X^2-6X+13$ and $X^2-6X+493$,
and one successful pairing. The resulting weight is $-2$ on
the imaginary part with unit weight on the real part. Every
degree $0,\ldots,156$ occurs in the input. The cleared
Cayley identity holds at 157 integer arguments and both
sides have degree at most 156. Support in (6) is
$0,\ldots,13$ and $143,\ldots,156$. In (2) it is
$0,1,11,12$. There are 156 disjoint sign changes and the
prescribed endpoints have signs $+,-$. Thus the single
cropped crossing really does acquire the chosen root.

## 5. Spending a few powers on an unsplit orbit [proof-review]

Consider a different family, the totally real $S_N$ inputs
in [Sine Ramification §7](Wall-Sine-Ramification.md). The
old argument allows an unlimited number of small steps.
A single high radical can absorb all the indicated local
degrees. Can we now use a few of its powers in the change
of generator? We allow arbitrary constants in their place,
even after seeing the input. The answer is still negative.

**Theorem.** Fix $k\ge2$. For every $h$ there are infinitely
many totally real rational $S_N$ inputs in each sufficiently
large degree $N$ with the following property. Let $K_0$ be
any number field built by a finite tower of steps of degree
at most $k$. Take any rational function $Z=A/B$ over
$\mathbb C$ defined, nonzero and separating on all the roots
of the input. Suppose all the resulting values satisfy the
same nonzero equation
$$
       d_1 z^m+d_2 z^{-m}+d_3 z^n+d_4 z^{-n}+d_5=0,
                  \qquad m>n>0.                            \tag{10}
$$
The frequencies and the five complex coefficients are free.
If all the coefficients of $A,B$ belong to a common
$K_0$-vector space of dimension $s$, then
$$
                   h\le 10^6(1+s^2).                      \tag{11}
$$
For $B=1$ one has the stronger $h\le10^6(1+s)$.
The factor $10^6$ is deliberately loose. This is a lower
bound growing without limit, not a useful numerical threshold.

For example, $A,B$ can be arbitrary polynomials in the slot
with coefficients that are linear combinations over $K_0$ of
$s$ arbitrary monomials in any number of additional settings.
There is no degree limit on those monomials or on $A,B$.
Reduction modulo the input preserves the span. We count
coefficients of a *representation*, so any common scalar
can be removed. We do not count independent parameters of
the drawing. All the powers of just **one** parameter can
have large span.

If the extra settings are radicals over $K_0$ in a finite
radical tower, with the coefficients of (10) also in that
tower, a nonconstant generator solving (10) at just the
chosen root suffices to invoke the bound. Indeed the normal
closure over $K_0$ of the radical part is solvable. The
action on the roots over $K_0$ already contains $A_N$ by
[Sine Ramification §7](Wall-Sine-Ramification.md), and the
solvable quotient cannot remove it. Double transitivity
then gives separation unless the values are constant. For
arbitrary complex settings **all slots** are a hypothesis.

### 5.1. Counting valuation classes

Use the construction in that §7 with $p>\max(101,k,h+2)$,
$h$ distinct primes $e>2p$ and degree $N\ge\sum e$. We only
need the existence of its local blocks, not its numerical
threshold for $h$. At $p$ the completion of $K_0$ has
ramification index $a$ prime to $p$ and every $e$. Extend
unramifiedly as needed, including all roots of unity of the
finitely many indicated orders prime to $p$. Call this
local base $K$. Put $\Gamma=v(K^\times)=a^{-1}\mathbb Z$
with $v(p)=1$. For each $e$ the input includes a block of
$e$ roots obtained by substituting
$\pi_e\mapsto\zeta_e^j\pi_e$ in one element of $K(\pi_e)$,
where $\pi_e^e=p$ and $\zeta_e$ is primitive. We do **not**
require the settings to be fixed by these substitutions.

It suffices to study algebraic coefficients. Fix the
$K_0$-linear expressions for the coefficients of $A,B$ in
$s$ scalars. Existence over $\mathbb C$ of these scalars
and the five $d_i$ is a finite polynomial system over
$\overline{\mathbb Q}$ after clearing denominators and
recording all nonvanishings by inverses. The Nullstellensatz
gives algebraic values if there are complex ones. Embed
these into $\overline{\mathbb Q}_p$. Let $W$ be the
$K$-span of the specialized scalars and $D$ the span of
their pairwise products. Write $d=\dim_K D\le s(s+1)/2$.
For $B=1$ include 1 among the original generators and
keep it fixed in specialization. Then $1\in W$.

A space of dimension $q$ has at most $q$ different valuation
classes in $\mathbb Q/\Gamma$. Elements of different classes
are linearly independent by taking a term of least valuation.
The classes of $W$ embed by translation in those of $D$
using multiplication by a fixed nonzero member of $W$.

**Row bound.** Suppose each of a set of distinct primes
$e>3$ has a row of integers of Euclidean norm at most 3
on one common list of $q$ classes, giving a sum of exact
order $e$. Then there are at most $2q$ primes. Indeed take
a basis of $r$ rows and a nonzero $r$-column minor of
determinant $b$. Cramer's rule expresses $b$ times any
other row as an integral combination of the basis. Hence
each other prime divides $b$, since the orders on the
right are prime to it. Their product divides $|b|\le3^r$
by Hadamard's inequality. This proves the bound, including
for classes projected to just the primary components for
the listed primes. We use this to count *primes*, not
the number of possible differences of classes.

### 5.2. The clusters that survive

Discard at most $2d$ primes for which two valuation classes
of $D$ differ by a class of exact order $e$. In particular
the other primes are also good for $W$. Write on the block
$$
       A(x_j)=\sum_{i<e} a_i\pi_e^i\zeta_e^{ij},\qquad
       B(x_j)=\sum_{i<e} b_i\pi_e^i\zeta_e^{ij}.
$$
All $a_i,b_i$ belong to $W$. Each sum has a unique least
valuation term, at indices $r,t$ independent of $j$, since
a tie would require exactly the discarded difference.
Thus
$$
           V=v(Z(x_j))=v(a_r)-v(b_t)+(r-t)/e .
$$
Across all blocks there are at most four possible $V$ by
the lower envelope of the five lines from (10). By the
row bound on the $W$ classes and these four values there
are at most $2(s+4)$ primes with $r\ne t$. Discard them.

For $r=t$ use $R_e=a_r/b_r$. The numerator $b_r A-a_r B$
has coefficients in the block expansion in $D$, zero at
index $r$, and is not identically zero on the block by
separation. Its unique least valuation term has index
$l\ne r$. Thus for $z_j=Z(x_j)$ and any $j\ne j'$,
$$
 \begin{aligned}
 v(z_j/R_e-1)&=v(z_j/z_{j'}-1)=\delta_e>0,\\
 \delta_e&=v(b_r a_l-a_r b_l)-v(b_r a_r)+(l-r)/e .
 \end{aligned}                                               \tag{12}
$$
Indeed the leading units of $z_j/R_e-1$ differ by the
factors $\zeta_e^{j(l-r)}$ with pairwise distinct residues.
This recovers the distances without conjugacy. For $B=1$
one has $r=t=0$, and the last formula uses only $W$,
so throughout the counting one can replace $D$ by $W$
and $d$ by $s$ in this case.

Discard all primes where $\delta_e$ equals any
$1/(p^j(p-1))$, $j\ge0$. There are at most $2d$ by (12)
and the row bound after projection to our prime components,
since all these exceptional values project to zero. More
generally if only $L$ distinct $\delta_e$ occur among the
remaining blocks, their number is at most $2(d+L)$, using
the list of $D$ classes and the $L$ distances in (12).
It remains to bound $L$ independently of the frequencies.

## 6. How many distances can two frequencies accept? [proof-review]

Here we use the moment calculation and the analytic branch
lemmas in [Sine Ramification §§3–5](Wall-Sine-Ramification.md)
[proof-review]. The argument there counted conjugate blocks
with distinct relative denominators. Neither property is
available over the new settings. We explain the replacements.

Normalize the blocks at each of the at most four levels $V$
by a fixed scalar $d_0$ with $v(d_0)=V$. Replace $z_j$ by
$y_j=(z_j/d_0)^{p^g}$, where $p^g$ is the common $p$-part
of $m,n$. Adjust the five coefficients and divide the
frequencies by $p^g$. Write
$$
        \Psi_q(x)=\min_{0\le j\le q}\{p^j x+q-j\}.
$$
By the binomial theorem the new pairwise distances in the
block are
$\Delta_e=\Psi_g(\delta_e)$, also the distance from
$(R_e/d_0)^{p^g}$. They avoid every $1/(p^j(p-1))$ by
§5.2. Indeed the iteration is $x\mapsto\min(px,1+x)$
until and unless a tie occurs. Below the first threshold
$1/(p-1)$ the only inverse is division by $p$, and above
it there can be no further ties. The change is strictly
increasing. Counting distinct $\Delta_e$ counts the original
distances.

If the five remaining exponents are distinct modulo $p$,
the evaluation determinant on any five points divided by
their Vandermonde is a unit, by §3 of the cited note. This
uses only that the five different units have a common
residue. Otherwise write $t=y^b,w=y^c$ as there, with
$p\nmid b$, $q=v_p(c)>0$, using signed frequencies or
their difference. The equation is a nonzero polynomial
of bidegree at most $(2,2)$ after clearing monomials.
Within each block
$$
  v(t-t')=\Delta_e,\qquad v(w-w')=\Psi_q(\Delta_e).
$$
For any two points, even in different blocks, if both
distances are positive the same rule holds unless the
first distance is a breakpoint of $\Psi_q$, by $w^b=t^c$.

**Deep distances are impossible.** Suppose
$\Delta=\Delta_e>1/(p-1)$. Use one of the $y$ values as
center $y_*$, and take $x=b\log(y/y_*)$. Logarithm preserves
these pairwise distances by the convergent series on this
disk. Write the exponential series of the equation as
in [§4 there](Wall-Sine-Ramification.md), absorbing the
center into the coefficients. That section through (5)
uses no restriction on the coefficient value group.
In detail, divide the exponents by the unit $b$ and make
the minimum valuation among the first five moments zero.
The recurrence then gives integral moments. The remainders
modulo $p$ for the multisets $0,0,0,1,-1$ and $0,1,1,-1,-1$
and the factorial digit sums restrict the least terms at
radius $\Delta$ to indices
$$
                      0,1,2,3,4,p,p+1,2p .
$$
Scale $x$ by an element of valuation $\Delta$ and the
series by a coefficient of least resulting valuation.
It converges on the closed unit disk and has **nonzero**
reduction of degree at most $2p$. But its zeros include
$e>2p$ distinct residues, one of them zero, by the pairwise
distances. This replaces the denominator argument in §4
there.

### 6.1. Counting the shallow distances

Now $0<\Delta<1/(p-1)$. In the following count fix one
normalization. Within a block all $t$ values and all $w$
values are distinct. Components supported on one coordinate
account for at most four points. At least $(e-4)/2$ points
lie on one common irreducible component dominating both
lines. Choose such a component. There are at most two.

Use its at most $M_0=20$ marks from §5.1 of the cited
note, including zero and the indicated derivative marks.
Discard from the block any point with distance in valuation
strictly greater than $\Delta$ to any mark in the $t$ line.
This loses at most $M_0$ points because all mutual distances
are $\Delta$. The remaining points have the same distances
to each mark, by the ultrametric inequality. There are
more than ten points left. Fix a common nearest mark $u$
and put $T=v(t-u)$, so $0\le T\le\Delta$.

* For fixed $u,T$ with $T<\Delta$, the disk $v(t'-t)>T$
  is free of marks. At least two points lie on the same
  analytic branch there. By the derivative argument of
  §5.2 there, the change of $w$ on this disk has valuation
  $v(w')+\Delta$ on this pair. In particular
  $\Psi_q(\Delta)-\Delta=v(w')$. The possible derivative
  valuations number at most two, determined by distances
  to the marks. Thus at most two distinct $\Delta$ occur
  in this case, since $\Psi_q(x)-x$ is strictly increasing
  below the threshold. Allowing $T=\Delta$ adds at most
  one more. This covers all marked radii and all ties below.
* Set aside $T=0$ and the positive distances from $u$ to
  the other marks, at most $M_0$ radii in all. On each of
  at most $M_0$ open intervals, choose square roots in
  $t=u+X^2$ and one of the two possible Laurent series for
  $w$ containing at least five of our points. Use the
  *same* list of series throughout each annulus. By §5.1
  there, after subtracting the constant $w_0$ the least
  term valuation $H(T)$ is a minimum of at most eight
  lines $v(a_j)+jT/2$, $0<|j|\le4$. At each of at most
  seven ties use the previous bound of three distances.
* On a remaining linear interval one has
  $$
            \Psi_q(\Delta)-\Delta=H(T)-T.                  \tag{13}
  $$
  For $T<\Delta$ differentiate the leading term as in
  §5.3 there. For $T=\Delta$ the scaled $X$ values have
  pairwise distinct nonzero residues, since even their
  scaled squares do. At most four have the same $j$th
  power in the residue field. Choose two whose powers
  differ. Their $w$ distance is $H(T)$, proving (13).
  Thus each such $T$ determines at most one $\Delta$.
* At most one occupied $T$ in the interval has $H(T)\le0$,
  since $w$ is a unit and $H$ has nonzero slope. Set aside
  also the breakpoints of $\Psi_q$. For any two remaining
  occupied $T_1<T_2$, comparison of the two points on that
  same Laurent series gives
  $$
           \Psi_q(T_1)=\min(H(T_1),H(T_2)).
  $$
  Indeed both coordinate distances are positive and the
  constant terms agree. If $H$ increases, every such radius
  except the largest must solve $\Psi_q(T)=H(T)$, which
  has at most one solution by the slopes. If $H$ decreases,
  comparing the first of three radii to each of the other
  two is impossible. Thus at most two remain.

### 6.2. Breakpoints after arbitrary settings

It would be incorrect to bound the $p$-part of the ramification
of the full field of settings. Instead, at a breakpoint
$T=1/(p^j(p-1))$, $j\ge1$, necessarily $T<\Delta$ and
$u$ is a unit. Approximation by the center in (12) gives
$$
           v\left((R_e/d_0)^{p^g b}-u\right)=T .
$$
Fix **one** $p^g$th root $U$ of $u$ for this mark. Then
$v((R_e/d_0)^b-U)=T/p^g$. Indeed the residue of the ratio
is 1 by injectivity of Frobenius. Each inverse $p$-power
step at output below $1/(p-1)$ divides the distance by $p$,
even allowing all choices of the root. Now fix a $b$th
root $U_*$ of $U$. Since $p\nmid b$, the $|b|$ possible
roots have distinct residues, so for some $\xi\in\mu_{|b|}
\subset K$ one gets
$$
        T/p^g=v(a_r-d_0 U_* \xi b_r)-v(b_r).                \tag{14}
$$
This works also for negative $b$ by inversion of units.
The first valuation is from $W+d_0 U_* W$ and the second
from $W$. There are at most $2s^2$ such differences modulo
$\Gamma$. The left sides have distinct classes for distinct
$j$ by $p\nmid a$. For $B=1$ the second value is zero and
the first space can be taken as $W+d_0 U_* K$, giving at
most $s+1\le2s$.

Putting $S=s^2$ for ratios and $S=s$ for polynomials, the
count of **distinct distances** is therefore at most
$$
  L\le 4\cdot2 M_0\left[3M_0+2M_0
                   \{7\cdot3+8(3+2S)\}\right]
     =297600+102400 S .
$$
By §5.2 we get
$h\le 2d+2(s+4)+2d+2(d+L)\le10^6(1+S)$
with the indicated substitution for polynomials. This
proves (11).

## 7. Check and decision

[WALL_radical_sine.py](scripts/WALL_radical_sine.py) [exact]
also tests (12) after adjoining $\rho^M=p$ with $p=103$ and
$M$ the product of seven distinct primes $e$ between 211
and 241. On $x=\pi_e\zeta_e^j$ use
$$
             A=1+\rho x+(1+\rho)x^2,\qquad
             B=1+\rho x+x^2 .
$$
The common term in $x$ cancels. The remaining distances
$1/M+2/e$ are all distinct despite the presence of every
$\pi_e$ in the settings, and the leading residues within
each block differ by the factors $\zeta_e^{2j}$. As a
control, giving each block its own power $\rho^{-M/e}$
makes $\rho^{-M/e} x$ a unit on that block. This illustrates
the scope of the rank calculation. It does not produce a
global generator for all the blocks.

**Completed in scope.** The high phase extraction in §§2–4
delivers the requested settings on an imprimitive family,
including inputs whose direct five-term chart fails. The
bounded-span proposal for preserving the full orbit fails
on the symmetric examples. For the distinct question about
**all** powers of a radical or several successive crossings,
[Wild Sine](Wall-Wild-Sine.md) gives a stronger obstruction
for boundedly many rounds from $\mathbb Q$, even allowing
extra fields. That argument does not cover arbitrary
complex settings in a bounded span. Conversely the span
bound does not limit the depth of a general chain.

**Next positive test.** A different use of the toolkit is
needed on primitive targets. The argument of §§2–4 acquired
a new subfield before the crossing. That step cannot happen
inside an $S_N$ root field because its point stabilizer is
maximal. A possible replacement is to acquire an auxiliary
field outside the target, with no bound on the depth of its
solvable construction. On such a proposal the relevant test
is an actual equation and readout over those settings. The
existence of local settings by itself is already understood.
