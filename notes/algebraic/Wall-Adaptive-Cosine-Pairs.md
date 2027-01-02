# Constructing a pair from one cosine root

2027-01-02 · Codex (GPT-6) · Front 5 · full $P$ · [proof-review]
except for the marked checks

## 0. Prescribe the input first

Let $K=\mathbb Q(a)$ be totally real of odd degree $n\ge5$, with
normal closure $N$ of group $S_n$. The input supplies a presentation
and a real isolating interval. We can change generator by arithmetic in
the presented algebra, retaining the inverse. Put $f(X)=N_{K/\mathbb Q}(X-a)$.
We seek the [pair identity (1a)](Wall-Cosine-Square-Products.md#L144)
with $m>n$ separated shifts, so the reciprocal offsets recover the
prescribed root. Neither full product is a substitute.

**Mechanism.** Allow the frequency and coefficient to depend on the
input. Use the adjacent pencil
$$
 C_0=2,\quad C_1=X,\quad C_{j+1}=XC_j-C_{j-1},\qquad
 H_c=C_m+cC_{m-1}.                                             \tag{1}
$$
First descend the common square class of the columns and bound its
support *before* choosing the helper. Then solve for $c$ using three
input conjugates. Recover the pair itself by multiplication in two
copies of a smaller algebra. Even $m$ is important since multiplying
the columns then erases the common class.

**Tests.** Can the descent lose a sign or introduce primes depending
on $c$? Either would invalidate the proposed finite list. Can the
three values give a degenerate unit equation, or spurious settings
that pass the final test? Check both directions on exact controls.
Independently try to defeat the construction for some prescribed
inputs, simultaneously at every frequency and after arbitrary
projectivities integral and invertible at 3. A counterexample to
the residue or valuation calculation would leave this attempt open.
If it works, test whether a bounded loss of precision can repair
the construction. Budget one hour of computation for these proof
checks. No field census.

## 1. A square in degree $nm$ supplies the pair

Let $b$ have degree $m$, with conjugates $b_j$, splitting field $B$
and root field $F$. Assume $K$ and $B$ linearly disjoint. It suffices
that the columns form one orbit and that the following equation holds
for every pair. For a two-homogeneous group such as $S_m$ it is enough
to impose it for *one* unordered pair. Write
$$
 l_j=a-b_j,\quad L_j=N_{KB/B}(l_j)=-f(b_j),\quad d_j=l_j/L_j,
 \qquad J_{ij}=\mathbb Q(b_i+b_j,b_i b_j).
$$
None of these factors is zero. The equation is
$$
                 d_i d_j\in (KJ_{ij})^{\times2}.               \tag{2}
$$

**One-root construction.** Equation (2) for all pairs is equivalent
to the existence of a class $e\in K^\times/K^{\times2}$ with square
rational norm and
$$
                  w^2=d_1/e,\qquad w\in KF.                    \tag{3}
$$
The class is unique. From a solution, transport $w$ as the same
polynomial in each $b_j$, giving $w_j$. The *actual pair root* is
$e w_i w_j$. It is symmetric in the two labels and belongs to $KJ_{ij}$.
This construction includes even $m$ and does not require $e$ square.

**Proof.** In $KB$ the class of $d=d_1$ is invariant under
$G=\operatorname{Gal}(B/\mathbb Q)$ by (2). Here is the odd-norm
argument of [Relative Tests §1](Wall-Relative-Tests.md) with no
restriction on $G$. Set $s=L_1^{(1-n)/2}$, so $N_{KB/B}d=s^2$.
Of the roots of $\sigma d/d$ take $u_\sigma$ of norm $\sigma s/s$.
There is exactly one since $n$ is odd. The same uniqueness gives
$u_{\sigma\tau}=u_\sigma\,\sigma u_\tau$. For some $z\in KB$,
$v=\sum_\sigma u_\sigma^{-1}\sigma(z)$ is nonzero by linear
independence of field automorphisms. Then $\sigma v=u_\sigma v$.
Every automorphism fixing $b_1$ has $u_\sigma=1$, so $v\in KF$.
Now $e_0=d/v^2\in K$ and $s/N_{KB/B}v$ is **fixed by $G$**,
so $N_{K/\mathbb Q}e_0$ is already a square in $\mathbb Q$.
For uniqueness, if a square-norm class $t$ from $K$ dies in $KB$,
take $r^2=t$ there. Each $\sigma r/r$ is a sign. But $N_{KB/B}r$
is rational, so the sign to the odd power $n$ is 1. Thus $r\in K$.
The symmetric product proves the converse. $\square$

### 1.1. A list depending only on the input

Suppose $a$ is integral and the primitive integral binary form of the
helper has **at least three simple geometric reductions at each prime**
outside a finite set $S_0$. Define
$$
 E(K,S_0)=\{[e]: N_{K/\mathbb Q}e\ \text{square},\
                v_{\mathfrak p}(e)\equiv0\bmod2
                \text{ away from } S_0\}.
$$
Then $[e]$ in (3) belongs to this finite group. For nonintegral $a$ add
the rational primes below its poles. For all $a_i>b_j$ take only
totally positive classes by (3).

Indeed fix a rational prime $p$ outside the exceptions. Compare any
two primes $v,v'$ of $K$ over it, choosing embeddings in a common
local algebraic closure. Take **one** simple reduction of a column
different from both input residues. Its lift $b_j$ is unramified
over $\mathbb Q_p$ by Hensel, also in the reciprocal chart. The two
composita with this one column are unramified over the respective
input completions. Use $l=a-b_j$ for an integral column and
$l=1-a/b_j$ at infinity, adjusting its norm accordingly. This changes
$d_j$ only by a square, since rescaling the form by $q$ multiplies
$d_j$ by $q^{1-n}$. The two evaluations of $l$ are units. Thus
$$
 v(e)\equiv e_v t,\qquad v'(e)\equiv e_{v'}t\pmod2,
 \quad t=v_p(N_{KB/B}l)\in\mathbb Z,
$$
where $e_v$ is the ramification index, and $v,v'$ are integer
normalized. The norm uses *all* input rows and is in the unramified
column field. Choose as reference one $v$ with odd $e_v$, which
exists since $n$ is odd. Even if the column changes between comparisons,
$t\bmod2$ is fixed by the reference. Taking the rational norm now gives
$0\equiv \sum f_v v(e)\equiv nt\bmod2$, so all parities vanish.
No hypothesis on the index of $a$ or on the ramification of $K$ is
needed.

The group before the norm test is obtained from units of the localized
integer ring modulo squares and the 2-torsion of its ideal class group.
Indeed take the ideal with half the valuations, and conversely take
generators of squares of ideal representatives. These are finite
computations. For $S_0=\varnothing$ the norm kernel has dimension
$n-1+\dim_{\mathbb F_2}\mathrm{Cl}(K)[2]$ by the unit theorem and the
scalar splitting of the norm. At 2 even valuation alone need not mean
unramified.

**Adjacent helpers.** In the [adjacent family](Audit-Sine-Settings.md#L1)
of §5 there, $c=B_0/A_0$, $A_0$ a power of a prime dividing $2m-1$,
$0<B_0<A_0$ odd and prime to $m A_0$, divisible by every other
prime divisor of $2m-1$. Take $S_0=\varnothing$ simultaneously for
every $m$ here. In fact the binary reductions have at worst one double
point. At 2 the pullback by $X=z+z^{-1}$ is
$(z+1)(z^{2m-1}+1)$ with its double point simple downstairs. At odd
primes dividing $A_0 B_0$ one gets a separable $C_m$ or $C_{m-1}$
with a simple infinity in the latter case. At the remaining primes
$M=2m-1$ and $c$ are units. For $c=\pm1$ in residue, factor the
pullback $(z+c)(z^M+c)$. Otherwise for $P=z^M(z+c)+cz+1$ use
$$
 z(z+c)P'-(M(z+c)+z)P=-z\{McX+M+1+(M-1)c^2\}.
$$
Roots avoid $0,\pm1,-c$, and at a multiple root the right side has
a simple zero. This leaves at most one double point downstairs.
For arbitrary rational $c$, fixed $m$, put primes dividing
$2m(m-1)(2m-1)$ in $S_0$ and the same proof works elsewhere.

### 1.2. Endpoint and implementation

One can simply factor $T^2-d_1/e$ over the degree-$nm$ algebra for
each class on the list. This is a field under the disjointness
hypothesis. The coefficient of $T^0$ of a monic linear factor gives
a choice of $w$ up to sign. No unknown real input root is a setting.
Work in presented number fields and express $w$ in the product
power basis. For a disjoint $S_m$ helper this replaces testing a
square in degree $n\binom m2$ by finitely many tests in degree $nm$.
There is no running-time comparison.

For (1) with $|c|<1$, the signs at $\theta=j\pi/m$ alternate in
$2\cos(m\theta)+2c\cos((m-1)\theta)$. Degree $m$ gives one simple
root per interval. Both [sine curves](../../Pptc/Defs.lean#L269)
and all readings are available. Assume $a_i>2$ for the direct
application. Over $B$ solve $\sum_j q_j/w_j=0$ by dimension $n<m$.
At each row $i$, division by $\sqrt{e_i}$ leaves
$$
             \sum_j \frac{\pm q_j\sqrt{L_j}}{\sqrt{X-b_j}}=0
             \quad\text{at }X=a_i.                             \tag{4}
$$
The scalar $\sqrt{e_i}$ is cancelled, never drawn. Signs can be tried
separately. Private branch points ensure a nonzero function for every
choice. Positive square roots of known coefficients are available by
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean#L39) [Lean].
Use the [whole-arc offsets](../../Pptc/Defs.lean#L438) as in
[Cosine Square Products §1](Wall-Cosine-Square-Products.md).
In particular the guard circle can enforce positive first velocity
until the last cancellation. If the preceding regular analytic arc
met the recovery circle non-isolatedly it would lie locally on it.
The final normal offset through the center would be constant there,
contradicting isolation of (4). This verifies the sign and isolation
steps without a simple-zero hypothesis. There is no sparse polynomial
endpoint being inferred from a trace count.

## 2. Solve for the cosine coefficient

**Theorem.** Prescribe $a$ with every $a_i>2$, the frequency $m>n$,
and a finite set of allowed denominator primes for $c$. There is
a terminating procedure to find **all** rational $|c|<1$ in this
localization for which (1) has disjoint $S_m$ closure and (2)
holds, and to give the pair and the drawing for each success.
In particular this decides the entire family of §1.1 at that
frequency, including every power of every eligible denominator
prime. The finite search can be very large.

Put
$$
 p_i=C_{m-1}(a_i),\qquad r_i=-C_m(a_i)/p_i.
$$
These $r_i$ are distinct. For $x>2$ the positive ratio $C_j/C_{j-1}$
starts at $x/2$ and the next one is $x$ minus its reciprocal, so
each is strictly increasing and $>1$.

If (3) holds, multiplying over the columns gives
$$
         p_i(c-r_i)=H_c(a_i)=D e_i^m u_i^2,\qquad
 D=\prod_j L_j\in\mathbb Q^\times,\quad u=N_{KF/K}w\in K^\times .
                                                                    \tag{5}
$$
Only this implication is used to propose $c$. Take three indices
$1,2,3$ and the field $T=\mathbb Q(a_1,a_2,a_3)$, of degree at most
$n(n-1)(n-2)$. No splitting field of an unknown helper is needed.
Take $S$ in $T$ including the infinite places, those over 2, the
allowed denominator primes, $S_0$, poles of the $a_i$, and all
places needed to make the $p_i$ and $r_i-r_j$ units and the $r_i$
integral. All are determined before $c$. Outside $S$ the three
$c-r_i$ are integral with **the same valuation parity** by (5)
and §1.1. At most one can be a nonunit, so all valuations are even.
This also handles odd $m$, for which the $e_i$ have not disappeared.

Enumerate the finitely many classes in $T^\times/T^{\times2}$
with even valuations off $S$ as in §1.1, without the norm test.
For each ordered triple $d_i$ of representatives work in
$T'=T(\sqrt{d_1},\sqrt{d_2},\sqrt{d_3})$. For a successful $c$ some
such field has $x_i^2=c-r_i$. All $x_i$ are integral off the places
$S'$ over $S$. Every $x_i\pm x_j$ is an $S'$-unit since its product
with the other sign is $r_j-r_i$. Consequently the following is an
ordinary two-term unit equation
$$
       t=\frac{x_1-x_2}{x_1-x_3},\qquad
       1-t=\frac{x_2-x_3}{x_1-x_3},\qquad
       t,1-t\in\mathcal O_{T',S'}^\times .                       \tag{6}
$$
It can be solved effectively by the bounds in
[Alvarado et al., §§3–4](https://arxiv.org/pdf/1903.00977).
Only effectiveness is required, without a guarantee of practical
lattice reduction.

**Inversion.** For each solution set $A=r_2-r_1$, $B'=r_3-r_1$,
$z=x_1-x_3$. Then $2x_1=tz+A/(tz)=z+B'/z$. Thus
$$
        Z=z^2=\frac{B'-A/t}{t-1},\qquad
        c=r_1+\frac{(Z+B')^2}{4Z}.                              \tag{7}
$$
Reject $Z=0$. There is no choice of a square root in this inverse.
Keep only rational $c$ of the specified shape and check the group,
disjointness and **(3)**. All the filters are decidable by number
field arithmetic. One can check disjointness for $S_n,S_m$ here
by comparing discriminant square classes since $m>n\ge5$.
A candidate from (7) alone need not even satisfy the three original
square equations in the specified twists. This completes the proof.

The construction treats the frequency as an outer choice. It gives
no bound on how many frequencies to try or on how far to change $a$.
For the next result we allow *all* rational coefficients and
frequencies together under a local hypothesis on the helper field.

## 3. A prescribed input can defeat every frequency

**Theorem.** For each $D\ge0$ and odd $n\ge12(2\cdot3^D-1)+1$
there are totally real $S_n$ inputs of odd squarefree field
discriminant, split at 2, with prescribed generators $a$ all of
whose conjugates exceed 2, with the following property.

Choose *afterwards* any $m>n$, any rational $c$ for which (1)
defines a degree-$m$ field with disjoint $S_m$ closure and
$$
                    v_3(\operatorname{disc}F)\le1,               \tag{8}
$$
and any rational projective transformations $U,V$ of the rows
and columns respectively. Represent $V^{-1}U$ by a primitive
3-integral matrix, meaning at least one entry is a unit. If the
valuation of its determinant is at most $D$, (2) fails for
$U(a_i),V(b_j)$. In particular **all** helpers of §1.1 fail for
these inputs, including after rescaling by 8. At $D=0$ this starts
at $n=13$. The transformations need only satisfy the relative
bound. No sign or real ordering is needed for the exclusion.

Here (8) concerns the *field*, not the polynomial. The theorem
also applies if the common quadratic subfield is shared when
the group over $K$ on the columns still gives all pairs. Indeed
only transport to all pairs and the identity in the corresponding
tensor algebras are used below. No claim about all generators of
any one field follows.

### 3.1. Twelve local labels

Write $U_j^*$ for the unramified extension of $\mathbb Q_3$ of
degree $j$ in a fixed algebraic closure. Use the following local
data for the input rows.

* Two $\mathbb Q_3$ points over each of $0,1,-1,\infty$ with
  different projective reductions modulo 9 in that residue.
* Two conjugate pairs in $U_2^*$ with four distinct nonrational
  reductions in $\mathbb F_9$.

This property is invariant under $\mathrm{PGL}_2(\mathbb Z_3)$.
For two columns let $Q$ be the product of linear forms vanishing
there, defined up to a common scalar over the unordered pair
field. For two rows $x,y$, (2) forces
$$
                         Q(x)/Q(y)\text{ square}                 \tag{9}
$$
in the compositum of the **two row completions and the unordered
pair completion**. Indeed evaluate the same identity twice. The
two norms in the denominator agree. Use primitive homogeneous
representatives locally, since rescaling a row changes this ratio
by a square. Moving both sets by the same projectivity has the
same invariance. It is important not to adjoin the individual
columns unnecessarily.

Suppose two unramified column labels have distinct projective
residues, one rational. Choose a row over the rational residue
with contact exactly one. The two choices modulo 9 ensure this.
A rational row with reduction different from both exists and has
contact zero with both. Their ratio in (9) has valuation one
even over the unramified field of the two ordered labels.
This already rules out the pair.

### 3.2. When does the rational residue test apply?

Condition (8) implies that all labels except possibly two are
unramified, with the exceptions conjugate in one ramified
quadratic factor. Indeed a ramified factor of ramification index
$e$ and residue degree $f$ costs at least $(e-1)f$ in the
discriminant. For the possible exceptions the reductions coincide
and are rational. Count roots in the primitive projective reduction
with multiplicity, so a residue of multiplicity $q$ accounts for
exactly $q$ geometric labels. This follows by reducing the product
of primitive linear factors.

If $v_3(c)<0$ the simple point at infinity and any unramified
finite label suffice. Otherwise consider $\bar c=0,1,-1$.

* For $\bar c=0$ write $m=3^s u$, $3\nmid u$. The reduction is
  $C_u^{3^s}$. For odd $u>1$, zero and another residue work
  since all multiplicities are odd. For $u=1$ every root
  reduces to zero. This is impossible under (8). In fact
  $v_3(H_c'(0))=s$ by the recurrence, whereas differentiating
  the product gives at least $m-2$ since at most two roots
  have valuation as small as $1/2$. Here $m\ge14$.
* For $\bar c=0$ and even $u$, assume $s>0$. Take a zero $x$ of
  $C_u$ in unramified constants with **nonrational** reduction.
  Such a zero exists since $C_u$ is separable modulo 3 and
  has no rational zero for even $u$ (evaluate at $0,\pm2$).
  Then $C_m(x)=0$, and $v_3(C_m'(x))=s$ by
  $C_m=C_{3^s}\circ C_u$. Also $C_{m-1}(x)$ is a unit by
  the recurrence. All $3^s$ labels reducing to $\bar x$ are
  unramified. Evaluating the product and its derivative gives
  $v_3(c)\ge3^s$ and $v_3(H_c'(x))\ge3^s-1>s$, impossible.
  The case $s=0$ with $m$ even is handled in §3.3.
* For $\bar c=\pm1$, reflect $X$ if necessary to take
  $\bar c=-1$. Write $2m-1=3^s u$, $3\nmid u$. The pullback
  in residue is $(z-1)(z^u-1)^{3^s}$. The point 2 has
  multiplicity $(3^s+1)/2$ downstairs, every other residue
  has multiplicity $3^s$. If $u=1$, all roots reduce to 2.
  The product gives $v_3(2(1+c))\ge m-1$. Then
  $H_c'(2)=m^2+c(m-1)^2$ has valuation $s$, contradicting
  the lower bound $m-2>s$ from the derivative of the product.
  If $u>1$, another residue supplies an unramified label.
  The only way 2 could lack one is $s=1$ with both exceptions
  over 2. In that case take $x=z+z^{-1}$ for a nontrivial
  $u$-th root of unity in unramified constants. At $x$,
  $H_{-1}$ vanishes with derivative of valuation one by the
  lift $(z-1)(z^{2m-1}-1)$ and the unit derivative of
  $z+z^{-1}$. Also $C_{m-1}(x)$ is a unit, since it agrees
  with $C_m(x)$ and consecutive terms cannot both vanish
  in residue. The three roots over $\bar x$ are unramified.
  Hence $v_3(1+c)\ge3$ and $v_3(H_c'(x))\ge2$, again
  impossible.

### 3.3. A pair invisible over the ordered field

It remains to take $\bar c=0$, $m$ even, $3\nmid m$. Put
$d=2^{v_2(m)}\ge2$. Since $m/d$ is odd, $C_d$ divides $C_m$.
All these roots are simple modulo 3. The roots of $C_d$ form
a single orbit of length $d$ over $\mathbb F_3$. In fact
they are $z+z^{-1}$ for primitive $4d$-th roots, and the
least $j>0$ with $3^j\equiv\pm1\bmod 4d$ is $d$. Odd $j$
are excluded modulo 8 and $v_2(3^{2^k}-1)=k+2$ for $k\ge1$
by successive squaring.

Choose one lifted root $b$ of $H_c$ in $U_d^*$ over this
orbit and pair it with $\mathrm{Frob}^{d/2}b$. The pair
has coefficients in $U_{d/2}^*$. Its two residues are
opposites since negation commutes with the full cycle on
the roots of $C_d$ and has no fixed point. Write $q$
for the reduction of their monic quadratic.

If $d=2$, $q=C_2$ and $q(0),q(1)$ have opposite quadratic
characters in $\mathbb F_3$. This contradicts (9). For
$d\ge4$ write $\mathbb F_9=\mathbb F_3[i]$, $i^2=-1$.
The coefficient norm of $q$ (product of its conjugate
polynomials) from $\mathbb F_{3^{d/2}}$ to $\mathbb F_9$ is
$$
                        C_{d/2}(X)\ \pm i .                     \tag{10}
$$
Indeed the union of the conjugate pairs under the square of
Frobenius is one orbit of length $d/2$ on the roots, and
$C_d=(C_{d/2}-i)(C_{d/2}+i)$ in characteristic three.

Among the two nonrational input pairs at least one has
residues of the form $\epsilon+i,\epsilon-i$ with
$\epsilon=\pm1$, since only the pair $\{i,-i\}$ is left
over. The map $X\mapsto X^2-2$ takes either such pair to
$\{1+i,1-i\}$, and preserves that set. Thus the values of
(10) are $1$ and $1\pm i$, with opposite quadratic characters
by norm to $\mathbb F_3$. Their ratio is nonsquare even
after interpreting (9) in $U_{d/2}^*$, since the norm of a
square is square. Both rows are already in this field.
Passing to $U_d^*$ first would erase the test.

### 3.4. Bounded relative changes and global realization

Write $G_0=\mathrm{PGL}_2(\mathbb Z_3)$. For each valuation
$j\ge1$ there are $4\cdot3^{j-1}$ left cosets $G_0 M$ of
primitive matrices of determinant valuation $j$, modulo scalars.
Their row lattices have cyclic quotient of order $3^j$ by
elementary divisors. Equivalently they are kernels of surjections
$\mathbb Z_3^2\to\mathbb Z/3^j$ up to units. This counts
$(3^{2j}-3^{2j-2})/(3^j-3^{j-1})$ choices. Including the unit
coset, the count through $D$ is $2\cdot3^D-1$.

Reserve a separate twelve slots for each representative $M$.
Use the inverse image of §3.1 under $M$ in these slots. Choose
distinct finite lifts in the indicated open sets. This requires
eight linear and two unramified quadratic local factors per
representative. Fill spare slots by linear factors. These
partitions at 3 together with splitting at 2 are allowed in
[Prescribed Frobenius §1](Wall-Prescribed-Frobenius.md)
[proof-audited, [audit](Audit-Cyclic-Torsion-Frobenius.md)].
In particular these field specifications still suffice for
the wall over any unbounded set of the indicated degrees.
For existence alone one may use its specialization argument
on the projective line. In any such field weak approximation
gives $a$ with these local labels and all real labels distinct
above 2. Hence it generates. It may have denominators at 3.
For $V^{-1}U$ in the coset $G_0 M$ the reserved block still
satisfies §3.1 in the column coordinate, proving the theorem.

**Escape.** An unbounded relative change at 3 can remove
this local obstruction. For any two fixed finite disjoint
lists with nonzero rows, scaling every column by a sufficiently
large power of 3 makes $1-3^k b_j/a_i$ a local square by
Hensel at every slot. In fact the normalized pair itself
is then a square in the local unordered algebra, by factoring
out the square $(a/N a)^2$ and using proximity to 1.
This explains why the theorem is about prescribed generators
and bounded relative changes. A new generator of the same
field or a nonlinear readout of the cosine roots is outside
its scope.
