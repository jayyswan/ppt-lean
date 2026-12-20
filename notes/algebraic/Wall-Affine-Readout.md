# Drawing an affine structure on eight roots

2026-12-19 · Codex (GPT-6) · Front 4, full $P$. New arguments [proof-review].

**Result.** A quartic expression in the eight rows separates all
15 structures of a chosen orientation. In both residual families
at $n=9,10$ this entire prescription fails at the first possible
frequencies of the sine and cosine engines outside a finite set of
parameters. The main all-degree obstruction, independent of this
choice of generator, is in [Wall-Pair-Ramification](Wall-Pair-Ramification.md).

## 0. Relevance gate

Start at [Wall-Offset-Pair-Readout](Wall-Offset-Pair-Readout.md) §1.2.
The proposed construction is a real crossing for a generator of the
affine-structure field, with a septic and radical finish. Test the
whole class of readouts obtained by summing products on the fourteen
affine planes after a fractional linear change of the eight rows.
Does it always separate? Can the fractional linear freedom put its
polynomial into a power or two-frequency intersection? Failure of
separation kills this prescription. If the freedom collapses, one
test of the normalized invariant covers the whole class. A positive
match still needs the real domain and a legal construction of the dials.

For a second test use rows with vanishing initial traces. Test the
resolvent identity by its weights, including the alternating part.
If the surviving terms group into functions supplied by drawable curves
this gives a construction on that locus. A support mismatch excludes
only that direct prescription. No mere degree-15 root operation is used.

## 1. Plane products [proof-review]

For a structure $S$ put
$$
  h_S(x)=\sum_{A\text{ plane of }S}\prod_{i\in A}x_i-e_4(x)/5 .
$$
Every triple lies on exactly one plane. Each triple belongs to five
four-subsets, so the directional derivative along the constant vector
vanishes. Inversion multiplies this expression by $1/\prod_i x_i$
since planes come in complementary pairs. Thus a fractional linear
change with matrix $M$ and bottom row $(c,d)$ multiplies every $h_S$
by $\det(M)^4/\prod_i(cx_i+d)$. This follows by translations, scaling
and inversion, or as a polynomial identity after clearing denominators.
The raw plane sum changes only by a common affine transformation.

**Separation.** Suppose the eight distinct rows have group containing
$A_8$ over the coefficient field. In either orbit the labels are
all distinct. Indeed equality is an invariant equivalence relation.
An intermediate block system on 15 points would give a nontrivial
action of $A_8$ on three or five blocks, impossible by simplicity.
All 15 cannot agree, as follows.

Index 70 coordinates by four-subsets. The triple versus four-subset
containment matrix has rank 56. In each orbit the vectors of
coefficients of $5h_S$ sum to zero and have rank 14. They lie in
the kernel of that matrix by the triple count. The ranks follow
by the nonzero minors modulo 1801 in
[WALL_affine_readout.py](scripts/WALL_affine_readout.py) [exact],
with the opposite inequalities from the dimensions and the sum.
Thus agreement would give zero on this entire kernel by evaluation
at the rows. But
$$
    (x_1-x_2)(x_3-x_4)(x_5-x_6)(x_7-x_8)
$$
has coefficient vector in the kernel and is nonzero.

Consequently $R(T)=\prod_{S}(T-h_S)$ on one orbit has degree 15,
and its root field over the oriented base is exactly the one in
the [previous construction](Wall-Offset-Pair-Readout.md) §1.2.
The coefficients of $R$ and the septic decoder are obtainable
by the symmetric and Vandermonde parts there. No search for a
separating value of two auxiliary parameters is needed for this
label. The matching labels in the decoder may still be chosen as
in that construction. The only later root inputs have degrees
at most seven. The real-root theorem through eight is [Lean] in
[Pptc/Octic/Main.lean](../../Pptc/Octic/Main.lean).

## 2. Test at the first possible frequencies [proof-review]

Write $R$ for the monic degree-15 polynomial on one orbit of centered
labels. Try Engine S at $p=8$ with any $1\le q<8$ and one spare
linear factor after clearing Laurent powers. Also try the cosine
engine at $p=15$ and $16$. These are the first possible frequencies
when the readout is related to the indicated label by an arbitrary
fractional linear substitution. The question concerns both full
families of [Wall-Offset-Pairs](Wall-Offset-Pairs.md) at $n=9,10$,
including changes of variable **after** the plane sum. If the rank
test below holds generically, only finitely many parameters can
work even with unrestricted extra coefficients preserving the
label orbit. A permanent rank loss would instead require solving
the nonlinear conditions on the kernel.

Move the preimage $s$ of infinity to infinity by using $u=1/(x-s)$.
Put $g(u)=u^{15} R(s+1/u)$, or $g=R$ if $s=\infty$. The remaining
change to the engine coordinate is affine. At endpoint degree $D$
let $F=g(u)u^h$ for $0\le h\le D-15$. The desired polynomial must
be a linear combination of these $F$.

* For Engine S take $D=16$ and
  $Q(z)=z(z-8+q)(z-8)(z-8-q)(z-16)$. In the affine coordinate
  $a(u+b)$, apply $Q((u+b)\partial_u)$. It kills exactly the
  allowed powers. Take the six coefficient vectors of $b^i$ for
  each $F$ as separate columns, retaining rows $0,\ldots,15$.
* For the cosine case take $D=p$. The operator
  $D_v=(v^2-1)\partial_v^2+v\partial_v$ acts on $T_r(v)$ by $r^2$,
  by the cosine identity. In affine coordinates it becomes
  $D_0+bD_1+cD_2$, where $D_0=u^2\partial^2+u\partial$,
  $D_1=u\partial^2+\partial/2$ and $D_2=\partial^2$.
  Apply $(D_v-p^2)(D_v-q^2)$ and ignore the constant coefficient.
  Retain rows $1,\ldots,p-1$ of the six coefficient vectors of
  $1,b,c,b^2,bc,c^2$ for each $F$.

The resulting matrix must lose column rank. A certificate that its
maximal minors have no common projective root as $s$ varies will
rule out the drawing. At finite $s$ entry degrees can be controlled
using $[u^i]g=R^{(15-i)}(s)/(15-i)!$. The test at infinity and
the passage from a specialization to the two families require care.

### 2.1 Certificates and conclusion

**Theorem 1 [proof-review].** In both indicated families, for all
but finitely many $a$, neither orbit polynomial on the eight rows,
up to any projective change of variable, divides a nonzero binary
form of degree 16 with Engine S support
$\{0,8-q,8,8+q,16\}$, or one of degree $p=15,16$ of the form
$A T_p+B T_q+C$ after homogenization. This includes a vanishing
coefficient and permits a factor at infinity. On the inputs with
group $A_8$ still acting over the coefficients, even a single
chosen label satisfying the proposed equation would imply the
divisibility. All claims here allow changes over the algebraic
closure when testing the configuration of all 15 points.

*Proof.* The necessary rank loss above is closed on the projective
line of possible poles. To see this, use the other chart
$v=x/(1-tx)$ with $t=1/s$, giving the polynomial
$(1+tv)^{15}R(v/(1+tv))$. At $t=0$ this is $R(v)$.
On the overlap the coordinates are related by
$v=-s^2(u+1/s)$, and the degree-15 forms agree up to a unit.
The columns span the images of **all** multiples of degree allowed
by the spare factor, under the **linear span** of the displayed
operators. Affine changes preserve these spaces. For the first
operator this reparametrizes the center $b$ affinely. For the
second, the monic quadratic $u^2+bu+c$ transforms to another monic
quadratic by affine substitution and rescaling, with an invertible
affine change of $(b,c)$. The output omits only an identically
zero leading term and, for cosine, works modulo constants.
Thus rank is intrinsic on the overlap. This also works over fields
of characteristic greater than 16. By properness of the projective
line, having some deficient pole is closed in the input coefficients.
In particular nondeficiency everywhere in a good reduction implies
nondeficiency in characteristic zero. Equivalently a proposed pole
over a number field can be reduced in one of the two charts.

On the connected geometric cover ordering all $n$ roots, remove
the first $k=n-8$ roots. Use the even affine orbit on the rest.
This covers all choices, including the opposite orbit, since
the original geometric group is $S_n$ by
[Wall-Offset-Pairs](Wall-Offset-Pairs.md) §2.1. It suffices to
certify one point on the ordered cover outside the closed condition.
For each prime $p_0=1801,2161$ use $a=p_0$, reducing to $a=0$.
The roots of $T_n(iX)$ are distinct and split modulo $p_0$.
For a primitive $4n$-th root $\zeta$, use
$(\zeta^j+\zeta^{-j})/(2i)$ in increasing odd order
$j=1,3,\ldots,2n-1$, with $i=\zeta^n$.
The ordered point lifts by simple-root Hensel lifting. The
certificate checks separation modulo $p_0^5$ at the lift. It does
**not** assume that the reduced label polynomial is squarefree
at $a=0$. Multiple labels in the reduction are permitted in the
matrix test, which uses polynomial divisibility with multiplicity.

Here is the complete elimination recipe [exact mod p] in
[WALL_affine_readout.py](scripts/WALL_affine_readout.py).

1. At infinity check full column rank on $R$. At finite $s$ every
   column has a shift $i$ such that its entry in row $k$ is a scalar
   times $[u^{k+i}]g$, of degree at most $k+i$ in $s$ or identically
   zero. The shift is the differential operator's drop in the power
   of $u$, minus $h$.
2. Choose rows giving nonzero maximal minors at $s=0$. Reconstruct
   each minor by exact forward differences from $0$ through the sum
   of its row indices and column shifts, a determinant degree bound.
   Check its value also at $-1$ by a separate integer determinant.
3. Take polynomial gcds until reaching one. This excludes poles over
   the **algebraic closure** of the residue field. There are $7+14+15$
   frequency choices per input. All pass at both primes. Controls
   with genuine engine polynomials translated by three give explicit
   nonzero kernels for all 36. No irreducibility inference is made
   from factoring a polynomial modulo a prime. Irreducibility on
   the stated oriented inputs is the characteristic-zero separation
   argument of §1.

Each proper closed exceptional subset on the ordered root curve
is finite. The same is true of its image on the parameter line.
This proves Theorem 1. $\square$

For the centered label the generic nonzero degrees in the two
families are $0,1,\ldots,13,15$ [exact] by the same reductions
and the mean-zero identity. The toolkit endpoints are the sine
graphs and the cosine-only specialization in
[Pptc/Defs.lean](../../Pptc/Defs.lean) and the
[engine list](ledger/FRONTS/engines-and-ppt-primitives.md) §1.
The cosine readout requires a real root in $[-1,1]$. The failure
above occurs already before imposing any real-domain test.

## 3. An explicit sparse-input resolvent [proof-review]

For the independent trial $X^8+16aX+1$ put $v=16\cdot7^3 a^4$,
$w^2=1-7v^2$. The two signs of $w$ give the two polynomials for
the labels **divided by two**. They are
$$
\begin{aligned}
U(x)&=x(x^{14}-42x^{12}+679x^{10}-5432x^8+22575x^6
          -45458x^4+31017x^2+9204),\\
V(x)&=x^8-14x^6+60x^4-58x^2-5,\\
W(x)&=15x^8-238x^6+1176x^4-1834x^2-63,\\
R_*(x)&=U(x)+784vV(x)-46592v^2 x-16w(W(x)+1568v x).
\end{aligned}
$$
The generic support is $0,1,\ldots,9,11,13,15$. In the monic
no-real-root trinomial $X^8+A X+B$ one has $B>0$ and scaling
by $B^{1/8}$ gives this normalization.

To prove the identity, before setting the constant coefficient to
one the coefficient of degree $15-j$ has weight $4j$ in the rows.
Its symmetric part involves only weights seven and eight, so the
power of $a$ is divisible by four and at most eight. Its alternating
part has a Vandermonde of weight 28, leaving a symmetric factor
with powers of $a$ at most four, again divisible by four. The
discriminant is $8^8-7^7(16a)^8=8^8(1-7v^2)$ by the derivative
resultant. Hence the **two** expansions through $a^8$ determine
everything by taking their sum and difference.

The script works in $\mathbb Z[z,a]/(z^8+1,a^9)$, starting with
the eight odd powers of $z$. It checks the root equations and
multiplies the two orbit polynomials there [exact]. It also applies
§2 at $(v,w)=(4/29,-27/29)$, checking squarefreeness and the same
36 rank certificates at both primes [exact mod p]. Since the conic
is irreducible, this excludes the same direct shapes outside a
finite set of normalized parameters of the trinomial as well.
This is a test of the proposed simplification by vanishing initial
traces. There is no assertion that an arbitrary octic can be
reduced to such a trinomial.

**Scope.** General sine frequencies $p\ge9$, cosine frequencies
$p\ge17$, changes on the rows of degree greater than one and
arbitrary generators of the affine field are not excluded by
Theorem 1. A real pair input on a different cover could also evade
this test. The actual construction remains open.

## 4. Producing the two input polynomials [proof-review]

**Construction test.** For rational input of degree eight through ten,
can one give the exact degree-15 coefficients using only base arithmetic
after marking the known roots and taking the discriminant square root?
Computing them on supplied split data alone would leave this step
unimplemented. Test a trace calculation on all the markings, checking
integrality before recovering the coefficients. A repeated marking
code, a failed enclosure or a nonintegral trace would block this
algorithm. Compare with independently supplied roots for the decoder
check only, and with the trinomial identity of §3.

Scale the variable to make the roots $x_i$ integral, using a common
positive denominator of the monic coefficients. Mark a subset $I$
of size $j=n-8$. Write $z_I=\sum_{i\in I}x_i$, $N=\binom nj$,
$Q(Z)=\prod_I(Z-z_I)$. The test requires distinct $z_I$, automatic
in the symmetric cases by the pair-sum argument in the previous
paper. The empty mark uses $Q=Z$. Write $P_\pm$ for the two orbit
polynomials on the integral labels $5h_S$ of the remaining rows,
$\Delta$ for their eight-row Vandermonde in the ordering used to
define the orbits. Use the following symmetric integral data $A_I$,
coefficient by coefficient,
$$
   U=P_++P_-,\quad V=\Delta(P_+-P_-),\qquad D=\Delta^2.
$$
An odd reordering changes both signs in $V$. For $0\le k<N$ the
traces $t_k=\sum_I z_I^k A_I$ are ordinary rational integers by
symmetry and integrality. The numerator $H_A(Z)=\sum_I A_I
Q(Z)/(Z-z_I)$ is the polynomial part of
$Q(Z)\sum_{k=0}^{N-1}t_k/Z^{k+1}$. Compute $Q$ itself by Newton's
identities on the marking power sums. At the known real marking $z$
each $A$ is now $H_A(z)/Q'(z)$. Return
$$
           \frac12\left(U\ \pm\ V/\sqrt D\right).              \tag{3}
$$
Here $D>0$ for four conjugate pairs, and both polynomials are real.
The known marking is obtained from the drawn roots, without a new
root operation on $Q$. One should divide a root of (3) by five
when using the unscaled plane label on these integral rows.

**Certification [interval][exact].** The implementation
[WALL_affine_resolvent.py](scripts/WALL_affine_resolvent.py)
computes only the rational integer constants by root enclosures.
It never takes approximate values as drawing inputs. For each
proposed Gaussian dyadic center $c$ with denominator $K=2^b$,
check $f'(c)\ne0$ and $n|f(c)|\le(32/K)|f'(c)|$ by integer
arithmetic on the integral monic polynomial. The logarithmic
derivative $\sum(c-x_i)^{-1}$ puts a root within Euclidean distance
$32/K$, including the immediate case $f(c)=0$. Use radius $64/K$
in the complex one-norm. The $n$ centers must be more than
$128/K$ apart, so the enclosures contain all the roots exactly once.

On multiplying two balls with numerator centers $A,B$ and
numerator radii $e,f$, the new radius in numerator units before
rounding is at most $(|A|_1 f+|B|_1 e+ef)/K$. Floor the two
center components and round this error down plus three. Addition
and multiplication by integers are exact on centers. Only accept
a trace enclosure of radius strictly less than $1/2$ containing
an integer. Thus the use of floating point to propose the centers
has no bearing on correctness of a returned polynomial. Failure
to find accurate centers is possible, and the routine has a finite
retry limit. This is an implementation for rational input only.

Run with Python 3.12 and SymPy 1.12 from the repository root using
the script path. In the script directory, the callable interface is

~~~python
from WALL_affine_resolvent import X, prepare
data = prepare(X**8 + X + 1)
plus, minus = data.polynomials()
~~~

For degree nine use the known real root as the single argument of
the last call. For ten supply both. Exact symbolic placeholders
are allowed. The input polynomial must be separable with distinct
marking sums. The construction assumes the marked roots are correct.

The two polynomials agree with direct Gaussian integer products
at each marking size and with §3 at $a=1/16$. On the two actual
polynomial shapes of [Wall-Pair-Ramification](Wall-Pair-Ramification.md)
§1 at $a=32$, the respective 297 and 1485 coefficient traces
are certified. Both outputs have support $0,\ldots,13,15$ at
**every** marking. This last check uses a nonzero resultant modulo
1000003 of $Q$ with $H_D H_{U_j}^2-Q'H_{V_j}^2$ for each present
coefficient, as well as nonvanishing of $Q'H_D$. These inputs
check identities only. No Galois group or new drawing is inferred
for either instance.
