# One sextic crossing gives elliptic 11-division

2026-12-26 UTC · Codex · beyond octics, full $P$

**Theorem [proof-review, exact].** Let $E$ be an elliptic curve over
$P$. One intersection of a sextic graph with a twelfth power, followed by
radicals, suffices for **all** of $E[11]$. For every $r\ge1$ the same
intersection suffices for $E[11^r]$ and for all $11^r$-division points
of any supplied point, allowing complex arithmetic on pairs of
constructible reals. In particular these points have coordinates in
$P(i)$ and all real coordinates are in $P$.

This answers the level-11 question in [H4 §2.3](../algebraic/H4.md)
and the generator question in [Level 11](Level11-modular.md) generically.
It works at **every** nonsingular real input, including the exceptional
moduli. §5 gives the precise extensions to other levels and to inverse
elliptic integrals. §§6–7 run the construction on a nonsolvable example
and prove exact degrees $60\cdot121^{r-1}$ on an infinite family.

The [offset preparation](Sextic-offset-inverse.md) leaves a field of
coefficients to construct. Here the graph coefficients are polynomials
over $\mathbb Q$ in the two input coefficients. We use the sparse
**Atkin** equation printed by [Morain, §4.3](https://arxiv.org/pdf/2303.00346#page=7).
The contribution here is its application to $P$, with an all-input
recovery argument that also works at collisions. The
[exact certificate](scripts/level11_sextic.py) checks the bridge to
torsion and the collision bound directly over $\mathbb Q$.

## 1. What to draw

Write $E:y^2=x^3+ax+b$ in short form, and set
\[
 A=-48a,\qquad B=864b,\qquad d=-16(4a^3+27b^2)
   =(A^3-B^2)/1728\ne0,\qquad j=A^3/d .
\]
Use the following monic polynomial, with the root sign reversed from
Morain's display in the $E_4,E_6$ variables.
\[
 U(T)=T^{12}+d\big(-990T^6+440AT^4+165BT^3+
                       22A^2T^2+ABT-11d\big).                 \tag{1}
\]
[Exact] The support at $ab\ne0$ is $12,6,4,3,2,1,0$.
The first five power sums and the seventh vanish by Newton's identities.
In particular the new generator also passes the four-odd-traces test
without a cubic change in any of the old generators.

Draw $y=T^{12}$ against the negative of the tail in (1). Since
$U(0)=-11d^2<0$, there is always a positive intersection. Take **any**
such root $u$. The intersection is isolated because $U$ is monic.
A rational crop separates it from the other intersections, even at a
multiple root. The negative roots are also available by using $U(-T)$.
These are the [graph, power and crop rules](../../Pptc/Defs.lean#L239)
[Lean constructors]. No period, nome, isogeny or torsion point is input.

**Why this coordinate.** Atkin uses the weight-two form
$f=\eta(\tau)^2\eta(11\tau)^2$. The sparseness has a structural
explanation. Its twelve weight-two translates, scaled to give
$11f(\tau)$ and $-f((\tau+b)/11)$ for $0\le b<11$, all vanish at the
cusp. Their elementary symmetric functions of index $k>0$ are therefore
level-one cusp forms of weight $2k$. There are none for $k=1,\ldots,5,7$.
For $6\le k\le11$ the first Fourier coefficient of the signed elementary
function is $(-1)^{k+1}(11/k)[q^{11}]f^k$, from the sum over the eleven
translations. The product starts at $-11q^2$. See
[the level-11 form](https://aimath.org/~aimath/WWN/rmtapplications/articles/html/8a/)
and [level-one dimensions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.html).
The script checks the low Fourier coefficients. The proof below can
instead start at (1) and uses no modular-form calculation.

## 2. An identity that connects the drawing to the curve

For each of the twelve lines $C$ in $E[11]\cong\mathbb F_{11}^2$,
take one representative of each nonzero pair $\{Q,-Q\}$ on that line.
Writing $x_Q=x(Q)$, define
\[
 a_C=a-10\sum(3x_Q^2+a),\qquad
 b_C=b-14\sum(5x_Q^3+3ax_Q+2b),\qquad
 D_C=-16(4a_C^3+27b_C^2).
\]
These are the short-form Vélu expressions for the normalized quotient.
Only their polynomial definitions and Galois equivariance are needed.

**Bridge [exact, proof-review].** With multiplicities,
\[
 \prod_C (Z-D_C)=\prod_{U(t)=0}(Z-t^{12}/d).                    \tag{2}
\]
In particular a drawn $u$ gives a nonempty set of lines defined as a
set over $\mathbb Q(a,b,u)$, by the test $D_C=u^{12}/d$.

Here are the degree bounds behind the [finite check](scripts/level11_sextic.py).
For $1\le k\le12$ the two power sums in (2) are polynomials in
$\mathbb Q[a,b]$ of weight $12k$ for weights
$(x,t,a,b)=(2,2,4,6)$.

* On the left each $x_Q$ is integral over $\mathbb Q[a,b]$ by the
  monic division polynomial $\psi_{11}/11$. The sum over lines is
  Galois invariant over $\mathbb Q(a,b)$. Integrality and normality
  give the polynomial assertion. Scaling gives the weight.
  The formula specializes on the entire smooth locus. For example
  locally the sixty roots of $\psi_{11}$ vary as distinct analytic
  branches, and multiplication by $1,\ldots,5$ never hits infinity.
* On the right the apparent denominator is $d^k$. In the Newton
  expansion of the power sum of index $12k$ each product of
  coefficients has at least $k$ factors, all divisible by $d$.
  The weight before division is $24k$.

Thus the only possible monomials are $a^{3(k-s)}b^{2s}$ for $0\le s\le k$.
Equality at $a=1$ and $b=0,1,\ldots,12$ proves every identity by
interpolation in $b^2$, including at $a=0$. Newton's identities give (2).

For reproducibility the check computes in $\mathbb Q[x]/(\psi_{11}/11)$.
The [division polynomial recurrences](https://math.mit.edu/classes/18.783/2015/LectureNotes6.pdf#page=9)
give $x(mQ)=x-\psi_{m-1}\psi_{m+1}/\psi_m^2$ for $2\le m\le5$.
This gives $D_C$ as a single element of that algebra. Its trace of
the $k$-th power counts each line five times. For a monic $g$ of
degree $n$, the trace of $h$ is $[x^{n-1}]\,(g'h\bmod g)$ by the
expansion of $g'/g$ at infinity, also for repeated roots. The script
compares with five times the corresponding trace in $\mathbb Q[T]/U$.
These checks do not require identifying the real subgroup.

## 3. No value hides more than three lines

**Collision bound [exact, proof-review].** Put
$H_j(Z)=\prod_C(Z-D_C/d)$. Every root has multiplicity at most three.

To check this, set $s_m=\sum_{U(t)=0}(t^{12}/d^2)^m$.
The weight calculation in §2 gives $s_m$ as a polynomial of degree
at most $m$ in $j$, since $A^3/d=j$ and $B^2/d=j-1728$.
The same Newton calculation works for every $m$.
Interpolate $s_0,\ldots,s_{22}$ at the 23 distinct $j$ values from
$a=1$, $b=0,\ldots,22$. By the squared Vandermonde determinant,
\[
 \operatorname{disc}_Z H_j=\det(s_{i+k})_{0\le i,k<12}.
\]
[Exact] The routine **collision_check** computes this polynomial by
fraction-free elimination. Its degree is 120. The orders at $0,1728$
are $8,6$. After dividing out these factors, the remainder $R$ has
$\deg\gcd(R,R')=53$ and $\gcd(R,R',R'')=1$. In particular every other
zero has order at most two.

A root of multiplicity $r$ forces the determinant to vanish to order
at least $r-1$. Indeed the specialized moment matrix is a sum of at
most $12-r+1$ rank-one matrices, and constant row operations make at
least $r-1$ rows vanish at the specialization. This gives $r\le3$
away from the two exceptional moduli. Directly at $j=0$ the polynomial
is the cube of a squarefree quartic, and at $1728$ it is the square of
a squarefree sextic, both checked by polynomial gcd. This proves the bound.

## 4. From one root to the full answer

**Small fibres [proof-review].** Work first over $F=\mathbb Q(a,b,u)$.
The Galois group of $F(E[11])/F$ is a subgroup of
$\mathrm{GL}_2(\mathbb F_{11})$. It permutes the $r$ lines with
$D_C=u^{12}/d$, where $1\le r\le3$. The permutation image is solvable.
Its kernel fixes a line and hence lies in an upper triangular group,
also solvable. Thus $E[11]$ is solvable by radicals over $F$.
This argument works for any prime with a Galois-stable nonempty set
of at most four lines. Three is the bound actually proved here.

The complex numbers with constructible components are a field closed
under taking **all** nonzero-index radicals
([ComplexNumbers](../../Pptc/Algebraic/Solvable/ComplexNumbers.lean),
[Roots](../../Pptc/Algebraic/Solvable/Roots.lean#L156) [Lean]).
The solvable-extension theorem in characteristic zero now gives
$E[11]\subset E(P(i))$. This use of radical closure works even for
transcendental $a,b$. It needs no assertion that solvable polynomials
over $P$ have coefficients in $\mathbb Q$.

**Reading a kernel explicitly.** In the sixty-dimensional algebra of §2
let $D(x)$ be the representative of $D_C$. Compute
\[
 g_0=\gcd(\psi_{11}/11,\ D(x)-u^{12}/d).
\]
Its degree is $5r$. For $r=1$ this is already the kernel quintic.
For $r=2,3$ form the five coefficients $v_k(x)$ of
$\prod_{m=1}^5(Z-x(mQ))$ in the algebra modulo $g_0$. For each $k$ take
the traces of $v_k^e$ for $e=1,\ldots,r$ and divide by five.
Newton's identities recover a polynomial of degree $r$ listing the
coefficient on each line. Enumerate the finitely many combinations of
these radical values. Keeping actual kernel polynomials can be done
by checking divisibility by $g_0$ and invariance under $Q\mapsto2Q$
on the five pairs, since 2 has order five modulo signs. The splitting
group of a kernel quintic over the field of that kernel is cyclic of
order dividing five, by the scalar action on its line.
No unrestricted degree-15 or degree-60 root operation is used.

**Field-level landing.** When the twelve $D_C$ are distinct, the unique
$t$ above $D_C$ is recovered by a linear gcd of $U(T)$ with
$T^{12}-dD_C$. Thus the $t$ and the line have the same field of definition.
If the twelve quotient $j$-invariants are distinct too, the same is true
of the ordinary modular root. Both distinctness conditions hold generically.
The first follows from §3. For the second, at the cusp the expansions
of $j(11\tau)$ and $j((\tau+b)/11)$ have distinct leading terms.
This gives a generator with $p_1=p_2=p_3=p_4=p_5=p_7=0$ in the original
degree-twelve field. The [older tests](Level11-modular.md) concerned
specific generators. The extension to collisions uses the small-fibre
argument, without asserting equality of specialized fields.

## 5. What this buys uniformly

The following consequences are [proof-review].

1. **Arbitrarily high division.** Over $F$ the reduction from
   $\mathrm{GL}_2(\mathbb Z/11^r)$ to $\mathrm{GL}_2(\mathbb F_{11})$
   has an $11$-group kernel by the filtration by congruence subgroups.
   Thus $F(E[11^r])/F$ is solvable. After adjoining this torsion and the
   input point $R$, Galois acts on the solutions of $[11^r]Q=R$ by
   translations, an abelian group. This proves the one-crossing claim
   for every $r$ and every $R\in E(P(i))$.
2. **Mixed levels.** For $p=3,5,7$, conjugation on $E[p]$ has a stable
   line because its square is one. Each coefficient of the corresponding
   kernel polynomial is real and has at most $p+1\le8$ conjugates over
   $P$. By [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean]
   these coefficients belong to $P$. The same triangular argument gives
   all of $E[p]$ over $P(i)$, and $E[2]$ is cubic. The prime-power
   and translation arguments therefore give every $[N]^{-1}R$ over
   $P(i)$ when $N$ has prime divisors only in $\{2,3,5,7,11\}$.
   The one-crossing-plus-radicals count is for pure powers of 11.
3. **Classical modular equations.** For any $j_0\in P$ choose a model
   by taking $A=B=j_0/(j_0-1728)$ if $j_0\ne0,1728$, and $(A,B)=(0,1)$
   or $(1,0)$ respectively at the exceptions. The quotient by each
   cyclic subgroup of order $N$ is defined over $P(i)$ since the
   subgroup is. By the [modular polynomial interpretation](https://math.mit.edu/classes/18.783/2013/LectureNotes21.pdf#page=8),
   **all** roots of $\Phi_N(j_0,Y)$ are in $P(i)$. Real ones are in $P$.
   Ordering the three finite two-torsion abscissas of each quotient and
   normalizing two to $0,1$ yields every Legendre parameter, using at
   most a cubic. In particular $c=\lambda(\tau)\in P$, $0<c<1$, with
   $\tau$ positive imaginary gives $\lambda(N\tau)\in P$ and likewise
   $\lambda(\tau/N)\in P$. Here $j_0=256(1-c+c^2)^3/(c^2(1-c)^2)$.
4. **Inverse values on the real arc.** Use parameter $c$ (modulus
   $\sqrt c$), and put
   \[
     I_c(s)=\int_0^s\frac{dt}{\sqrt{(1-t^2)(1-ct^2)}},\qquad K=I_c(1).
   \]
   For every $s\in[0,1]\cap P$ and every rational $m/N\in[0,1]$ as
   above, the unique $z$ with $I_c(z)=(m/N)I_c(s)$ is in $P$.
   Indeed $x=s^{-2}$, $y=-\sqrt{(1-s^2)(1-cs^2)}/s^3$ on
   $y^2=x(x-1)(x-c)$ give $dx/(2y)=dI_c$. The origin is at infinity
   when $s=0$. Integration of this invariant differential identifies
   addition with addition of parameters modulo periods. Thus the
   point for $z$ divides $[m]R_s$ by $N$, and $z=1/\sqrt{x}$ on
   the stated arc, with the origin handled separately. This includes
   $\operatorname{sn}(K/11\mid c)$ by [the inverse integral](https://dlmf.nist.gov/22.15#E11).
   The argument uses the arc to identify the target. It never needs
   a drawing of the inverse function.
5. **Polynomial families of unbounded degree.** For example write the
   rational function $x([N]Q)=A_N(x(Q))/B_N(x(Q))$ in lowest terms
   over $P$. For *any* $w\in P(i)$ every root of
   $A_N(X)-wB_N(X)$ lies in $P(i)$. Lift $w$ to the curve by a square
   root and apply point division to the two possible signs. This has
   degree $N^2$ by the degree of multiplication and the quotient by
   sign. It covers real roots with $w\in P$ even when the lift is nonreal.

All statements descend to $P_{\rm Alg}$ for algebraic inputs by
algebraicity. These are results over the full toolkit. There is no
claim for $M$, $M_8$, general degree twelve, unrestricted inverse
elliptic integrals, or real closedness.

## 6. End-to-end test at the modulus in H4

**Test.** Does this actually produce the previously missing value at
$c=3/10$ in [H4 §2.1](../algebraic/H4.md), and can radicals alone do it
over $\mathbb Q$? A reducible equation, solvable action, failure of the
quintic readout or a wrong real branch would defeat this demonstration.

[Exact] Translating $x$ by $(1+c)/3$ gives
$a=-79/300,\ b=-221/6750,\ d=441/625$. The [script](scripts/level11_sextic.py)
checks that $U$ is squarefree of factor degrees $12$ modulo 73 and 101,
and $1,11$ modulo 113 and 181. The twelve $D_C$ are distinct.

[Proof-review] Hence the Galois group on lines is transitive and
contains an 11-cycle. In particular it is doubly transitive. More
precisely it is $\mathrm{PGL}_2(11)$. An element of projective order
11 lifts, after raising to the tenth power to kill the scalar, to a
nonidentity unipotent on $E[11]$. Conjugating by an element moving its
fixed line gives another such element with different fixed line.
In the basis of these two lines the powers give both elementary
unipotent groups, generating $\mathrm{SL}_2(11)$. The projective
image also contains an odd permutation (the 12-cycle), so it is the
full projective group. The same argument makes the action transitive
on the sixty nonzero vectors modulo sign.

For a point $T$ of order 11 let $x_T$ now denote its **Legendre**
abscissa. Addition of $(1,0)$ sends $x_T$ to $1+(1-c)/(x_T-1)$.
Thus
\[
 \theta(T)=\frac{x_T-1}{x_T-c}
       =\frac{1}{x(T+(1,0))}.
\]
The target $\operatorname{sn}^2(K/11\mid c)$ occurs among these values
because its point multiplies by 11 to $(1,0)$. Its degree over
$\mathbb Q$ is **60** since $\theta$ is an invertible fractional
linear change and the action above is transitive. Its splitting group
has the nonsolvable action on lines as a quotient, so radicals alone
over $\mathbb Q$ cannot produce it.

[Exact] The function **legendre_quintic** constructs the five
coefficients of $\prod_{T\in(C-\{0\})/\pm}(Z-\theta(T))$ modulo $U$.
For any coefficient $v$ constant on each line it first computes
\[
 \frac{1}{5H'(Z)}
   \operatorname{Tr}_{\,\mathbb Q[x]/(\psi_{11}/11)}
       \left(v(x)\frac{H(Z)}{Z-D(x)}\right)\pmod{H(Z)},
 \qquad H(Z)=\prod_C(Z-D_C).
\]
This is Lagrange interpolation, using the five representatives per
line. The script checks the answer back in the full torsion algebra
before substituting $Z=u^{12}/d$. The direct substitution is for
rational Legendre inputs with distinct $D_C$. The routine
**legendre_fibres** also covers collisions as described below.

The unique $u$ in $(-2/100,-1/100)$ gives quintic signs $-,+$
at $24022/10^6,\ 24023/10^6$. The check uses rational bisection and
derivative bounds. Thus the crossing followed by this quintic gives
a real root between those endpoints. To identify it, any such root
$\theta$ has $x_T>1$ and gives a point on the real arc, up to sign.
Its integral $I_c(\sqrt{\theta})$ is an odd multiple of $K/11$ because
the real period on this component is $2K$. Moreover
$I_c(\sqrt{\theta})\le\sqrt{\theta}/(1-\theta)<0.17<3K/11$ since
$K\ge1$. So it is exactly $K/11$. A final positive square root gives
the requested Jacobi value.

### A real recipe including collisions

For **every** $0<c<1$ in $P$ the first Jacobi value needs at most one
degree-twelve crossing followed by real roots through degree six
[proof-review]. The line through the real $T$ above consists of real
points, so its $D_C$ and all five quintic coefficients are real.
Form the squarefree decomposition $H=\prod_r H_r^r$ over the input
field by gcd. If the desired $D_C$ is simple, the unique $u$ above it
is real by conjugation. Its kernel quintic is obtained by interpolation.
If $r\ge2$, then $\deg H_r\le6$ and $D_C$ is already available by a
real root through degree six.

For this second case restrict the sixty-dimensional algebra to the
factor $\gcd(\psi_{11}/11,H_r(D(x)))$. In the interpolation formula use
$H_r$ in place of $H$ and $v^e$ in place of $v$, $1\le e\le r$.
The result at $D_C$ is the sum of the $e$-th powers over the $r$
candidate lines. Newton gives the degree-$r$ equation for each of
the five coefficients. Enumerate real choices and solve the resulting
real quintics. Keep $0<\theta<1$ with $[11]Q=(1,0)$ at $x(Q)=1/\theta$,
using the Legendre group law. The least surviving $\theta$ is the
desired square by the real-period argument. All the equations on the
correct branch have real solutions. The one-intersection bound counts
the correct choice of isolated root in the existential drawing model.
One can identify its branch in advance by real root isolation over
the ordered coefficient field, or list all branches if cost is irrelevant.

[Exact] The script checks the coefficient equations in the entire
relevant torsion algebra. At $c=1/2$ the six labels each occur twice,
and it recovers five quadratic equations over a sextic. This tests
the case in which division by $H'$ in the original formula fails.

**Replay [exact].** From the repository root with python-flint installed,
run **python notes/beyond-octics/scripts/level11_sextic.py**. The two
interpolation checks establish polynomial identities. The last
specialization checks the actual branch and the need for a nonsolvable
step. Independent proof audit and Lean formalization remain open.

## 7. Exact degrees for an infinite family at every depth

**Theorem [proof-review, exact].** Take any rational $0<c<1$ reducing
to $3/10$ at both 73 and 113. This includes
$c=3/10+M/(1+kM)$ for $M=73\cdot113$ and integers $k\ge2$.
For every $r\ge1$, put $n=11^r$ and $s=\operatorname{sn}(K/n\mid c)$.
Then
\[
 [\mathbb Q(s):\mathbb Q]
 =[\mathbb Q(s^2):\mathbb Q]
 =60\cdot121^{r-1}.
\]
All these values are in $P_{\rm Alg}$. For each fixed $c$ the **same**
intersection in §1 works at every depth. None of the values is
solvable by radicals over $\mathbb Q$.

**Test and proof.** For the congruence argument it is important that
the line labels stay separate after reduction. A repeated value modulo
a test prime could defeat the argument based on that reduction.
[Exact] The script checks the squarefree factor patterns in §6 for
both $U$ and $H$, including the two redundant primes 101 and 181 at
the original modulus. The coefficients of $U$ and the traces defining
$H$ are regular at the two prescribed residue classes, with $d$ a
unit. Hence the two patterns persist and the mod-11 image contains
$\mathrm{SL}_2(\mathbb F_{11})$ as in §6.

Write $p=11$. The image on $E[p^r]$ acts transitively on primitive
vectors. Here is a direct induction, avoiding assumptions on the full
$p$-adic image. For $r\ge2$ take an image element $g$ reducing to
$I+e_{12}$. Then
\[
 g^p\equiv I+p e_{12}\pmod{p^2}.
\]
Indeed, writing $g=I+e_{12}+pB$, the perturbation divided by $p$ is
$\sum_{i=0}^{p-1}(I+i e_{12})B(I+(p-1-i)e_{12})$ modulo $p$.
The sums of $1,i,i^2$ vanish. The script checks the four matrix units
[exact]. Successive $p$-th powers give $I+p^k e_{12}$ modulo $p^{k+1}$
for $1\le k<r$. Conjugation by the mod-$p$ image and multiplication
therefore give $I+p^k A$ modulo $p^{k+1}$ for every traceless $A$.
Indeed the conjugates span both off-diagonal units and a nonzero
diagonal difference after subtraction. For every nonzero $v\bmod p$,
these $Av$ fill the plane, as is immediate for $v=(1,0)$ and hence
by transitivity. Thus every lift of a primitive vector to the next
level can be reached while fixing its reduction. This proves the
induction.

On the real identity component the point $Q$ for $s$ has parameter
$K/n$ modulo $2K$. Thus $T=Q-(1,0)$ has exact order $n$, since
$(1-n)/2$ is prime to 11. As in §6, $s^2=\theta(T)$.
The orbit of a primitive vector modulo sign has size
$(p^{2r}-p^{2r-2})/2$. Reduction to the mod-$p$ line gives a
Galois-equivariant surjection onto the nonsolvable action of §6.

Finally $s$ itself costs no degree over $s^2$. In the Legendre model
for odd $n$,
\[
 x([n]Q)=x(Q)R_n(x(Q))^2,\qquad
 R_n(X)=\frac1n
 \prod_{T\in(E[n]-\{0\})/\pm}
 \frac{X-x(T+(0,0))}{X-x(T)}\ \in\mathbb Q(X).
\]
The divisor follows from the fibres over $(0,0)$ and the origin.
The map $x$ has ramification index two at both, and multiplication
by $n$ is unramified. The nonzero pairs in the product are away from
the branch points. The multiplier $1/n^2$ in the squared formula
follows at infinity from the local parameter on which multiplication
starts with $n$. Evaluating at $x(Q)=s^{-2}$, $x([n]Q)=1$ yields
$s=\pm R_n(s^{-2})$. This proves both degree assertions.
