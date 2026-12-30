# A power curve can have a length beyond every fixed genus

2026-12-26–27 UTC · Codex · full $P$ · [proof-review]

**The simplest example is the ordinary graph $y=x^6$.** Its length
from 0 to 1 cannot be an algebraic linear combination of algebraic
numbers and elliptic integrals with algebraic data, even allowing all
three kinds. Its least genus in this linear sense is two.

* **§0.** On $y=x^{p+1}$ for **any odd prime** $p$, every nontrivial
  subarc with nonnegative algebraic abscissae has least genus exactly
  $(p-1)/2$. Infinitely many explicit rational crops on this **same
  graph** give independent lengths modulo all lower genera.
* **§§1–2.** Four finite arc lengths give a rational-degree Legendre
  function and its derivative on $(-1,1)$. Varying the exponent
  supplies full period matrices of a family in every genus.
* **§§3–4.** A shear gives a second family without complex
  multiplication. For every prime $p\ge11$ use the following curve
  from $x=0$ to $1$.
\[
 \left(\frac{\sqrt{35}}6 x,\ \frac{x}{6}+\frac{x^{2p+1}}{2p+1}\right).
\]
Its length lies in $P$ and **cannot be an algebraic linear combination
of algebraic numbers and integrals on curves of genus below $(p-1)/2$**
with algebraic data. The comparison allows meromorphic differentials,
open paths and periods. The full result in §3 gives $4(p-1)$ independent
lengths. In fact **every nontrivial subarc with algebraic endpoints**
of this stroke has least genus exactly $(p-1)/2$ in this linear
sense (§4). For endpoints to be supplied directly to PowerPoint
their parameters should also belong to $P$, as all rational ones do.
This is a linear separation. Products, general construction
towers and algebraic independence are outside its scope.

[Power inversion](POWER-INVERSION.md) gives the converse measurement
problem. Its Legendre derivative test classifies algebraic lengths on
affine rational power curves. It also gives a degree-920 box width.

## The tests

For the unmodified graph, look for a change to a simple quotient
with a nonzero holomorphic integral. A stabilizer of the holomorphic
characters, a vanishing integral, or torsion in the explicit sequence
would obstruct the corresponding arguments. Test the quotient identity
at the sextic as well as symbolically for all exponents.

Use the rational power curve twice with the same shear and two
different exponents. The measured differential has a square root in
the numerator. Integration by parts should put it in the denominator.
Test for a zero determinant, a missing endpoint at infinity and a loss
of a period under the passage to real lengths.

The stronger test concerns **individual lengths**. A big genus in the
equation of a speed does not suffice. Its Jacobian could split or the
chosen path could be invisible on a large simple factor. Try the two
opposite shears on the two rays of a cyclic cover. A larger than expected
endomorphism algebra, dependent projected logarithms, or an exact
linear combination of the speed differentials would defeat this
argument. Success should give a linear lower bound against *all*
lower genera, for arbitrarily large genus. This is a question about
the length constructor in [Defs](../../Pptc/Defs.lean), independent of
the open real-closedness question.

## 0. One ordinary power graph [proof-review]

For precision let $V_{<g}$ be the $\overline{\mathbb Q}$-linear span
of algebraic numbers and integrals of meromorphic differentials on
smooth projective curves of genus less than $g$. Curves,
differentials and endpoints must be defined over $\overline{\mathbb Q}$.
Paths avoid the poles. This allows all periods and logarithms of
nonzero algebraic numbers. Put $V_{\le g}=V_{<g+1}$. Least genus $g$
means membership in $V_{\le g}$ and nonmembership in $V_{<g}$.

**Theorem A.** Let $p$ be any odd prime, $d=p+1$, $g=(p-1)/2$.
For algebraic $0\le a<b$, the length $\ell_p(a,b)$ of $y=x^d$
between these abscissae has least genus $g$. Whenever $a,b$ also
belong to $P$ the length belongs to $P$, in particular for every
rational crop. For $p=5$ even the degree-six graph rule suffices.
For all $p$ use `power_law` with coefficient 1 and `arc_length` on
the injective polynomial tracing between $(a,a^d)$ and $(b,b^d)$.

**The substitution.** Set $w(x)=\sqrt{1+d^2 x^{2p}}$. Then
\[
 d\,\ell_p(a,b)=[xw(x)]_a^b+p\int_a^b\frac{dx}{w(x)},\qquad
 \int_a^b\frac{dx}{w(x)}
 =\frac12\int_{b^{-2}}^{a^{-2}}\frac{X^{g-1}\,dX}{Y},
 \qquad Y^2=X^p+d^2 .                                           \tag{A}
\]
The first equality follows from $(xw)'=d w-p/w$.
In the second use $X=x^{-2},Y=w/x^p$ on the positive sheet.
When $a=0$ the upper endpoint is the single point at infinity on
the smooth completion $C_0$. The differential is holomorphic, also
there, and the real integral is strictly positive. The curve has
genus $g$. For the sextic, for example,
\[
 \ell_5(0,1)=\frac{\sqrt{37}}6+
 \frac5{12}\int_1^\infty \frac{X\,dX}{\sqrt{X^5+36}} .
\]
The identity proves the upper bound. Only the finite graph is drawn.

**Why the genus cannot drop.** The simplicity input is classical
for this cyclotomic family (see also
[Emory and Goodson](https://www.sciencedirect.com/science/article/pii/S0021869322000059)).
Here is a short proof. Rotation $X\mapsto\zeta_p X$ gives
$K=\mathbb Q(\zeta_p)$ in $\operatorname{End}^0(J_0)$ for
$J_0=\operatorname{Jac}(C_0)$. On holomorphic forms
$X^{i-1}dX/Y$ the characters are $i=1,\ldots,g$. On their
conjugates the characters are $-i$, exhausting the remaining
nonzero classes modulo $p$. Thus $H^1(J_0,\mathbb Q)$ is a
one-dimensional $K$-space. Every rational endomorphism of this
vector space is a sum of maps $x\mapsto b_\sigma\sigma(x)$ for
$b_\sigma\in K$ and $\sigma\in\operatorname{Gal}(K/\mathbb Q)$
by independence of automorphisms and dimension. After extending
to $\mathbb C$ these are weighted permutations of the embedding
coordinates. Distinct permutations have disjoint matrix supports,
and a nonzero coefficient has no zero conjugates. Therefore a map
preserving the Hodge decomposition can involve only multipliers
preserving the set $\{1,\ldots,g\}\bmod p$. Such a multiplier fixes
its sum $g(g+1)/2\not\equiv0\bmod p$, hence is 1. Endomorphisms
of the Jacobian act faithfully and respect this decomposition.
It follows that its full geometric endomorphism algebra is $K$.
In particular $J_0$ is absolutely simple, since a proper factor
would give an idempotent up to isogeny.

**From simplicity to a statement about a number.** The analytic
subgroup argument is given with sources and the extra second-kind
step in §3.3. Here only the following holomorphic case is needed.
On a simple Jacobian $J_0$ of dimension $g$, the logarithm $u$
of an algebraic divisor class given by integration on a path has
the property that **if $u\ne0$, no nonzero algebraic linear form
on the Lie algebra takes a value in $V_{<g}$ at $u$**.
Indeed represent any finite set of comparison terms as logarithm
coordinates on a product $B$ of generalized Jacobians and additive
groups. The analytic subgroup theorem gives a connected subgroup
of $J_0\times B$ containing the tuple in its Lie algebra and
annihilated there by the supposed relation. Its projection onto
$J_0$ is nonzero, hence surjective. It contains $J_0\times0$ since
no abelian subquotient of $B$ has a simple factor of dimension $g$.
The relation must therefore vanish on the whole first Lie algebra.
In (A) positivity gives $u\ne0$. This proves Theorem A.

### 0.1. Infinitely many independent cuts of the same stroke

Here is an explicit sequence. Start with $m_1=6p$ and put
\[
 N_k=d m_k,\qquad h_k=N_k^p/d,\qquad
 B_k=1+h_k^2,\qquad m_{k+1}=m_k B_k .
\]
Then **all $\ell_p(0,1/N_k)$ are independent over
$\overline{\mathbb Q}$ modulo $V_{<g}$**. They tend to zero.
Taking consecutive differences gives the same independence for
arcs with disjoint interiors.

Indeed the finite endpoint in (A) is
$Q_k=(N_k^2,d\sqrt{B_k})$ on $C_0$. The $B_k$ are pairwise coprime
because $h_k=d^{p-1}m_k^p$. Each lies strictly between consecutive
squares and is prime to $6pd$. Take a prime $q$ occurring to odd
order in $B_k$. At $q$ the curve has good reduction, and $Q_k$
and its hyperelliptic conjugate reduce to the same smooth point.
Thus $2[Q_k-\infty]$ is a nonzero point in the kernel of reduction
over a ramified quadratic extension. The elementary formal group
check in §3.2 shows it is nontorsion.

Inertia at $q$ flips $\sqrt{B_k}$, fixes all other square roots
and fixes $K$, over which all endomorphisms are defined up to
isogeny by the rotation calculation. In any endomorphism relation
modulo torsion among the $[Q_k-\infty]$, subtract the flipped
relation after clearing denominators. The coefficient at $k$ must
vanish because a nonzero endomorphism is an isogeny. This proves
independence over $K$ modulo torsion. For any finite tuple the
analytic subgroup now projects onto the entire product of the
$J_0$ factors, since otherwise a nonzero row of endomorphisms would
kill the tuple. The same comparison argument proves independence
of the indicated lengths by (A).

## 1. Four finite lengths for a Legendre function and its derivative

Write $Q_c(t)=1+2ct+t^2$, where $c\in P$ and $-1<c<1$. For a
positive rational $r$ and $b>0$ in $P$ put
\[
 L_r(c;b)=\int_0^b t^{r-1}\sqrt{Q_c(t)}\,dt,\qquad
 I_r(c;b)=\int_0^b \frac{t^{r-1}}{\sqrt{Q_c(t)}}\,dt .
\]
Omit $b$ when it is 1. The graph
\[
 x\longmapsto \left(\sqrt{1-c^2}\,x,\,
                     cx+\frac r{r+1}x^{1+1/r}\right),
 \qquad 0\le x\le b^r                                      \tag{1}
\]
has length $r L_r(c;b)$ by $x=t^r$. Use `power_law` with
coefficient 1 and the [affine map theorem](../../Pptc/Geometry/Transforms.lean#L446)
[Lean]. Positive rational powers of positive inputs are available by
the same power rule. The origin belongs to the power curve. Extend
the nonlinear term by zero on the negative side to witness
differentiability there. The horizontal component is strictly
increasing and the speed is continuous. Both endpoints have
coordinates in $P$, so `arc_length` applies.

Suppress $c,b$ and set $D_r=b^r\sqrt{Q_c(b)}$. Differentiating
$t^r\sqrt{Q_c(t)}$ and expanding $Q_c$ give
\[
 A_r=(r+1)L_r-D_r=I_r+cI_{r+1},\qquad
 B_r=D_r-rL_r=cI_{r+1}+I_{r+2}.
\]
Consequently **two lengths** give both moments,
\[
 I_{r+1}=\frac{A_{r+1}-cB_r}{1-c^2},\qquad I_r=A_r-cI_{r+1}.       \tag{2}
\]
The same data give the derivative with respect to $c$,
\[
 (1-c^2)\partial_c I_r
 =r(I_{r+1}+cI_r)-\frac{b^r(b+c)}{\sqrt{Q_c(b)}}.                  \tag{3}
\]
Indeed differentiate $t^r(t+c)/\sqrt{Q_c(t)}$ in $t$ and integrate.
These are identities used to compute the numbers. No derivative
operation on a drawing is needed.

For $0<r<1$ rational let
\[
 M_r(c)=\int_0^\infty \frac{t^{r-1}}{\sqrt{Q_c(t)}}\,dt
       =I_r(c)+I_{1-r}(c)
       =\frac{\pi}{\sin\pi r}\,\mathsf P_{-r}(c).                  \tag{4}
\]
Reciprocation on the second half proves the first equality with
finite integrals. To see the last, write $h=(1-c)/2$ and expand
$(1-4ht/(1+t)^2)^{-1/2}/(1+t)$. The coefficient of $h^k$ after
integration is $\binom{2k}{k}B(r+k,1-r+k)$, giving exactly the
[Ferrers function](https://dlmf.nist.gov/14.3#E1)
$\,{}_2F_1(r,1-r;1;h)$ times the prefactor. All terms are nonnegative
and $0<h<1$. Differentiation under the integral is justified locally
by domination since $Q_c(t)$ is bounded below by a positive multiple
of $(1+t)^2$. Thus $M_r>0$ and $M'_r<0$.

**Conclusion [proof-review].** Four arcs, of indices $r,r+1,1-r,2-r$,
give $\mathsf P_{-r}(c)$ and its derivative. Repeating at $-c$ gives
a fundamental pair on $(-1,1)$ since the reflected solution has
positive derivative. The Legendre equation gives all higher
derivatives. The [degree recurrences](https://dlmf.nist.gov/14.10)
extend the first-kind result to every rational degree. For instance
$(\nu+1)\mathsf P_{\nu+1}=(\nu+1)c\mathsf P_\nu-
(1-c^2)\mathsf P'_\nu$ gives upward shifts, and
$\mathsf P_{-\nu-1}=\mathsf P_\nu$ gives reflection. Integer degrees
reduce to polynomials. This generalizes the sheared power observation
in [Generalizations §2](GENERALIZATIONS.md) on the stated real interval.

## 2. A full period matrix in every genus [proof-review]

Let $n=2g+1\ge3$, with no primality condition. Write
$D_n(z+z^{-1})=z^n+z^{-n}$, so $D_0=2,D_1=X$ and
$D_{i+1}=XD_i-D_{i-1}$. Take smooth projective completions of
\[
 C:\ y^2=D_n(X)+2c,\qquad
 Z:\ v^2=f(z)=zQ_c(z^n).
\]
They have genera $g$ and $n$. Indeed $Q_c$ has distinct nonzero
roots and neither is $1$ or $-1$. Their $n$th roots pair up by
reciprocal pairs, giving $n$ distinct roots on the $X$-line.
The double cover
\[
 \pi:Z\to C,\qquad X=z+1/z,\qquad y=v/z^{g+1}
\]
has involution $\tau(z,v)=(1/z,v/z^{n+1})$. On $Z$ write
$\eta_j=z^j\,dz/v$ for $0\le j<n$. For $0\le j<g$ put
$r_j=(j+1/2)/n$. Define $\omega_j$ on $C$ by
\[
 \pi^*\omega_j=\eta_j-\eta_{n-1-j}.
\]
In fact $\omega_j=-U_{g-1-j}(X/2)\,dX/y$, where
$U_m((z+1/z)/2)=(z^{m+1}-z^{-m-1})/(z-z^{-1})$. These give a
holomorphic basis by their distinct degrees. Define
$\dot\omega_j=-\omega_j/y^2$. The latter forms have at worst
double poles at the finite branch points, with zero residues by
the local parameter $y$. They are regular at infinity.

**The cycles.** For $0\le k<2n$ follow $z=e^{\pi i k/n}s$ from
$s=0$ to $\infty$ on the sheet
\[
 v=e^{\pi i k/(2n)}\sqrt{sQ_{(-1)^k c}(s^n)}
\]
and return on the opposite sheet. Both ends are branch points on
$Z$. The rays miss the other branch points because their $n$th
powers are real. Denote the resulting cycle projected to $C$ by
$\beta_k$. With $r=r_j$ and $a_{jk}=e^{\pi i k r}-(-1)^k e^{-\pi i k r}$,
substitution of $t=s^n$ gives
\[
 \begin{split}
 \int_{\beta_k}\omega_j&=\frac2n a_{jk}M_r((-1)^k c),\\
 \int_{\beta_k}\dot\omega_j&=\frac2n a_{jk}(-1)^k M'_r((-1)^k c).
 \end{split}                                                     \tag{5}
\]
Use $M_{1-r}=M_r$. The second line also follows by differentiating
the ray integrals at fixed $z$. Their ends stay fixed on the $z$-line
and the bound in §1 applies. All phases are roots of unity or
differences of them. Real and imaginary parts are in $P$.
The cycles and the infinite integrals are used to prove the formula.
Only curves (1) on **finite** intervals are measured.

**Rank check.** Use just $k=1,2,\ldots,2g$. For even $k=2l$ the
phase is $2i\sin(l\theta_j)$, where $\theta_j=2\pi r_j\in(0,\pi)$.
Divide by $2i\sin\theta_j$ to get polynomials of successive degrees
$0,\ldots,g-1$ in the distinct $\cos\theta_j$. For odd $k=2l+1$
divide $2\cos((l+1/2)\theta_j)$ by $2\cos(\theta_j/2)$. Again
one gets polynomials of degrees $0,\ldots,g-1$ by the cosine
recurrence. Both phase matrices are invertible. Recombining their
columns leaves one block per $j$,
\[
 \begin{pmatrix}
 M_r(c)&M_r(-c)\\ M'_r(c)&-M'_r(-c)
 \end{pmatrix}.
\]
Its determinant is positive by §1. Therefore the cycles are a
**rational homology basis**, and the forms are a basis of the
second-kind differentials modulo exact forms. For the latter assertion
one can simply integrate on a homology basis. A residue-free
differential with zero periods has a single-valued meromorphic
primitive on the compact surface. We already have $2g$ independent
classes. This is the period matrix in a rational cycle basis, with
no claim that the cycles are an integral symplectic basis.

In particular all its entries belong to $P(i)$ at **every**
$c\in P\cap(-1,1)$. The same holds for all closed periods of
residue-free differentials over $P(i)$ on $C$. Indeed the basis
coefficients descend to that field. For example, write a possible
primitive with poles bounded by the pole orders of the given form
and basis forms, using their sum as a common bound. Riemann–Roch
spaces commute with scalar extension. The equation for the primitive
and basis coefficients is linear, so consistency over $\mathbb C$
implies consistency over $P(i)$. Closed cycles avoiding the poles
give rational combinations of the columns since residues vanish.

**Open integrals on the exterior branch.** On $2\le X_0<X_1$ in
$P$ use $z=(X+\sqrt{X^2-4})/2$ and $v>0$. The integral of
$\omega_j$ equals the change in
$(I_r(c;z^n)-I_{1-r}(c;z^n))/n$. The dotted form uses (3).
This also gives all holomorphic integrals on the branch. We make
no assumption that arbitrary complex incomplete integrals are available.

## 3. Independent lengths with a uniform shear [proof-review]

Take $n=p$ an odd prime at least five and $g=(p-1)/2$. Choose
\[
 c=1/6\quad(p\ge11),\qquad c=1/12\quad(p=5,7).
\]
The small-prime exception just keeps the two auxiliary primes
different from $p$. Use the comparison space $V_{<g}$ defined in
§0. Closed loops can be based at algebraic points by inserting
a path and its reverse.

**Theorem.** The following $8g$ lengths in $P$ are linearly independent
over $\overline{\mathbb Q}$ modulo $V_{<g}$,
\[
 \boxed{\quad sL_s(\epsilon c),\qquad
 0\le j<g,\quad
 s\in\{r_j,1-r_j,1+r_j,2-r_j\},\quad \epsilon\in\{1,-1\}.\quad}       \tag{6}
\]
In particular every individual length is transcendental. The first
curve of this note is $j=0,s=r_0,\epsilon=1$. For $p=11$ it has
exponent **23**, and its length is outside $V_{<5}$. The same
independence holds for the $4g$ numbers $M_{r_j}(\pm c),M'_{r_j}(\pm c)$
as a separate list. They span all entries in (5) over
$\overline{\mathbb Q}$. Thus the period matrix of §2 has entry span
of dimension exactly $4g$ here, even modulo $V_{<g}$.

### 3.1. The Jacobian has exactly real multiplication

Put $J=\operatorname{Jac}(C)$ and $F=\mathbb Q(\zeta+\zeta^{-1})$
with $\zeta=e^{2\pi i/p}$. We show
\[
 \operatorname{End}^0_{\overline{\mathbb Q}}(J)=F.                   \tag{7}
\]
In particular $J$ is absolutely simple by Poincaré reducibility.

**Lower bound.** This is the real multiplication family of
[Tautz, Top and Verberkmoes](https://doi.org/10.4153/CJM-1991-061-x).
Here is a direct calculation. On $Z$ take the order-$p$ rotation
$R(z,v)=(\zeta z,\zeta^{g+1}v)$. On $J$ use the correspondence
$T=\pi_*R_*\pi^*$. In the pullback of the cotangent space to $Z$
its action is $(1+\tau^*)R^*$ on invariant forms, by the trace
formula for the double cover. Since
$R^*\eta_j=\zeta^{j-g}\eta_j$ and $\tau^*\eta_j=-\eta_{p-1-j}$,
the $\omega_j$ have the distinct eigenvalues
$\zeta^{g-j}+\zeta^{j-g}$, $0\le j<g$. These are exactly the
conjugates of a generator of $F$. The action on differentials is
faithful in characteristic zero. Thus $\mathbb Q[T]\simeq F$.
In this basis every element of $F$ acts diagonally over the reals,
and every nonzero element acts invertibly.

**Upper bound.** Write $a=2c=1/d$, with $d=3$ or $6$. The polynomial
$D_p(X)+a$ is irreducible over $\mathbb Q$. For a root $x$ the
3-adic valuation must be negative, then $p\,v_3(x)=-1$ by monicity
and integrality of $D_p$. Hence the ramification index is at least $p$.
Label the roots $x_i=u\zeta^i+u^{-1}\zeta^{-i}$ for $i\in\mathbb F_p$,
where $u^p+u^{-p}=-a$. Galois acts by affine permutations on these
labels, since $u$ goes to $\zeta^b u^{\pm1}$. Transitivity and
Cauchy's theorem give the translations.

Set $q_+=2d+1$ and $q_-=2d-1$. These are $7,5$ or $13,11$,
respectively. Both are primes different from $p$. At $q=q_+$,
$a+2$ has valuation one. The quadratic for $u^p$ has discriminant
$a^2-4$ of valuation one. Inertia interchanges the two roots and
fixes $\zeta$ since $q\ne p$. Some inertia element therefore acts
as a reflection $i\mapsto b-i$ on the $x_i$.

The curve is semistable there. Modulo $q$, the right side becomes
$D_p(X)-2$. Over the algebraic closure it has one simple root $2$
and $(p-1)/2$ distinct double roots. Indeed pull back to
$(z^p-1)^2/z^p$ and use the index two at $z=1$ for $X=z+1/z$.
Thus the affine special fibre has only ordinary nodes, and the
odd-degree model is smooth at infinity in the chart
$(1/X,y/X^{g+1})$. The monic double cover in these two charts is
proper and flat. Even the total space is regular at each node,
since the critical value shifts by a uniformizer there (lift the
double root using a $p$th root of unity). The same argument at
$q_-$ uses $D_p+2$ and $-2$.

It follows that $J$ is semistable
([Lombardo, Thm 4.14](https://people.dm.unipi.it/lombardo/Teaching/VarietaAbeliane1718/Notes.pdf#page=45)).
By [Grothendieck's criterion, Conrad Thm 5.8](https://virtualmath1.stanford.edu/~conrad/mordellsem/Notes/L13.pdf#page=20)
inertia at $q$ acts unipotently on $V_2J$. **Every geometric
endomorphism commutes with this inertia action.** It is defined over
a finite extension, so commutes with a positive power of each
inertia matrix. For unipotent matrices the original matrix is a
polynomial over $\mathbb Q_2$ in that power by the finite binomial
series. The argument applies to every Galois conjugate of inertia.
Reducing on the integral Tate module now shows that geometric
endomorphisms commute on $J[2]$ with all the conjugates of the
reflection. Conjugation by translations gives every reflection.

Here $J[2]$ is the permutation space on the $p$ roots over
$\mathbb F_2$ modulo the constant vector. Indeed the finite branch
points minus infinity give these classes, with the single relation
from $y$. A proper nonempty subset cannot give a principal divisor,
since a function regular off infinity with pole order below $p$
is a polynomial in $X$ and vanishes to even order at a branch point.
The resulting $p-1$ dimensions exhaust $J[2]$. Over
$\overline{\mathbb F}_2$ a translation has the $p-1$ distinct
nontrivial characters on this space. Commuting with it forces a
diagonal matrix. A reflection identifies the entries of opposite
characters. The centralizer therefore has dimension $g$.

Finally $\operatorname{End}_{\overline{\mathbb Q}}(J)/2$ injects
into $\operatorname{End}(J[2])$. A map killing $J[2]$ factors
through $[2]$. The endomorphisms form a free abelian group of finite
rank by their action on integral homology. This bounds the rank by
$g$ and proves (7). The argument concerns geometric endomorphisms,
even though the irreducibility check is over $\mathbb Q$.

### 3.2. The two open paths really add two logarithms

Take $\alpha_+$ and $\alpha_-$ to be the projections to $C$ of
the **outgoing parts only**, $0\le s\le1$, of the rays $k=0,p$
respectively. Both start at infinity on $C$. Their ends $P_\pm$
have $X=\pm2$ and $y^2=\pm2+a$. In particular $P_+$ is real and
$P_-$ is sent to its hyperelliptic conjugate by complex conjugation.
Writing $\chi_+=1$ and $\chi_-=i(-1)^j$, their integrals are
\[
 \begin{split}
 \int_{\alpha_\epsilon}\omega_j&=
 \frac{\chi_\epsilon}{p}\big(I_r(\epsilon c)-I_{1-r}(\epsilon c)\big),\\
 \int_{\alpha_\epsilon}\dot\omega_j&=
 \frac{\epsilon\chi_\epsilon}{p}
 \big(I'_r(\epsilon c)-I'_{1-r}(\epsilon c)\big).
 \end{split}                                                       \tag{8}
\]
Here $r=r_j$, $\epsilon=\pm1$ and primes denote derivatives at the
displayed argument. As in (5) the two terms have equal phases before
subtraction for these two rays.

**Neither $D_\pm=[P_\pm-\infty]$ is torsion.** Work at $q=q_\pm$
respectively. The point and its hyperelliptic conjugate reduce to
the same smooth point, since $v_q(\pm2+a)=1$ and
$D_p'(\pm2)=p^2\not\equiv0\bmod q$. The Abel map into the Néron
model extends on the smooth locus of the integral curve model by
the [Néron mapping property, Thm 5.14](https://people.maths.bris.ac.uk/~matyd/Jen/Morgan%20-%20Lectures.pdf).
After evaluating at the two sections over the ramified quadratic
extension, their difference $2D_\pm$ therefore belongs to the
formal group at the identity. This uses the base change of the
original smooth group scheme, without assuming that Néron models
commute with ramified base change.

Here is the local torsion check. In smooth formal coordinates let
$m\ge1$ be the smallest valuation of a nonzero coordinate of a
nonzero vector, normalizing $v(q)=2$. Multiplication by an integer
prime to $q$ preserves $m$. In $[q]$ the linear term is $q$ times
the vector and the terms of degrees $2,\ldots,q-1$ have coefficients
divisible by $q$ over the original $\mathbb Z_q$. Indeed in characteristic
$q$ the differential of $[q]$ vanishes everywhere by translation,
so each component of its formal series lies in the $q$th powers of
the variables. The valuation in a minimal coordinate after $[q]$
is exactly $m+2$, since $2m+2>m+2$ and $qm>m+2$. Thus no nonzero
vector is torsion. Finally $2D_\pm\ne0$ since the two points are
distinct and the Abel map is injective. This proves the check.

**Four paths.** Let $u_\gamma\in\operatorname{Lie}(J)_\mathbb C$
denote the Abel logarithm, in the holomorphic basis $\omega_j$,
for each of
\[
 \alpha_+,\quad \alpha_-,\quad \beta_1,\quad \beta_2 .               \tag{9}
\]
These four vectors are independent over $F$ acting by endomorphisms.
Indeed after clearing denominators, exponentiating a putative
relation leaves a relation on $D_+,D_-$. Complex conjugation fixes
every endomorphism in $F$ by the real diagonal action in §3.1.
It fixes $D_+$ and negates $D_-$. Adding and subtracting, both
coefficients must vanish since a nonzero endomorphism is an isogeny
and the points are nontorsion. By (5) the two remaining logarithms
are nonzero, one purely real and one purely imaginary. This proves
independence. In particular a connected algebraic subgroup of $J^4$
whose Lie algebra contains the tuple is all of $J^4$. Otherwise
complete reducibility and simplicity give a nonzero homomorphism
$J^4\to J$ killing it, contrary to (7) and the independence.

### 3.3. Why all $8g$ coordinates survive

This step extends the logarithm argument of
[Sextic Abel §3](SEXTIC-ABEL.md) to second-kind forms and periods.
Use the [analytic subgroup theorem, Huber–Wüstholz Thm 6.2](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/huber-einsmotive.pdf#page=59).
For a logarithm of an algebraic point of a connected commutative
algebraic group over $\overline{\mathbb Q}$, an algebraic linear
relation on the logarithm annihilates the Lie algebra of a connected
algebraic subgroup whose complex Lie algebra contains the logarithm.

Take the generalized Jacobian $G=J_{\mathfrak m}(C)$ using twice
the sum of the finite branch points as modulus. Its map to $J$ has
affine kernel. The $2g$ differentials of §2 pull back from invariant
forms on $G$ by the Abel map
([invariant forms, Prop. 5.4.2 and §5.5](https://static1.squarespace.com/static/5aff705c5ffd207cc87a512d/t/5b037363aa4a99b7ce1ae0a3/1526952805840/Generalized%2BJacobians.pdf#page=63)).
The paths in (9) avoid this modulus. Lifting their images by the
exponential gives four logarithms in $G$, with these integrals as
evaluations and with algebraic exponentials. The base point can
be taken at infinity. For a finite list of comparison terms from
$V_{<g}$ do the same on the comparison curves using their pole
divisors, and use $\mathbb G_a$ for algebraic numbers. Denote the
product of the comparison groups by $B$. Its abelian quotient has
only simple factors of dimension less than $g$.

Suppose there is a relation among the $8g$ integrals in (9) modulo
$V_{<g}$. Apply the theorem on $G^4\times B$ with the relation
including the comparison terms. Write $H$ for the resulting subgroup.
Its projection onto $J^4$ is surjective by §3.2. In fact the image
in $J^4\times B$ contains $J^4\times0$. Otherwise the intersection
with $J^4\times0$ gives a proper subgroup $N$ of $J^4$, and the
image in $B$ surjects onto $J^4/N$ by taking the first coordinate
modulo $N$. This is impossible. A map to an abelian variety kills
the connected affine part, and complete reducibility excludes a
factor isogenous to $J$ in any abelian subquotient of $B$.

Set $U=H\cap(G^4\times0)$, viewed inside $G^4$. It maps onto $J^4$.
Thus $G^4/U$ is a quotient of the affine kernel of $G^4\to J^4$,
hence affine. The invariant form on $G^4$ from the relation kills
$\operatorname{Lie}U$ and descends to this quotient. A connected
commutative affine group over $\overline{\mathbb Q}$ is a product
of vector groups and tori
([Conrad, Prop. 2.16](https://virtualmath1.stanford.edu/~conrad/mordellsem/Notes/L13.pdf#page=6)).
Pull back on each copy of $C$ separately. The resulting linear
combination of $\omega_j,\dot\omega_j$ has the form
\[
 dA+\sum_i b_i\,dB_i/B_i
\]
for rational functions $A,B_i$ and algebraic constants $b_i$. It
is residue-free, hence $\sum b_i\,\operatorname{div}(B_i)=0$.
The kernel of the integral divisor matrix is spanned over
$\overline{\mathbb Q}$ by integral relations. Each gives a constant
product of the $B_i$, so the logarithmic part vanishes identically.
What remains is exact. The rank check in §2 forces every coefficient
on that copy to be zero. This proves the claimed independence of
all $8g$ integrals.

**Back to the drawings.** In (5), $\beta_2$ gives the sum of the
two moments for $c$ and $\beta_1$ gives their sum for $-c$, both
with nonzero algebraic factors. The dotted forms give the derivative
sums. Formula (8) gives the corresponding differences. By (2)–(3)
all $8g$ independent numbers belong to the algebraic span of the
$8g$ lengths (6) and algebraic endpoint corrections. Hence the
lengths themselves are independent modulo $V_{<g}$. This argument
also proves the $4g$ statement for the closed periods. In particular
each $\mathsf P_{-r_j}(\pm c)$ and its derivative is transcendental
here, since an algebraic value would put the corresponding $M$ or
$M'$ in the algebraic span of $\pi$, already in $V_{<g}$.

The proof uses only the absence of $J$ from the simple factors of
the comparison Jacobians. For example the lists (6) for **different
primes** are jointly independent modulo algebraic numbers and elliptic
integrals with algebraic data. In any finite relation, first take
the largest prime. Equations (2)–(3), (5) and (8) identify each
smaller list modulo algebraic numbers with the span of integrals
on its own smaller $C$, by equality of dimensions. Remove the
largest list and continue. No assertion here excludes nonlinear
relations among the lengths.

## 4. Every piece of the stroke [proof-review]

Write $V_{\le g}=V_{<g+1}$. Say the least genus in the **linear**
comparison is $g$ if a number belongs to $V_{\le g}$ and lies
outside $V_{<g}$. The distinction matters. For instance a formula
using products of lower-genus integrals is not tested at all.

**Theorem.** At the same prime and shear as §3, take *any*
$0\le a_0<b_0$ finite algebraic. The length of the opening curve
on $[a_0,b_0]$ has least genus $g$ in this sense. The same is true
for the opposite shear. If $a_0,b_0\in P_{\rm Alg}$ the length is
in $P$. For $p=5,7$ use (1) with $s=1/(2p)$ and $c=1/12$.

Here is a proof that avoids the endpoint torsion check of §3.2.
Use $c$ of either sign. The proof of (7) still works since changing
the sign interchanges the auxiliary primes, or by the complex
isomorphism $(X,y)\mapsto(-X,iy)$. Write $A=a_0^{2p}$, $B=b_0^{2p}$
and $\Delta I_s=I_s(c;B)-I_s(c;A)$ with the zero-end convention.

Lift the interval $A\le t\le B$ to $Z$ via $z=t^{1/p}, v\ge0$.
Let $\gamma$ be its projection to $C$. Let $\delta$ be the formal
difference of its projections after applying $R$ and $R^{-1}$
respectively. One can add or subtract path logarithms in the same
group since the exponential is a homomorphism. All endpoints are
algebraic and all paths avoid the finite branch points on $C$.
For $r=r_j,\ \lambda_j=\zeta^{j-g}$,
\[
 \int_\gamma\omega_j=\frac{\Delta I_r-\Delta I_{1-r}}p,\qquad
 \int_\delta\omega_j=\frac{\lambda_j-\lambda_j^{-1}}p
                         (\Delta I_r+\Delta I_{1-r}).                \tag{10}
\]
Indeed $\eta_j$ and $\eta_{p-1-j}$ have opposite rotation characters.
The same formulas with dotted forms use the $c$ derivatives of the
right sides at fixed $A,B$. The $\delta$ logarithm is purely
imaginary and nonzero since each sum is strictly positive.

If $AB\ne1$ the $\gamma$ logarithm is real and nonzero. For
$0<r<1/2$ the function $I_r(c;t)-I_{1-r}(c;t)$ is strictly increasing
to $t=1$, strictly decreasing thereafter and invariant under
$t\mapsto1/t$ by substitution. Thus the two logarithms are
$F$-independent. The proof of §3.3 with two copies gives independence
of all $4g$ integrals in (10) and their dotted versions modulo
$V_{<g}$. Consequently the $4g$ numbers $\Delta I_s,\Delta I'_s$
for $s=r_j,1-r_j$ are independent there.

If $AB=1$, all the differences on the right in the $\gamma$ formula
vanish, **including their derivatives**, by the same reciprocity for
all $c$. Use just the nonzero $\delta$ logarithm. The one-copy
argument gives $2g$ independent integrals, so in this case too
each pair $\Delta I_r,\Delta I'_r$ is independent modulo $V_{<g}$.

Finally (2)–(3) at the two ends express
$(\Delta I_r,\Delta I'_r)$ in terms of
$(\Delta L_r,\Delta L_{r+1})$ modulo algebraic numbers with determinant
\[
 \frac{r(r+1)(r+2)}{(1-c^2)^2}\ne0 .                              \tag{11}
\]
Thus each of the two lengths individually has least genus $g$,
since (10) also gives the upper bound. Take $r=r_0$ and multiply
by $r_0$ for the opening curve. This covers every subarc claimed.
For $AB\ne1$ it gives all $4g$ independent lengths of one sign
with the corresponding abscissa intervals $[A^s,B^s]$ in (1).

**Even very flat strokes work.** On $[0,1/2]$ the opening curves
converge to a unit-speed line in every fixed $C^k$ norm as $p$
increases. The excess of the length over $1/2$ is positive and at
most $2^{-2p-1}/(2p+1)$ by the triangle inequality on velocities.
Their least genera still tend to infinity. This estimate describes
the idealized construction. Resolution of a physical screen is a
separate question.

### 4.1. Already infinitely many independent examples at a fixed exponent

**Corollary [proof-review].** For fixed $p$ there is a dense sequence
of rational shears $c\in(0,1)$ such that all the lists (6) together
are independent modulo $V_{<g}$. In particular, just keeping the
exponent $2p+1$ and varying the shear gives infinitely many independent
classes in $V_{\le g}/V_{<g}$ from lengths in $P$.

To see this, the proofs need only
\[
 v_3(a)=-1,\qquad v_{q_+}(a+2)=v_{q_-}(a-2)=1,\qquad a=2c.
\]
Keep $q_\pm$ as in §3.1. Enumerate a basis of rational open intervals
in $(0,2)$. At each step choose a fresh prime $\ell>3$ different
from $p,q_+,q_-$ at which all earlier curves have good reduction.
In the next interval choose a rational $a$ meeting the displayed
conditions and $v_\ell(a+2)=1$. Explicitly for $a=h/k$ impose
$(h,k)\equiv(1,d)$ modulo $(3q_+q_-)^2$ and
$(h,k)\equiv(-2+\ell,1)$ modulo $\ell^2$. Choose $k$ sufficiently
large in its progression, then $h$ in its progression to hit the
interval.

By §3.1 at $\ell$ the new inertia action on $V_2J$ contains a
nonidentity unipotent matrix, since its reduction is a reflection.
Every positive power stays nonidentity. All earlier Jacobians have
trivial inertia at $\ell$ by good reduction
([good reduction criterion](https://math.stanford.edu/~conrad/JLseminar/Notes/L19.pdf#page=7)).
An isogeny over any finite extension would identify the rational
Tate modules on an open subgroup, which is impossible. Thus the
simple Jacobians are pairwise geometrically nonisogenous. To test
a finite relation, apply §3.3 to one list with all the other lists
included in the comparison via their own curve integrals. None
has the required simple factor. This proves the corollary.

## 5. Replay and scope

Run `python notes/generalization/scripts/power_periods.py` with
SymPy and mpmath. The [script](scripts/power_periods.py) checks
(A), the integration-by-parts identities and (11) symbolically
[exact]. At $n=5,7,9,11,13,23$ it checks the covering equations,
differential pullbacks and phase ranks by cyclotomic arithmetic.
For the primes on that list it also checks the node factorizations
and solves the centralizer equations on the binary root module.
At $p=3,5,7,11,13$ it checks the holomorphic character stabilizer
and the first three members of the coprime sequence in §0.1.

[numerical] The sextic length is $1.6725488937998171321\ldots$.
The opening sheared length for $p=11$ is $1.0162272604275535482\ldots$.
At 60-digit precision the latter family passed all 40 comparisons
to hypergeometric values, their derivatives and direct integration
on $C$, with maximum scaled discrepancy below $4\cdot10^{-61}$.
The additional subarc tests include $[1/2,2]$ where one logarithm
vanishes. The finite checks are diagnostics. The independence
claims rely on the proofs, including the cited analytic subgroup
theorem. They await independent audit. There is no inference about
which algebraic numbers are in $M$, $M_8$ or $P_{\rm Alg}$.
