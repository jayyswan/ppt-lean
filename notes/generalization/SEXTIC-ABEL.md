# A sextic whose length gives a holomorphic genus-two integral

2026-12-25 UTC · Codex · full $P$ · [proof-review] with [exact] checks in
[sextic_abel.py](scripts/sextic_abel.py). This answers the question about
usable higher-genus lengths in [Sheared Sines §4](SHEARED-SINES.md)
and [the offset summary §2](../offset-inversion/SUMMARY.md).

**Result.** A single graph over the real algebraic part of $P$ gives a
nonzero differential of the first kind on an absolutely simple genus-two
Jacobian. Its integral along the positive sheet between any two finite
$P$-abscissae belongs to $P$. At distinct algebraic abscissae the value
is transcendental. In fact, infinitely many of these values at integer
endpoints are linearly independent over $\overline{\mathbb Q}$ even
modulo the span of algebraic numbers, logarithms of algebraic numbers
and elliptic integrals of **all three kinds** between algebraic points
on elliptic curves over $\overline{\mathbb Q}$ with algebraic meromorphic
differentials (periods included, paths avoiding the poles).
This is a **linear** separation. It does not assert that an
older toolkit could never construct the same numbers.

## 1. The length identity [proof-review, exact]

Take the unique root $1<a<6/5$ of
$$
 A(a)=4096a^4-3840a^3+4000a^2-5250a-625=0,\qquad
 b=\sqrt{(512a^3-400a^2+700a)/125}>0.
$$
These choices cost a quartic and a square root
([degree at most five](../../Pptc/Algebraic/DegreeAtMost5.lean) [Lean]).
Define $h=1+x^2$ and polynomials $q,Q$ by
$$
 q'=h(ax^2+bx+3/2+a/5),\quad q(0)=b/4,\qquad Q'=q,\quad Q(0)=0.
$$
These are coefficient operations. Draw the degree-six graph $y=Q(x)$
by [poly_graph](../../Pptc/Defs.lean). It has speed
$$
 \sqrt{1+q(x)^2}=h(x)\sqrt{f(x)},\qquad f=(1+q^2)/h^2.
$$
Indeed $q(i)=i$ and $q'(i)=0$, and likewise by conjugation. Thus $f$
is a polynomial of degree six, positive on the real axis. It is squarefree
by §2. Write $Y=\sqrt f>0$ on that axis.

Let $R$ be the polynomial quotient in division of $Qh$ by $q$. Then
$$
 \boxed{\quad hY\,dx=d(RY)+(c_0+c_1 x)\frac{dx}{Y}\quad}
$$
where
$$
 c_0=512a^3/1875-16a^2/75+23a/75-1/12,\qquad
 c_1=b(4a/75-1/60).
$$
To verify, multiply by $Y$ and compute $hf-R'f-Rf'/2$ modulo $b^2$
minus its specified value and $A(a)$. The coefficients in degrees
$2,3,4,5$ vanish and the two remaining ones are displayed above.
The script also checks root isolation and signs. The differential
$\omega=(c_0+c_1x)\,dx/Y$ is holomorphic on the smooth completion of
$Y^2=f$, since $dx/Y,x\,dx/Y$ form its genus-two basis. In particular,
$c_1>0$. For $u<v$ in $P$,
$$
 I(u,v)=\int_u^v\omega
 =\operatorname{length}(Q|_{[u,v]})-R(v)Y(v)+R(u)Y(u)\in P.
$$
The graph tracing is regular and injective, both endpoints are available
and the speed is continuous. This is precisely the measurement rule
`arc_length`. The integral can be taken across a zero of the numerator.

**How to find the example.** A generic quintic slope gives genus four.
Force the double pair at $\pm i$ to leave genus two. At one infinity
$Y\sim q/h$ and $hY=q+O(x^{-5})$. To remove the entire polynomial
part of the primitive, one wants $Q-RY$ bounded there. At the other
infinity the sign reverses. Divide $Qh$ by $q$ and make the coefficients
of $x^4,x^3$ in the remainder zero. After clearing denominators these are
$$
 256a^4+2880a^3-320a^2 b^2-800a^2+900ab^2-125b^4,\quad
 b(512a^3-400a^2+700a-125b^2).
$$
The nonsymmetric choice gives the quartic above. Merely taking a
squarefree speed of degree six would not have removed the poles.

**Why the change of primitive matters [proof-review, exact].** Even a
short open arc of this graph is not an affine image of a rational-coefficient
polynomial graph of degree at most six. Indeed, composing $Q$ with the
new horizontal coordinate in an affine parametrization would have
degree greater than six unless that coordinate were linear in the old
parameter (the identity holds polynomially on extending the arc).
The original graph must then have degree six. Its slope would yield
$q$ by affine changes on input and output. Translate $q$ to kill the
quartic term, writing $d_j=[x^j]q(x-b/(4a))$. Then $d_1d_5/d_3^2$
is an affine invariant of the slope, rational for a rational polynomial.
In the power basis $1,a,a^2,a^3$ the two columns for $d_1d_5,d_3^2$
have minor $-29/5000$ on the first two rows. The ratio is irrational.
This comparison concerns direct affine graph drawings only.

## 2. Why this is genuinely genus two [proof-review, exact]

Write $J$ for the Jacobian. The polynomial $A$ is irreducible and
eliminating $a$ gives an irreducible octic for $b$, so the two equations
present the degree-eight field $\mathbb Q(a,b)$. At $53$ the specialization
$(a,b)=(4,26)$ lifts by simple roots in both equations. The reduction is
$$
 f=7x^6+21x^5+12x^4+22x^3+12x^2+14x+30\pmod {53}.
$$
It is squarefree and retains degree six. Counting the two points at
infinity as well gives $N_1=55$ and $N_2=2781$ over the fields of size
$53$ and $53^2$. The script counts directly, using the norm to test
squares in the quadratic extension.

By the good-reduction Frobenius formula on the rational Tate module
([Lombardo, §2](https://arpi.unipi.it/retrieve/e0d6c92c-0356-fcf8-e053-d805fe0aa794/EndomorphismRingJacobians.pdf#page=3)),
with $s=54-N_1$ and $e=(s^2-53^2-1+N_2)/2$ the characteristic polynomial is
$$
 F(X)=X^4-sX^3+eX^2-53sX+53^2=X^4+X^3-14X^2+53X+2809.
$$
This is irreducible modulo $7$. No ratio of distinct roots is a root of
unity. Indeed the only primitive irreducible factors of
$\operatorname{Res}_X(F(X),F(tX))$ other than $t-1$ have leading
coefficients $53,2809$, so neither is cyclotomic. Both tests are exact.
Thus every positive power of Frobenius is still irreducible over
$\mathbb Q_7$ since the four conjugates stay distinct under powering.
An elliptic subvariety over the algebraic closure would be defined over
a finite extension and supply an invariant two-dimensional subspace of
$V_7J$ for some power of that Frobenius. This proves absolute simplicity.

## 3. Transcendence and linear independence [proof-review]

Use the [analytic subgroup theorem in the form of Huber and Wüstholz,
Theorem 6.2](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/huber-einsmotive.pdf#page=59).
For a logarithm of an algebraic point on a connected commutative
algebraic group over $\overline{\mathbb Q}$, each algebraic linear
relation on its coordinates vanishes on the Lie algebra of a connected
algebraic subgroup whose complex Lie algebra contains the logarithm.

Let $D$ be the difference of the two algebraic endpoints on the curve.
Its Abel–Jacobi logarithm along the arc has $\omega$-coordinate $I$.
It is a nonzero vector because distinct points have distinct Abel–Jacobi
images (a principal difference would give a degree-one map to the line).
If $I$ were algebraic, use $J\times\mathbb G_a$ with logarithm
$(\log_J D,I)$ and the relation $\omega(z)-t=0$. The subgroup projects
onto $J$ by simplicity and must contain $J\times0$, a contradiction.
Here and below, the assertion about algebraic endpoints concerns the
integral itself whether or not their abscissae are available in $P$.

More generally take $m$ such logarithms whose points generate a Zariski
dense cyclic subgroup **as a tuple** in $J^m$. Put all the comparison
terms in a product $B$ of additive groups, multiplicative groups and
generalized Jacobians of elliptic curves. For the elliptic terms choose
the pole divisor as modulus, with the full multiplicities. By
[the invariant differential correspondence, Proposition 5.4.2](https://static1.squarespace.com/static/5aff705c5ffd207cc87a512d/t/5b037363aa4a99b7ce1ae0a3/1526952805840/Generalized%2BJacobians.pdf#page=63),
the differential pulls back from an invariant form on the generalized
Jacobian. Lifting the path by the exponential therefore represents the
integral by an algebraic linear functional on a logarithm of the
algebraic endpoint difference in this group. Its map to the ordinary
Jacobian has affine kernel (units of the finite modulus algebra modulo
scalars for nonzero modulus). Thus $B$ is an extension of a product of
elliptic curves by an affine group.

The same subgroup argument in $J^m\times B$ forces
any relation to vanish on $\operatorname{Lie}(J^m)\times0$. Indeed the
subgroup $H$ projects onto $J^m$. If $D'=H\cap(J^m\times0)$ were proper
in $J^m$, the positive-dimensional quotient $J^m/D'$ would be a quotient
of the image of $H$ in $B$. The linear part maps trivially to an abelian
variety and an abelian subvariety of a product of elliptic curves has
only elliptic simple factors, by complete reducibility. None maps onto
the simple surface $J$. Thus every coefficient of an $I$ is zero.

Here is an infinite supply of such tuples. Enlarge the number field
$K$ to contain the coefficients, the point $P_0=(0,\sqrt{f(0)})$ and
fields of definition of all endomorphisms of $J$. This is a finite
extension since the endomorphism ring embeds additively into the
integral endomorphisms of the period lattice.

* Choose positive integers $n_j$ so that $f(n_j)$ are independent in
  $K^\times/K^{\times2}$. Clear denominators by a fixed square. Infinitely
  many rational primes divide values of the integral norm polynomial.
  To see this, if the primes were finite with product $M$, for a polynomial
  $G$ with $G(0)\ne0$ the integers $G(G(0)Mt)/G(0)$ would be $1$ modulo
  every such prime and unbounded. Avoid all ramified and bad primes, and
  those dividing previous values. At some prime above a new prime the
  value vanishes and the derivative is a unit. Changing the integer by
  a multiple of that rational prime makes the valuation exactly one.
  This proves independence inductively.
* Put $P_j=(n_j,\sqrt{f(n_j)})$, and let $\iota$ be the hyperelliptic
  involution. After discarding finitely many indices, $[P_j-\iota P_j]$
  is nontorsion. These points have degree at most two over $K$. Torsion
  of bounded degree is finite here since reduction at two good places of
  different residue characteristics bounds the prime-to-characteristic
  parts of the orders (residue degrees are at most two). The map
  $P\mapsto[P-\iota P]$ is nonconstant, being a translate of twice
  the Abel–Jacobi embedding, so each fibre is finite.
* In any endomorphism relation modulo torsion among the $[P_j-P_0]$,
  flip just the $j$th square root and subtract. Its coefficient must
  kill $[P_j-\iota P_j]$ modulo torsion. Every nonzero endomorphism
  is an isogeny by simplicity, so the coefficient is zero. This gives
  the density used above. Otherwise the identity component of the
  Zariski closure would be a proper abelian subvariety of $J^m$ and
  complete reducibility would give a nonzero homomorphism to $J$
  taking the tuple to torsion.

This proves the assertion about the numbers $I(0,n_j)$. The same
argument applies to the lengths modulo algebraic endpoint corrections.
It gives neither algebraic independence nor an inverse for a general
first-kind integral.

## 4. One named special function [proof-review]

Take $u=-c_0/c_1$, $v=u+L$ with $L>0$ in $P$, and list the six roots
$r_j$ of $f$. Put $z_j=L/(r_j-u)$. Then
$$
 F_D^{(6)}(2;\tfrac12,\tfrac12,\tfrac12,\tfrac12,\tfrac12,\tfrac12;
            3;z_1,\ldots,z_6)
 =\frac{2Y(u)}{c_1L^2} I(u,u+L)\in P.
$$
Indeed the Lauricella series here has coefficient
$(2)_{\sum m_j}/(3)_{\sum m_j}=2/(2+\sum m_j)$ times
$\prod (1/2)_{m_j}/m_j!$. Expanding and integrating termwise gives
$2\int_0^1 t\prod_j(1-z_jt)^{-1/2}dt$ for small $L$. Continue from
zero along positive real $L$, taking conjugate branches in pairs.
There are no real roots of $f$. Now substitute $x=u+Lt$ in the integral.
Even the individual arguments are available as pairs of $P$-numbers,
since $f$ factors as the two cubics $(q-i)/(x-i)^2$ and
$(q+i)/(x+i)^2$, solvable by complex radicals. Such radicals use the
modulus, a real angle and trigonometry as in
[D9 session 1](../beyond-octics/D9-session-1.md) §1.
This is a one-parameter locus of six-variable values, and every
nonzero algebraic $L>0$ here gives a transcendental value by §3.

## 5. Two unrestricted families [proof-review]

* For **every** $q\in P[x]$ of degree at most five, the increasing function
  $S_q(t)=\int_0^t\sqrt{1+q(x)^2}\,dx$ and its inverse carry $P$ into $P$.
  Draw the primitive polynomial graph, mark off the absolute length from
  the origin in the chosen direction and take the extreme abscissa of the
  resulting compact arc (`arc_of_length` and `box_xmax`, with reflection).
  Speed at least one gives global existence. In §1 the inverse is for the
  **sum** of the algebraic term and the Abelian integral.
* For $E\in P[x]$ of degree at most six and $k\ne0$ in $P$, every real
  solution of $e^{kx}=E(x)$ is available by crossing the horizontally
  rescaled `exp_two` with the graph. This includes
  $e^x\prod_{j=1}^6(x-t_j)=c$ by switching the exponential sign and
  rescaling for $c\ne0$. The case $c=0$ is elementary. Likewise
  $\sin(kx+\phi)=E(x)$ for $\phi\in P$. Analyticity and nonidentity
  make every solution isolated, including tangencies, so rational crops
  suffice. No graph of a quotient or sum of two curves was used.
