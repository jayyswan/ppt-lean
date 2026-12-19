# A pointed curve and an offset construction in every degree

2026-12-19 · Codex · Full $P$ only. All new proofs in this file are **[proof-review]**.
The arithmetic existence assertion in §4 is open. No change to the Lean definitions.

## 0. What this would take to finish

Let $E=\mathbb Q^{\rm solv}$, $L=E\cap\mathbb R$, and let $P$ be the algebraic part of
the numbers constructible under `Pptc/Defs.lean`. For a monic irreducible $f\in\mathbb Q[X]$
of degree $D\ge 5$ with a real root, write $A=\mathbb Q[X]/f$ and $x=X\bmod f$.
Consider the curve over $\mathbb Q$
$$
 C_f=\{[v]\in\mathbb P(A): v^2\in\langle1,x\rangle\}.
$$
It has the point $[1]$. For a point over $E$, write $v^2=a+bx$ and record the
parameter $z=-a/b\in\mathbb P^1(E)$, with $\infty$ for $b=0$.

**Theorem A [proof-review].** More than $3D-7$ distinct parameters over $E$ suffice to construct
**every real root** of $f$ in $P$. A single finite parameter of degree $>3D-8$ over
$\mathbb Q$ suffices too. This uses one offset tower per chosen root after preparing
solvable constants. It does not require that $f$ remain irreducible over $E$.

In particular, the following **one certificate** suffices in either parity.
Find $z\in E$ of degree at least $3D-7$, $b\in\mathbb Q(z)^\times$ and
$v\in\mathbb Q(z)[X]$ of degree $<D$ such that
$$
 v(X)^2\equiv b(X-z)\pmod{f(X)}.
$$
The data can be checked by polynomial division. Theorem A allows coefficients
in the larger field $E$ too. When $f$ stays irreducible over $E$, the smaller
coefficient field suffices by the uniqueness argument in §§4–5.

**Corollary [conditional].** If $\mathbb Q^{\rm solv}$ is ample, then $P=\mathbb R_{\rm alg}$.
In particular the conjecture that $\mathbb Q^{\rm solv}$ is PAC suffices. The construction
also works assuming ampleness of $\mathbb Q^{\rm ab}$. It uses no PRC assumption on
a real subfield. Neither $M$ nor $M_8$ has been given the offset operation.

**Relevance gate.** The uniform test is whether a linear relation between ellipse contributions
always acquires the specified slope, including a singular endpoint and a crossing already in the
coefficient field. Failure would leave the two extra hypotheses in Theorem R of
`notes/algebraic/Y1a.md` §2 and invalidate the bound. Success gives a construction
and an unconditional finite bound on the points that any missing root allows. The second test
is whether both real and nonreal parameters yield positive definite forms. Missing either case
would invalidate the use of ampleness alone. The exact checks in §6 probe these steps.
Section 5 gives a finite number-field test and an obstruction to forcing it by
degree or the full norm alone.

## 1. Reading the slope, even at a singular endpoint [proof-review]

Let $F\subseteq P$ be a field, let $s$ be a real algebraic number, and take distinct monic
positive definite quadratics $Q_j(t)=(t-p_j)^2+q_j^2$ with $p_j,q_j\in F$, $q_j>0$.
Put
$$
 u=(t,-1)^T,\qquad B_j=\begin{pmatrix}1&p_j\\p_j&p_j^2+q_j^2\end{pmatrix},\qquad
 H_j(t)=\frac{B_j u}{\sqrt{Q_j(t)}}=(X_j(t),Y_j(t))^T .
$$
All square roots evaluated on the real axis are positive. In particular
$Y_j=(p_jt-p_j^2-q_j^2)/\sqrt{Q_j(t)}$.

**Lemma 1.** Any nontrivial $F$-linear relation
$$
 c+a s^2+b s^3+\sum_j d_jY_j(s)=0 \tag{1}
$$
implies $s\in P$. No condition on a primitive element read from the other coordinate
is needed. The final derivative may vanish.

*Proof.* Assume $s\notin F$, since otherwise we are done. Set
$$
 G(t)=(2at+\tfrac32bt^2,\,at^2+bt^3),\qquad
 Z(t)=G(t)+\sum_j d_jH_j(t).
$$
The identities
$$
 G'=(2a+3bt)(1,t),\qquad H_j'=\frac{q_j^2}{Q_j^{3/2}}(1,t)
$$
give the same normal line for every regular partial sum. The displayed parametrization of
$G$ is a cubic Bézier on any rational interval. If nonzero it is regular at $s$ because
$2a+3bs\ne0$. Omit $G$ entirely when $a=b=0$.

Here are the exact drawing steps. On a compact interval where a partial arc is regular and
injective, one may add $d_jH_j$ by applying $A_j^{-1}$, offsetting, and applying $A_j$,
where $A_j=\left(\begin{smallmatrix}1&0\\p_j&q_j\end{smallmatrix}\right)$.
In the inverse frame the normal is parallel to $A_j^Tu$ and has unit length after
division by $\sqrt{Q_j}$. Its sign relative to the tracing is constant. Choose the sign
of the offset accordingly. The displacement back in the drawing is $d_jA_jA_j^Tu/\sqrt{Q_j}$.

To ensure the stated regularity, first add a circle term $R N(t)$, where
$N(t)=u/\sqrt{1+t^2}$ and $R>0$ is an integer. When $G$ is absent start with this circle arc.
Since $N'=(1,t)/(1+t^2)^{3/2}$, choose $R$ so large that the first derivative
of the **first coordinate** of every partial sum containing this term is positive at $s$.
There are only finitely many partial sums. Take a sufficiently small closed interval with
rational endpoints containing $s$ in its interior so these inequalities persist and $G$,
if used, is regular there. Nonzero first-coordinate derivative of fixed sign gives injectivity.
For a circle start, crop the lower semicircle by the two endpoint abscissae
$Rt/\sqrt{1+t^2}$ and $-R\le y\le0$. This constructs the required arc exactly.
Finally subtract $R N$ by a single signed offset of the regular arc
$W=Z+R N$. No regularity of its **output** is required.

The equation $Z_y(t)=-c$ is isolated at $s$. Indeed distinct $Q_j$ have disjoint pairs
of simple complex zeros. In $\mathbb C(t)$ their square classes are independent by the orders
at those zeros. In the multiquadratic field one can therefore flip each radical separately.
An identity $c+Z_y\equiv0$ on an interval would be an identity of algebraic germs, so flipping
each radical forces all $d_j=0$ (its numerator is a nonzero polynomial), then $c=a=b=0$.
Real analyticity now gives isolation. Shrink the original rational interval as needed.
Intersect the final curve with the horizontal line $y=-c$ to obtain $D=Z(s)$.

**Recover the missing slope.** Intersect the already drawn penultimate arc $W$ with the circle
of center $D$ and radius $R$. It contains $W(s)$. If the squared distance were identically
$R^2$ near $s$, differentiation would make $W(t)-D$ perpendicular to $(1,t)$ there.
Consequently it would be $\pm R N(t)$ with sign constant, positive at $s$.
Then $Z(t)=D$ identically there, contradicting isolation. Thus this second intersection
is isolated too. One more rational crop suffices. The two points give
$$
 s=-\frac{W_x(s)-D_x}{W_y(s)-D_y},
 \qquad W_y(s)-D_y=-R/\sqrt{1+s^2}\ne0 .
$$
This step works even if $D$ was known in advance or $Z'(s)=0$.
All choices of small windows and large integers are finite existential choices.
With algebraic certificates they can also be made by real algebraic sign tests.
$\square$

**Toolkit check.** The operations are `offset`, `restrict`, `ellipse`, `inter_x`, `inter_y`
and field operations in `Pptc/Defs.lean`. The Bézier parametrization, linear maps and
positive square roots are supported by `Pptc/Basic.lean`
(`cubicPairArc_PConstructibleCurve`, `linearMap_PConstructibleCurve`, `sqrt_Pconstructible`).
A translated rational horizontal line gives the first crossing. Every offset input is the
whole arc with its tracing. No sum of arbitrary curves or parametrically prescribed crop
is used. This is a geometric endpoint, so there is no characteristic polynomial to feed to
a sparse polynomial engine.

## 2. The square-class bound [proof-review]

As in §1 take $s$ real algebraic. Assume $F\subseteq P$ is closed under square roots of positive elements. Put $k=F(i)$,
$K=F(s)\subset\mathbb R$, $n=[K:F]\ge 5$, and suppose $s\notin P$.
Then $K(i)=k(s)$, $[K(i):k]=n$, and $k$ is quadratically closed by the usual
real and imaginary parts formula for a complex square root.

**Lemma 2.** Among the monic positive definite quadratics over $F$, at most $n-3$
have $Q(s)$ square in $K$. In any one nontrivial class of $K^\times/K^{\times2}$
there are at most $n$ such quadratics.

*Proof.* For the trivial class, $1,s^2,s^3$ and the $Y_j(s)$ all lie in the
$n$-dimensional $F$-space $K$. With $n-2$ forms, (1) follows. For a common class
represented by $h>0$, $\sqrt h\,Y_j(s)\in K$. With $n+1$ forms use a homogeneous
dependence and divide by $\sqrt h$. The radical $\sqrt h$ need never be constructed.
In either case Lemma 1 contradicts $s\notin P$. $\square$

Define the map
$$
 \lambda_s:\mathbb P^1(k)\longrightarrow K(i)^\times/K(i)^{\times2},
 \qquad z\longmapsto [s-z],\quad \infty\longmapsto[1].
$$

**Theorem B.** Every fibre has at most $3n-7$ elements. A fibre whose class has
nontrivial norm in $K^\times/K^{\times2}$ has at most $n$.

*Proof.* Take the norm for $K(i)/K$. Each nonreal $z=p+iq$ gives the quadratic
$Q_z(t)=(t-p)^2+q^2$, determined by the unordered pair $\{z,\bar z\}$.
If the norm class is trivial, Lemma 2 allows at most $2(n-3)$ nonreal parameters.
If it is nontrivial there are no real parameters and no conjugate pair in the fibre.
Indeed if $z,\bar z$ belonged to the same fibre, $(s-z)(s-\bar z)$ would be a
square in $K(i)$, hence a square in $K$ by positivity. Lemma 2 now gives the bound $n$.

For the real parameters, suppose $n$ distinct points in $\mathbb P^1(F)$ lie in the same fibre.
Represent them by homogeneous linear forms $\ell_z(X,Y)=X-zY$, with $\ell_\infty=Y$.
All ratios $\ell_z(s,1)/\ell_w(s,1)$ are squares in $K(i)$.
A positive such ratio is a square in $K$ since a complex number with positive real square
is real. Choose the two neighbors of $s$ in the cyclic order of these $n$ points.
An $F$-Möbius map $m$ takes them to $0,\infty$ and the intervening arc containing
$s$ to the positive half-line. This is a signed ratio of the two forms.
Thus $r=\sqrt{m(s)}\in K$ and $F(r)=K$ since $s=m^{-1}(r^2)$.
For every other chosen $z$, $m(z)<0$ and
$$
 r^2-m(z)=m(s)-m(z)>0
$$
is an $F^\times$ multiple of the ratio of the form for $z$ to the denominator form
of $m$. This follows by clearing that denominator, also when $z=\infty$.
It too is a square in $K$, since $k^\times=k^{\times2}$.
The $n-2$ distinct forms $t^2-m(z)$ now give $r\in P$ by Lemma 1 and dimension,
hence $s\in P$, a contradiction. There are therefore at most $n-1$ real parameters.
Adding gives $(n-1)+2(n-3)=3n-7$. $\square$

## 3. From a solvable point to a drawing [proof-review]

**Geometry of $C_f$.** The following works over any characteristic-zero base for
a separable polynomial of degree $D$. After splitting, the equations read
$v_j^2=a+b\alpha_j$ for the distinct roots $\alpha_j$ of $f$. Thus $C_f$ is the inverse
image of a line under coordinatewise squaring on $\mathbb P^{D-1}$, with a finite
map to that line of degree $2^{D-1}$. The line meets each coordinate hyperplane once,
transversally, and never two at once. Locally the inverse image is étale away from
these points and has just one square-root parameter at each branch, so it is smooth
of dimension one. Above the generic point, in the chart $v_D=1$, one adjoins
$$
 \sqrt{(\alpha_j-z)/(\alpha_D-z)}\quad(1\le j<D).
$$
Each ratio has a simple zero at its own $\alpha_j$ where the others are units. This
gives independent square classes, hence a field of the full degree even over algebraically
closed constants. Smoothness, pure dimension one and finiteness then give geometric
integrality. The $D$ branch values have inertia two, giving genus $1+(D-4)2^{D-3}$
by Riemann–Hurwitz. In particular the curve is a smooth intersection of $D-2$ quadrics
with a specified rational point, and its geometric covering group is elementary abelian.

**Proof of Theorem A.** The field $E$ is stable under conjugation, contains $i$ and
is closed under square roots. Indeed adjoining all conjugates of a square root over a
finite solvable Galois field adds an elementary abelian kernel. Hence $E=L(i)$ and
$L$ is closed under positive square roots. The inclusion $L\subseteq P$ is [Lean]
in `Pptc/Solvable/Main.lean`, theorem `root_Pconstructible_of_solvable_gal`.

Fix any real root $s$ and suppose it is missing. Then $n=[L(s):L]\le D$ is at
least five. Indeed a polynomial of degree at most four over $L$ has coefficients
in a finite solvable Galois extension of $\mathbb Q$. Splitting that polynomial
and all its conjugates over this extension adds a subgroup of a product of
solvable groups, so its real roots are in $L$.
For each $[v]\in C_f(E)$, evaluate in the **one factor** $E(s)$ of $A\otimes E$
specified by $x\mapsto s$. If $b\ne0$ then $v(s)^2=b(s-z)\ne0$, so $s-z$
is square in $E(s)$. If $b=0$ we get $\infty$. Thus every parameter belongs
to the trivial fibre of $\lambda_s$ for $F=L$. Theorem B gives at most
$3n-7\le3D-7$. The parameter set contains $\infty$ and is stable under
$\mathrm{Gal}(E/\mathbb Q)$ since $C_f$ and its map are rational over $\mathbb Q$.
A finite parameter of degree $d$ brings all $d$ conjugates, which explains the
second threshold. This uses conjugation of the auxiliary data, **never** Galois
stability of $P$.

For an explicit implementation take a finite solvable Galois field $E_0$ containing
$i$, the chosen data, and the finitely many scalar square roots used in normalizing
the linear forms and ratios. Write $L_0=E_0\cap\mathbb R$. In the nonreal case
$v(s)\overline{v(s)}/\sqrt{b\bar b}$ is a positive square root of $Q_z(s)$.
In the real case take ratios of the corresponding $v(s)$'s with the indicated
scalar square roots, choosing the signs at the target place. Each real witness
belongs to $L_0(s)$ because $E_0(s)=L_0(s)(i)$. If $s\in L_0$ it is already
available. Otherwise all denominators in this argument are nonzero there. Factoring
$f$ over $L_0$ and isolating $s$ identifies the relevant factor. Dimension at most
$D$ over $L_0$ suffices for the dependence, since the data include either $D$
real parameters or $D-2$ distinct nonreal pairs (one may adjoin the conjugate
data). The drawing uses only the resulting constants, rational windows and
Lemma 1. $\square$

**Ample-field consequence [conditional].** A field is ample (large) if every smooth
geometrically integral curve with a rational point has infinitely many rational points.
Ampleness of $E$ applies directly to $C_f$ with $[1]$, and the finite map then has
infinitely many parameter values. The same argument only needs an ample subfield
of $E$ containing $\mathbb Q$, since $C_f$ is defined over $\mathbb Q$. PAC implies
ample by removing any finite set of rational points. Degrees at most four are already
solvable. This proves the corollary.

For the definition and the distinct open arithmetic questions see Bary-Soroker and Fehm,
[Open Problems in the Theory of Ample Fields, §§2–3](https://arxiv.org/pdf/1106.1310).
No conjecture on descent of PAC or ampleness through a quadratic extension is used.
The analogous issue for trinomials alone in `notes/algebraic/Triage-Fi-PAC.md` remains open.

## 4. A smaller arithmetic target and the failed automatic lift

**A single extra point can suffice [proof-review].** For the chosen root use
$h=\min_E(s)$ in place of $f$. Its coefficients are real by conjugation and
$E[X]/h=E(s)$ is a field. Over any fixed parameter there is now at most **one**
$E$-point of $C_h$. Two representatives have ratio whose square lies in $E^\times$,
so the ratio lies in $E^\times$ since $E$ is quadratically closed. This uniqueness
is only over $E$, not over its algebraic closure.

Write $S$ for the image of $C_h(E)$ and $B$ for its geometric branch set. If $s$
is missing, $|S|\le 3n-7$ and $|B|=n$. Use translations $\psi_j(z)=z+j$
fixing $\infty$ to retain $[1]$ on each factor.
Among the integers
$$
 1\le j\le 1+\binom{3n-8}{2}+\binom{n}{2}
$$
there is one with no two distinct finite elements of $S$ differing by $j$ and no
two elements of $B$ differing by $j$. Each unordered pair excludes at most one
positive integer. For this $j$ the curve
$$
 D_j=\{(v,w)\in C_h\times C_h:\ \pi(w)=\pi(v)+j\}
$$
is smooth and geometrically integral. The branch sets are disjoint, which gives
smoothness by étale base change locally on one side. The two families of
square classes from §3 are jointly independent by their separate simple zeros,
giving geometric integrality as before. Its **only** $E$-point is $([1],[1])$.

Consequently it suffices to produce, for each $h$, a second solvable point on each
of this finite list of products with disjoint branch sets. Equivalently for that
individual product, find $z\in E$ with both $s-z$ and $s-z-j$ squares in $E(s)$.
This is a sufficient route, with no claim that these solvable points are necessary
for constructibility. A lower-genus alternative is to work on just $C_f$ and obtain
one parameter of degree $>3D-8$. The latter is the preferred test.

**Where an attempted proof stops [proof-review].** After adjoining the roots of $h$,
the cover in §3 is built entirely by square roots. One might try to take $z\in E$
and simply take the square roots in the split coordinates. The obstruction to doing
that over $E$ can be made exact. Write $N$ for the splitting field of $h$ over $E$
and $\alpha_1=s,\ldots,\alpha_n$ for its roots. For an $E$-point with finite
parameter, the square roots of $\alpha_j-z$ must already lie in $N$, and for the
first one its stabilizer in $\mathrm{Gal}(N/E)$ must contain the stabilizer of $s$.
These two conditions suffice by fixed fields. Thus a multiquadratic extension
**of $N$** is of no use unless it is trivial and the signs descend.

## 5. The symmetric case has a test over finite number fields

**Theorem C [proof-review].** Suppose $f\in\mathbb Q[X]$ is monic of degree $n\ge5$,
has a real root, and its permutation group contains $A_n$. For $z\in E$, write
$J=\mathbb Q(z)$, let $N_0$ be the splitting field of $f$ over $J$, and let
$N_1$ be the splitting field of $f(Y^2+z)$ over $J$. Then
$$
 [N_1:N_0]\ \in\ \{1,2,2^{n-1},2^n\}.
$$
If $[N_1:N_0]<2^{n-1}$ and $[J:\mathbb Q]>3n-8$, **all real roots of $f$ are in $P$**.
More generally $3n-7$ different finite shifts with this drop suffice, regardless of
their degrees. A missing root forces the full even sign group over $E$ for all but
at most $3n-8$ finite solvable shifts. These statements concern the specific
square-root construction. Maximal degree does not prove a root is missing.

*Proof.* Write $\alpha_1,\ldots,\alpha_n$ for the roots. The splitting field over $E$
is $N=E N_0$ and has group $A_n$. Indeed restriction to a solvable extension
preserves the perfect subgroup $A_n$, and $E$ contains the discriminant square
root. In detail, any finite solvable extension of $\mathbb Q$ can be replaced
by its solvable normal closure. The intersection with the original splitting
field has solvable Galois group, so its fixing subgroup contains $A_n$.
This also shows that none of the $\alpha_i$ belongs to $E$.

Set $a_i=\alpha_i-z$. Choose $r_i^2=a_i$. The group over $J$ acts on the
$r_i$ by signed permutations. Its subgroup $U=\mathrm{Gal}(N_1/N_0)$ is a
subspace of $\mathbb F_2^n$ stable under $A_n$ by conjugation. Any such
subspace containing a nonconstant vector contains the even subspace $V$.
In fact the sum of that vector and its translate by a 3-cycle on mixed entries
is a vector of weight two, and the orbit of one pair spans $V$. This gives the
four degrees in the statement.

If $U$ contains $V$, the group $V$ survives on adjoining $E$. To see this,
the image $H$ of $\mathrm{Gal}(E N_1/E)$ in $\mathrm{Gal}(N_1/J)$ is normal
since $E/J$ is Galois, and $H$ projects onto $A_n$. The commutators $[V,H]$
span $V$ by the same 3-cycle argument applied to a pair, and lie in $H$.
Only even signs survive in the kernel over $N$, because $\prod_i a_i\in E$
is a square there and hence $\prod_i r_i\in E$. The kernel is exactly $V$.

In the other case $U$ consists of constant sign vectors. In particular
**all pair products $r_i r_j$ lie in $N_0$**. We show that the signs can be
chosen compatibly over $E$, including when $n$ is even.

* The stabilizer of an ordered pair in $A_n$ is $A_{n-2}$, generated by
  3-cycles, so it fixes either square root of $a_i a_j$ in $N$. Choose one
  such root and transport it to equivariant values $c_{ij}$ for all ordered
  pairs $i\ne j$ by 2-transitivity.
* The sign $c_{ji}/c_{ij}$ is constant. The number
  $c_{ij}c_{jk}c_{ki}/(a_i a_j a_k)$ is also a constant sign on ordered
  triples by 3-transitivity. Reversing a triple shows the first sign is $+1$.
  Negating all $c_{ij}$ if necessary makes the triple sign $+1$.
* Fix $r_1$ and take $r_j=c_{1j}/r_1$ for $j>1$. The triple identities imply
  $r_i r_j=c_{ij}$ for every distinct pair. Hence every automorphism over $E$
  permutes the $r_i$ with a **single common sign**. This sign is a character
  into $\{\pm1\}$, trivial since $E$ has no quadratic extension. The $r_i$
  are therefore equivariant. Interpolation gives a polynomial $v$ of degree
  $<n$ over $E$ taking $\alpha_i$ to $r_i$, so $v^2=X-z\bmod f$.

Conversely a parameter of $C_f(E)$ provides such a $v$ after scalar
normalization, so the even kernel cannot have survived. The degree drop
is therefore an exact finite test for this parameter. Apply Theorem A,
counting $\infty$ once. $\square$

**Smaller computations [proof-review].** There is no need to construct either
splitting field to test the drop. Under the hypotheses of Theorem C, $f$ stays
irreducible over $E$, so §4 gives uniqueness of a projective point over a
given $z$. If it exists, its coordinate ratios are fixed by
$\mathrm{Gal}(E/J)$ and thus lie in $J$. In particular the drop is equivalent
to $s-z$ being a scalar in $J^\times$ times a square in $J(s)$.

* For odd $n$, test just whether $(-1)^nf(z)(s-z)$ is square in $J(s)$.
  Indeed taking the norm of $s-z=bw^2$ gives $(-1)^nf(z)=b^n N(w)^2$,
  which fixes the square class of $b$. This criterion also works for any
  odd-degree monic rational $f$ that stays irreducible over $E$, as a test
  for a parameter. The group dichotomy uses the alternating-group hypothesis.
* For even $n$, the norm first forces $f(z)$ square in $J$. In either parity
  a sufficient and necessary test is whether
  $(\alpha_1-z)(\alpha_2-z)$ is square in
  $J(\alpha_1+\alpha_2,\alpha_1\alpha_2)$, a field of degree $\binom n2$
  by 2-transitivity. Necessity follows from $s-z=bw(s)^2$ with $w\in J[X]$,
  since $b w(\alpha_1)w(\alpha_2)$ is symmetric in the pair.
  Sufficiency follows from the proper-subset argument below.

These are certificate tests in abstract quotient algebras. For instance in the
odd case one can supply $w$ by coefficients and verify
$w(X)^2\equiv(-1)^nf(z)(X-z)\bmod f$ without having drawn any root.

**What one relation buys [proof-review].** Even a single nonempty **proper**
subset $I$ with $\prod_{i\in I}a_i$ a square in $N$ forces the drop.
The corresponding sign character is nontrivial on $V$ (flip one index in
$I$ and one outside). A relation on the full set is automatic over $E$ and
gives no information.

**A failed attempt to force the drop [proof-review].** High degree alone is
insufficient. For every integer $m\ge2$ there are infinitely many degree-$m$
solvable shifts with $[N_1:N_0]=2^n$. Choose a prime $p$ where the original
splitting field embeds in $\mathbb Q_p$ and the roots are units with distinct
reductions, with $p\nmid m$. One elementary justification is to take a primitive
integral generator of the splitting field and a prime dividing a value of its
minimal polynomial, outside the finite bad set including its discriminant.
Infinitely many such primes exist by Schur's argument. If the prime divisors
of values of a nonconstant integer polynomial $g$ were in a finite set with
product $B$, translate to $g(0)=c\ne0$. Then $g(cBt)/c$ is integral and
congruent to $1$ modulo every prime in the set, impossible for large $t$.
The resulting simple root lifts by Hensel's lemma.

Choose an integer $b\equiv\alpha_1^m+p\bmod p^2$ and impose by CRT that $b$
is divisible exactly once by a different prime. Then $Y^m-b$ is Eisenstein
and has solvable splitting field. Take a root $z$ with a $p$-adic embedding
near $\alpha_1$. More precisely, Hensel gives such a root in $\mathbb Q_p$
and we choose the corresponding algebraic root in a fixed extension of the
given embedding to $\overline{\mathbb Q}\to\overline{\mathbb Q}_p$.
In $N_0$ this gives valuation one on $\alpha_1-z$ and zero on the other
differences. Transport that valuation by the transitive group over $J$.
The resulting parity tests show all $n$ square classes are independent.
Varying $b$ supplies infinitely many shifts. Thus even choosing solvable
shifts of arbitrarily high degree and using the full-product relation over
$E$ cannot by themselves force a useful relation. **The open step is to
produce an exceptional shift, or enough small ones, without first solving $f$.**

## 6. Verification [exact]

`notes/algebraic/scripts/WALL_offset_ampleness.py` checks the derivative,
normal, circle recovery and Möbius identities symbolically. It also tests a singular
endpoint with known crossing coordinates and a product algebra in which the
polynomial splits further. For the test $H_{3,1}-2H_{3,2}$ (subscripts $p,q$),
$s=3$, $R=5$, one has $D=(0,3)$ and $Z'(3)=0$. With $w=t-3$, the first nonzero
terms of the line and squared-distance residuals were $-9w^3/8$ and
$-3\sqrt{10}w^4/32$, respectively. The script also checks the sign and
odd-norm identities used in §5. These tests do not establish point existence.
