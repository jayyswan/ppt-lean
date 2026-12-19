# Can a moving cut force the square identity?

2026-12-19 · Codex · Full $P$ applications. All new proofs are **[proof-review]**.
The audit of the input theorem is in [Wall-Offset-Audit](Wall-Offset-Audit.md).
Throughout, $K$ is a **fixed number field**. It can already contain nonsolvable
constants acquired by the toolkit.

**Main result.** Sections 6–7 force an exact square norm by constructing
one complete orbit of $4n$ auxiliary shifts. The individual square identity
fails at every shift, even over the solvable closure of the auxiliary
splitting field. The odd-degree example detects the failure on a pair of
target roots modulo seven. Sections 2–5 give an independent finiteness
theorem for fixed drawings. No general construction of the individual
square, or obstruction to the entire toolkit, follows.

## 0. Construction attempted and relevance gate

Try drawing a fixed auxiliary curve with many real intersections, varying a cut
$t\in K$ and using a value $z$ at one intersection. The intended output is
$$
 v^2=b(X-z)\pmod f,\qquad b\ne0. \tag{1}
$$
All conjugates of a high-degree successful $z$ would give the forms needed by
[Wall-Offset-Ampleness](Wall-Offset-Ampleness.md) §§1–3 when the data are available
over a normal constructible field. Two natural sources are the parallel cuts of
an arbitrarily long offset construction and the many real branches of a tilted
Chebyshev polynomial. We allow rational expressions in the intersection data.
We do **not** require a fixed formula for $v$.

**Test.** Can even infinitely many of the cuts work, picking just one successful
root each time? If the answer is yes this gives a supply of shifts. If the answer
is no it rules out forcing (1) throughout an interval, on an infinite subsequence,
or by repeating the same sweep to get arbitrarily many shifts. The key potential
failure in proving finiteness is a component of genus zero or one parametrizing
just a *subset* of the sheets with lifts. Below I test this first by local
ramification, then independently by computing the genera for polynomial cuts.
The exact checks at the end probe the branch counts, norm and offset application.
They could invalidate the corresponding formulas.

**Scope.** Neither finiteness theorem excludes one exceptional input, even of
very high output degree. Neither asserts a numerical limit independent of the
drawing. Theorems 1 and 2 do not assume that a root is missing from $P$.
They concern (1) with coefficients in the field of an auxiliary point. Section 1
explains when this condition is automatic even for witnesses elsewhere.

## 1. What the coefficient restriction really costs

Take $f\in K[X]$ separable of degree $n\ge5$, with roots $\alpha_i$. Let $C_f$
be the smooth projective curve of [Wall-Offset-Ampleness](Wall-Offset-Ampleness.md)
§3 and $\pi:C_f\to\mathbb P^1_z$ its parameter map. Its fibres away from the
$\alpha_i$ are torsors under the group of projective sign changes
$\{\pm1\}^n/\{\pm(1,\ldots,1)\}$ over algebraically closed constants.
Each branch inertia flips exactly one coordinate, acting without a fixed point.

For an auxiliary point $p$ put $J=K(p)$ and take $z\in J$. Success means a
$J$-point of $C_f$ above $z$. Let $B$ be a quadratically closed algebraic field
containing $J$ in which $f$ stays irreducible. Two $B$-points over $z$ have
quotient with scalar square in the field $B[X]/f$, hence the same projective
coordinates. To descend, uniqueness alone needs care for a nonnormal $B$.

**Precise descent condition.** It suffices that $B/J$ be Galois, or that
$B$ contain the normal closure over $J$ of the proposed projective point.
In that case every $J$-conjugate lies in $B$ and uniqueness gives descent.
Without this extra condition we only count witnesses defined over $J$.
For $K=\mathbb Q$, $B=\mathbb Q^{\rm solv}$ and $f$ with group containing $A_n$,
descent is automatic. It is automatic also for a normal quadratically closed
auxiliary field built using previously obtained nonsolvable constants if $f$
is still irreducible over it. We make no normality assertion for $P(i)$.

The use of nonsolvable normal fields is genuine. For example, adjoin **all**
roots of any collection of totally real polynomials over $\mathbb Q$ whose
roots are available in $P$, then take the solvable closure of that compositum.
The result is normal over $\mathbb Q$ and lies in $P(i)$. Indeed $P(i)$ contains
all complex radicals by polar coordinates, real radicals and division of an
angle using sine, cosine and an inverse on a suitable interval. Only the
algebraic output coordinates need belong to $P$. This uses the full operations
of `Pptc/Defs.lean`. The closure is stable under complex conjugation. For a
rational $f$ the proof of Theorem A there works over this field by taking its
real part in place of $L$. As before, the high-degree threshold concerns degree
over $\mathbb Q$ for a rational target.

## 2. Ramification test for an arbitrary fixed curve

**Theorem 1.** Let $X$ be a smooth projective geometrically integral curve over
$K$, and let $R,z:X\to\mathbb P^1$ be nonconstant maps over $K$. Suppose at
least **five distinct values** $t_i$ over algebraically closed constants have
both properties below.

1. $R$ is unramified on the entire fibre over $t_i$.
2. At some $p_i$ over $t_i$, $z(p_i)$ is a root of $f$ and the local degree of
   $z$ at $p_i$ is odd.

Then only finitely many $t\in\mathbb P^1(K)$ have **any** $p$ above them with
a point of $C_f(K(p))$ above $z(p)$. There is no bound on the degree of $R$ and
no hypothesis on the Galois group of $R$ or irreducibility of its special fibres.

*Proof.* Delete the finitely many bad values of $t$ for the two finite covers
$X\to\mathbb P^1_t$ and $Y=X\times_z C_f\to X$, including the five test values.
Over the remaining open set, for each $1\le b\le\deg R$ form the finite étale
cover of choices of

* an unordered subset of $b$ distinct sheets of $X$,
* one lift to $Y$ for each selected sheet.

For example take the $b$-fold fibre product of $Y$ over the open set, remove
tuples with repeated $X$-coordinates and divide by permutation of the entries.
These operations on finite étale covers amount to the indicated operations on
finite permutation sets. A successful $p$ and a $K(p)$-rational lift supply a
$K$-point here. Take the entire Galois orbit of $p$ with its transported lifts.
**No lifts on other orbits are needed.**

Forget the lifts. On any geometric component $T$ of the subset cover, the
subsets above a general $t$ collectively contain every sheet. Indeed their union
is nonempty and invariant under the transitive geometric monodromy of $X$.
This remains true at $t_i$ by unramifiedness of the whole $X$-fibre. Thus there
is a point of $T$ above each $t_i$ whose subset contains $p_i$. Use smooth
projective completions throughout. At each of these five points the local
monodromy on the selected lifts has no fixed point. The underlying sheets are
fixed individually, and on the $p_i$ entry an odd power of a single flip
acts. Changes on other entries cannot compensate for a change at that entry.
The same is true on every connected component of the lift cover over $T$.

For such a component $U$ of degree $d$ over $T$, Riemann–Hurwitz now gives
$$
 2g(U)-2\ \ge\ d(2g(T)-2)+5d/2\ \ge\ d/2>0.
$$
Each of the five fibres has all local degrees at least two. Hence every
geometric component has genus at least two. After one finite extension of
$K$ all finitely many components are defined and geometrically integral.
[Faltings's theorem](https://www.cambridge.org/core/books/abs/mordell-conjecture/proof-of-faltingss-theorem/F57D9BD62F84A4C9A128C87C19D9C9DE)
on each leaves finitely many rational points. Restoring the deleted finite
set proves the assertion. $\square$

## 3. Actual offset drawings, with unboundedly many terms

**Corollary 1.** Use real constants in $K\cap P$. On the slope line $u$ take
any finite list of the distinct positive definite forms from
[Wall-Offset-Ampleness](Wall-Offset-Ampleness.md) §1, including
$Q_0=1+u^2$. Write $X$ for the smooth model with $w_j^2=Q_j(u)$.
The curve is geometrically integral by the separate simple zeros. On it let
$$
 W=G(u)+\sum_{j>0}d_jH_j(u),\qquad N=(u,-1)/w_0.
$$
Take $z=u$ and cut $W+rN$ by lines $R=\ell(W+rN)=t$, where $\ell$ is a
linear functional. If no root of $f$ is a zero of the $Q_j$, then for a
generic rational direction $\ell$ and every sufficiently large integer $r$
only finitely many $t\in K$ succeed in Theorem 1. Generic here excludes a
finite set of directions. In particular an arbitrary number of extra
offsets does not make a repeatable supply by these parallel cuts.

*Proof.* Choose one $p_i$ over each $\alpha_i$. The slope has local degree
one there. On the projective unit circle, the map $N$ from $X$ is unramified
there since the slope is recovered as $-N_x/N_y$. Its only possible other
ramification comes from the other $Q_j$, so the points $N(p_i)$ are not
branch values of $N$. They are distinct and finite. For a generic $\ell$,
the parallel lines through them are not tangent there and avoid all other
branch values of $N$ and all images of poles of $W$. In fact no pole of $W$
maps to one of the chosen points, since its slope is infinite or a zero of
some $Q_j$. Avoid also the directions giving coincident levels. Thus
$V=\ell(N)$ has distinct regular levels $V(p_i)$, disjoint from the poles
of $U=\ell(W)$.

For fixed $i$ the zeros of
$U-U(p_i)+r(V-V(p_i))$ are simple except for finitely many $r$.
At a common zero the second summand has simple zero before multiplication
by $r$, so there is at most one bad $r$ there. Elsewhere a multiple zero
requires a critical value of $-(U-U(p_i))/(V-V(p_i))$. If the quotient is
constant, exclude just that constant. Exclude also the finitely many
cancellations of principal parts at poles. Finally $R(p_i)$ are pairwise
distinct except at finitely many $r$. Apply Theorem 1. $\square$

**Toolkit endpoint.** The extra circle can be added first, as in Lemma 1
of the offset construction, retaining it for this sweep. Work on a small
regular arc with rational endpoints. Large $r$ makes all intermediate
velocities regular there. Given an isolated crossing $D=(W+rN)(u)$ on
such an arc, one can read the slope even when $D$ has no rational inverse
parametrization. Start with an additional positive circle displacement
$\rho N$, subtract it last and intersect the preceding arc with the circle
about $D$ of radius $\rho$. The isolation and recovery proof in §1 there
uses only isolation of the first cut, so also applies to $\ell$. The
$w_j$ of the drawn real sheet are then the positive square roots. Theorem 1
counts **all** geometric sheets and hence bounds this subset. No new graph
primitive is needed. These choices are for constructing the auxiliary
data only. They do not insert a target root as a drawing constant.

## 4. Polynomial engines, including exceptional directions

**Theorem 2.** Suppose $R(x)\in K[x]$ has degree $m\ge7$, with simple
critical points and pairwise distinct finite critical values. Use $z=x$.
If the $R(\alpha_i)$ take at least five distinct values then only finitely
many $t\in K$ have **any** root $x$ of $R(x)=t$ with (1) over $K(x)$.
The $R(\alpha_i)$ may even be critical values. No assumption on the
permutation group of $f$ is needed.

*Proof.* Omit finitely many bad fibres, and write $b$ for the degree of
the chosen root over $K$. Over algebraically closed constants the finite
branch permutations of $R$ are $m-1$ transpositions. They generate the
whole monodromy since the infinity permutation is their inverse product.
Transitivity makes the graph on these transpositions connected, hence the
group is $S_m$. The cover of $b$-subsets is geometrically connected.

For $2\le b\le m-2$ put $D=\binom mb$. Each transposition contributes
$\binom{m-2}{b-1}$ to ramification. Write $c$ for the number of cycles
of the $m$-cycle on these subsets. Orbit lengths are at least
$m/\gcd(m,b)$ since the stabilizer acts freely on the selected letters.
Thus for the subset curve
$$
 2g-2=(m-1)\binom{m-2}{b-1}-D-c
 \ \ge\ D\left(\frac{b(m-b)-\gcd(m,b)}m-1\right)>0.
$$
Indeed after replacing $b$ by the smaller of $b,m-b$, the numerator
$b(m-b)-\gcd(m,b)$ is at least $b(m-b-1)\ge2(m-3)>m$.
The chosen orbit supplies a $K$-point of this curve. Faltings suffices
even before asking for (1). For $b=1$ use Faltings directly on $C_f$.

For the two large orbits let $g$ be the monic polynomial of the selected
orbit. In the fixed splitting field $N_f$ of $f$ over $K$ we must have
$$
                    g(\alpha_i)g(\alpha_j)\in N_f^{\times2}. \tag{2}
$$
Indeed (1) gives a square root of
$(\alpha_i-x)(\alpha_j-x)$ by $v(\alpha_i)v(\alpha_j)/b_0$,
where $b_0$ denotes the nonzero scalar in (1). Multiply over the $K$-embeddings
of the auxiliary field, holding $\alpha_i,\alpha_j$ fixed. This is the norm
in the finite étale algebra $N_f\otimes_K K(x)$, so intersections of the
two fields cause no issue.

For $b=m$, $g=(R-t)/\operatorname{lc}(R)$. Conditions (2) give a point
over $N_f$ on the projective sign cover of $t$ for five distinct constants
$R(\alpha_i)$. Indeed all ratios are squares. Its genus is five by the
formula in the offset paper. This leaves finitely many $t$.

For $b=m-1$ the omitted root $a$ is rational over $K$, $t=R(a)$, and
$$
 g(\alpha_i)=
 \frac{R(\alpha_i)-R(a)}{\operatorname{lc}(R)(\alpha_i-a)}.
$$
Choose two indices with distinct images. Each polynomial on the right
in $a$ has at least $m-3$ simple roots. A fibre has at most one double
root, and division can remove at most one simple root. Their zero sets
are disjoint. Thus (2) gives a point on a double cover of the $a$-line
with at least $2(m-3)\ge8$ branch points, of genus at least three.
Faltings again proves finiteness. $\square$

**Direct alternative [proof-review].** If $f$ stays irreducible over
$k=K^{\rm solv}$, take $R$ real over $K\cap P$ and a real target $s$.
All values $R(\alpha_i)$ are conjugate over $k$. Either there are at least
five distinct ones, or $R(s)\in k$, since no degree two through four
extension of $k$ exists. When $K\subset P(i)$, $k\subset P(i)$.
If $R$ is a legal engine at the target, the latter case **already acquires
$s$** by solving $R(x)=R(s)$ with the available constant. This is an
existence argument. The constant in the latter case can be specified by
solvable data over $K$, independently verified by evaluation modulo $f$.

For example take $R=T_m(x)+c x$, $0<|c|<1$ rational. Affinely rescale the
real target into $(-1,1)$ first if needed, transforming $f$ with it.
For $|c|+|t|<1$ alternating signs at $\cos(j\pi/m)$ give one root in each
of the $m$ intervening intervals. All are available by the cosine engine
in `notes/algebraic/ledger/FRONTS/engines-and-ppt-primitives.md` §1.1
and `Pptc/Defs.lean`. A generic small rational $c$ gives simple critical
points and distinct critical values. At $c=0$ the interior extrema are
simple, and the derivatives of their perturbed values with respect to $c$
are the distinct original abscissae. Algebraicity of the exceptional set
then leaves finitely many bad $c$. The same proof applies to
$R=x^m+cx$, $c\ne0$, with all real roots allowed by the trinomial engine
(`Pptc/Taylor/Engine.lean`). Here the critical points satisfy
$x^{m-1}=-c/m$ and the values are $(1-1/m)cx$.

In particular one may take $K=\mathbb Q$, allow the solvable closure of the
compositum of the splitting fields of **all** the rational totally real
fibres in the indicated interval, and ask for (1) over this larger field.
If $f$ stays irreducible there, §1 and Theorem 2 apply. If $f$ has group
containing $A_n$ over $\mathbb Q$, the image of the absolute Galois group
of this normal field is either $A_n$ or trivial, by simplicity and the
discriminant. In the trivial case every target root is already available
in $P(i)$. In the other case only finitely many cuts succeed. This use of
normality is restricted to the explicitly described field.

## 5. Can rational combinations of all the offset coordinates evade the test?

**Lemma 3 (odd contact).** Let $k=K^{\rm solv}$ and let $X$ be a smooth
projective geometrically integral curve over $K$ with all geometric
$2$-power torsion of its Jacobian rational over $k$. Suppose $f$ has
a root outside $k$. For **every** nonconstant $z\in K(X)$, over each
root in its orbit under $\operatorname{Gal}(\bar K/k)$ there is at least one
point of odd local degree for $z$.

*Proof.* Denote the orbit by $A$, of size $q\ge5$, and its monic polynomial
by $h$. Suppose one of these fibres is entirely even. By conjugation all
are. The functions
$$
                   (z-\alpha_i)/(z-\alpha_j),\qquad i,j\in A
$$
have even divisors. Their classes modulo squares give elements of
$\operatorname{Pic}^0(\bar X)[2]$ by taking half the divisor. The map
on even-divisor square classes is injective since a function with zero
divisor on a projective curve is constant, and the constants here are
algebraically closed.

These classes are $c_i+c_j$, where $c_i$ uses a fixed denominator index.
Galois acts trivially on the torsion, so $c_{\sigma i}-c_i$ is independent
of $i$ and defines a homomorphism into a finite elementary abelian group.
This homomorphism vanishes because $k$ has no quadratic extension.
Transitivity gives equality of all $c_i$. Thus all ratios are squares in
$\bar K(X)$. Choosing their roots gives a nonconstant morphism
$F:\bar X\to C_h$ over the $z$-line as in the offset paper §3. The different
choices differ by projective sign changes. We need **no** descent of $F$.

Here is the contradiction. For every four-element set $I\subset A$, there
is a quotient of $C_h$ of genus one,
$$
                    E_I:\quad y^2=\prod_{i\in I}(z-\alpha_i).
$$
Indeed multiply the four normalized coordinate roots, clearing the common
denominator. The sign group acts on the pullback of the rational $2$-adic
Tate module of $\operatorname{Jac}(E_I)$ by the character
$\epsilon\mapsto\prod_{i\in I}\epsilon_i$. The hyperelliptic involution
acts as $-1$ on degree-zero divisor classes, since a point plus its
involute is a fibre. This subspace is nonzero. For every finite map of
smooth projective curves pullback followed by norm is multiplication by
the degree, so pullback is injective on rational Tate modules. Distinct $I$
give distinct characters, hence distinct subspaces, still distinct after
pullback by $F$. Yet Galois sends the subspace for $I$ on $X$ to that for
$\sigma I$ because the possible change of $F$ by a sign preserves each subspace.
All the torsion on $X$ is fixed, so all four-element sets must be fixed,
contrary to transitivity with $q\ge5$. $\square$

Here the rational $2$-adic Tate module means the inverse limit of the
$2^a$-torsion groups under doubling, tensored with $\mathbb Q_2$.
The elementary torsion facts also follow over $\mathbb C$ by writing a
genus-$g$ Jacobian as a complex torus with lattice of rank $2g$. See
[Milne, Abelian Varieties](https://www.jmilne.org/math/CourseNotes/AV110.pdf).

**Why the torsion hypothesis holds for the offset curve.** For the $X$ of
§3 all branch values of $u$ lie in $k$. Its group consists of independent
signs on the $w_j$. The Jacobian is isogenous over $k$ to the product
of the Jacobians of
$$
              y^2=\prod_{j\in J}Q_j(u),\qquad J\ne\varnothing.
$$
For completeness, the sum of the pullbacks is an isogeny. On rational
Tate modules decompose by the sign characters. The trivial space is zero
because the quotient is a line. For any subgroup, pullback of the quotient
is exactly its invariant space by the norm identity in the other order
(sum over the subgroup). Taking kernels of the nontrivial characters gives
all summands. Full rank on Tate modules implies an isogeny by the dimension
of the kernel and image.

Each factor has rational $2$-torsion over $k$. Its $2g+2$ branch points
are rational, and differences of ramification points generate. In detail
even subsets of the branch points give the sums of the corresponding
ramification points minus half the subset size times a fibre. Doubling is
principal. Only the empty and full subsets give zero, since the product
of the corresponding linear factors is square in the quadratic function
field precisely when its class on the line is trivial or the full
radicand. This gives $2^{2g}$ distinct classes. The kernel of reduction
from invertible matrices modulo $2^a$ to matrices modulo $2$ is a
$2$-group by the successive congruence filtration. Since $k$ has no
nontrivial finite solvable Galois extension, all higher torsion is fixed.
The isogeny transfers triviality on rational Tate modules to $X$, hence
also on integral Tate modules and their reductions.

**Corollary 3.** On the offset curve of §3, allow **any** fixed nonconstant
rational expression $z$ in the slope and all radicals, defined over $K$.
If $f$ has a root outside $K^{\rm solv}$, Theorem 1 applies to the input
sweep $R=u$. Indeed the odd points from Lemma 3 cannot lie over
$u\in\mathbb P^1(k)$, as all points over such a slope have coordinates
in $k$. Their slope values therefore have at least five distinct
conjugates over $k$, and avoid all branch values of $u$.

It also applies to the generic **output cuts** $R=\ell(W+rN)$ in §3.
Pick one such odd point and conjugate it to get five with distinct slopes.
None has slope at infinity or at any radical zero. The regular-level
argument in §3 works unchanged. This rules out rescuing the generic sweep
by any fixed rational postprocessing of the available coordinates.
An arbitrary new intersection depending on those coordinates is outside
this corollary.

## 6. Forcing a single high-degree candidate by design

Finiteness does not decide a single input. Here is a direct attempt to make
(2) automatic at a single input, together with an obstruction which persists
even after *all* the auxiliary roots and their solvable closure are available.

**Theorem 4 [proof-review].** For every positive multiple $n$ of $12$ there
are infinitely many pairs of rational polynomials $f,g$ of degrees $n,4n$
with the following properties. Write $f_0,g_0$ for their monic forms.

1. $f$ has a real root and Galois group $S_n$. The polynomial $g$ is
   irreducible, and all its roots are purely imaginary with coordinates
   obtainable by the full toolkit.
2. The norm over **all $4n$ shifts** is forced, even before taking pair
   products. In $\mathbb Q[X]/f$ one has $g_0(X)=w(X)^2$ with an explicit
   $w$. Thus the single orbit has more than enough shifts and passes
   (2). No real embedding of a shift field can obstruct (1).
3. Let $B$ be the solvable closure of the splitting field of $g$.
   Then $B\subset P(i)$, $f$ remains irreducible over $B$, and
   **no** root $z$ of $g$ admits (1) even over $B$.

This excludes the implication from a designed square norm to the desired
identity. The conclusion concerns these auxiliaries. It gives no example
of a number outside $P$.

### Construction

For rational $a,c$ set
$$
\begin{aligned}
 f(X)&=T_n(iX)-aX,\\
 g(X)&=T_{4n}(iX)+8(1-2c)a^2 X^2+8c^2-1 .
\end{aligned}
$$
Both polynomials are rational because the Chebyshev orders are even,
and their leading coefficients are $2^{n-1},2^{4n-1}$ since $4\mid n$.
Use $3n<a<4n$ and $0<c<1/2$ close enough to $1/2$ that
$8c^2-1-8(1-2c)a^2>-1$. Also impose the open $7$-adic conditions
$$
                        a\equiv3,\qquad c\equiv6\pmod7
$$
on $7$-integral rationals. The Galois conditions below can be imposed
simultaneously.

We have $f(0)=1$ and $f(1/n)=\cosh(n\operatorname{arsinh}(1/n))-a/n<0$.
This is an evaluation for the sign proof only. No hyperbolic curve is drawn.
At $X=iu$ the auxiliary polynomial becomes
$$
 g(iu)=T_{4n}(u)-8(1-2c)a^2 u^2+8c^2-1.
$$
The perturbation has absolute value strictly below one on $[-1,1]$,
so alternating signs give $4n$ distinct real $u$. More explicitly this is
$H(T_2(u))$, with
$$
 H(Y)=T_{2n}(Y)-4(1-2c)a^2(Y+1)+8c^2-1.
$$
All its roots $Y$ lie in $(-1,1)$. Solve the cosine equation for each $Y$
and take $u=\pm\sqrt{(Y+1)/2}$. This is precisely the Chebyshev engine
used in §4, followed by positive radicals. The endpoint has frequencies
$2n,1,0$ and the auxiliary uses no polynomial-graph primitive of high
degree. Adjoining all such $iu$ and then solvable extensions stays in
$P(i)$ by §1.

Now $T_{4n}=8T_n^4-8T_n^2+1$. Substituting $T_n(iX)=aX$ gives the
promised exact identity
$$
       g_0(X)\equiv \big[2^{2-2n}(a^2 X^2-c)\big]^2\pmod f. \tag{3}
$$
The degree, all-root availability and shift-side norm were engineered
together. The remaining issue is what happens at **one** shift.

### Why the obstruction survives the auxiliary field

First take independent variables $a,c$. Over algebraically closed constants
the rational function $T_n(y)/y$ has transitive monodromy of degree $n$.
The pole orders $n-1,1$ give an $(n-1)$-cycle and hence double transitivity.
The finite critical points are the zeros of $yT_n'-T_n$, away from $0,\pm1$
and the zeros of $T_n$. They are simple by
$(1-y^2)T_n''=yT_n'-n^2T_n$. At a critical point with value $v$,
the identity $(1-y^2)(T_n')^2=n^2(1-T_n^2)$ gives
$$
                         v^2=n^2/(1+(n^2-1)y^2).
$$
Thus equal values require equal $y^2$, and opposite arguments have opposite
nonzero values. A simple isolated critical value supplies a transposition.
Double transitivity gives all transpositions. Changing variable by $i$ and
scaling the parameter does not change geometric monodromy, so the generic
group of $f$ is $S_n$.

The two lower coefficients $p,q$ in $H=T_{2n}+pY+q$ are algebraically
independent. Indeed $q-p=8c^2-1$, then $p=-4(1-2c)a^2$, giving a tower of
quadratics in reverse. Over $\mathbb Q(p,q)$ the generic group is $S_{2n}$
by the simple-critical-value argument of §4 with parameter $q$. The
group over $\mathbb Q(a,c)$ still contains $A_{2n}$ since passage to the
normal closure of the quadratic tower is solvable. Also $g$ is irreducible
over $\mathbb Q(a,c)$. Regard it as a quadratic in $a$ over $\mathbb Q(c,X)$.
Its required square has simple zeros at the roots of $T_{4n}(iX)+8c^2-1$,
which are simple for generic $c$. The two coefficients are coprime in
$\mathbb Q(c)[X]$ since the constant term at $X=0$ is $8c^2$.
Gauss's lemma in the two orders proves the assertion.

Use [Hilbert irreducibility with weak approximation, Serre, Topics in
Galois Theory, §§3.3–3.5](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf)
for the compositum of the generic splitting fields. In detail, exclude
the thin set of group drops. By Theorem 3.5.3 its image misses an open
set at some finite list of places away from infinity and $7$. Combine
that open set with the two prescribed ones by weak approximation on
the affine plane. Off the branch locus
the specializations preserving the generic permutation action meet the
real and $7$-adic open sets above, with infinitely many rational choices.
Thus $f,g,H$ simultaneously have the asserted group and irreducibility
properties.

The splitting field of $g$ is obtained from that of $H$ by square roots
and possibly $i$. Its only possible nonabelian simple composition factor
is $A_{2n}$. This remains so for any finite Galois subextension of
$B/\mathbb Q$, by first taking its compositum with the splitting field
of $g$. The latter step over that splitting field is solvable. The field
$B$ is normal over $\mathbb Q$. The image over $B$ on the roots of $f$
therefore contains $A_n$, since otherwise a quotient of $S_n$ with
composition factor $A_n$ would occur in the intersection. In particular
$f$ is irreducible over $B$. By §1 any projective solution at a shift $z$
over $B$ would already be defined over $\mathbb Q(z)$.

### The opposite norm

If (1) holds over $J=\mathbb Q(z)$, taking the norm from $J[X]/f$ to $J$
shows that **$f_0(z)$ must be square in $J$**, because $n$ is even.
This is the opposite direction from (3).

In $\mathbb F_{49}$ take $i^2=-1$, $d^2=-2$ and $u=i+d$. Both $i,d$ are
negated by the seventh power. Thus $u^6=-1$, $u^{12}=1$, and
$u^{-1}=i-d$. Since $12\mid n$, the Laurent expression for $T_n$ gives
$T_n(i)=T_{4n}(i)=1$ and $T_{4n}'(i)=0$ modulo $7$. The denominator
$u-u^{-1}=2d$ is nonzero, so the derivative assertion also holds when
$7\mid n$. The two congruences on $a,c$ now give
$$
 g(1)\equiv0,\qquad g'(1)\equiv16(1-12)\cdot9\ne0,\qquad
 f_0(1)\equiv(1-3)/2^{n-1}\pmod7.
$$
The last value is nonsquare since $2$ is square and $-1$ is nonsquare
modulo $7$. Hensel gives a root near $1$ in $\mathbb Q_7$. By irreducibility
**every** abstract shift field $J$ admits the embedding taking its marked
root to this root. Its $f_0(z)$ is a unit with nonsquare residue, a
contradiction. The residue calculation is made only after descent to $J$.
The larger $B$ itself contains square roots of all its elements. $\square$

**Consequence for construction.** Passing the norm over the auxiliary
roots, even by a polynomial identity with a complete constructible orbit
of size $4n$, does not force the desired square. This example does not
decide sufficiency of both norms. For even $n$ the opposite norm is a
cheap first rejection test before the unordered-pair square test. The
opposite norm obstruction uses odd residue characteristic and would be
lost by testing just in the solvable closure.

## 7. Test in odd degree, where the opposite norm cannot reject the shift

**Uniform test.** The parity argument in §6 leaves open whether engineering
(3) could suffice in odd degree. Try
$$
 f=T_n(iX)/i-a(1+2X^2),\qquad
 g=T_{4n}(iX)-8(1-2c)a^2(1+2X^2)^2+8c^2-1.
$$
Now $T_n(iX)^2=-a^2(1+2X^2)^2$ modulo $f$, giving the same forced
square with $a^2 X^2$ replaced by $-a^2(1+2X^2)^2$. Again $g(iu)$ is
a tilted Chebyshev polynomial, this time in $T_4(u)$. Test whether a
single residue class of $n$ allows a prime with a simple root $z$ of $g$
and simple roots $r,s$ of $f$ for which $(r-z)(s-z)$ is nonsquare.
Such a prime would defeat (1) in a whole progression, assuming the group
argument below. Failure to find one would leave the implication for
this family undecided. This is a test of the proposed implication for all
odd degrees, independent of any membership claim for one field.

For $n$ odd the function $T_n/T_2$ has poles of orders $n-2,1,1$.
For $n\ge5$ this forces primitivity. A block containing a fixed letter
of the long cycle must be invariant under it. A proper nonsingleton block
would have size two, impossible since its size divides $n$. It therefore
suffices to show that a finite branch permutation is a transposition.
At a critical point $y$ with value $v$, write $D=T_2(y)$. The Chebyshev
identities give $v^2=n^2/(4+(n^2-4)D^2)$. At two critical points with
the same value the arguments are opposite or their squares sum to one.
In the latter case the squares of their $T_n$ values sum to one, which
forces $T_n(y)^2=1/2$. The details and the arithmetic test follow below.

**Theorem 5 [proof-review].** For every $n>1$ with $n\equiv1\bmod336$,
the three conclusions of Theorem 4 hold for infinitely many rational
pairs $a,c$ in this odd-degree family. In particular the shift-side
norm and the scalar class specified by the target-side norm together
do not suffice. The single odd-degree square test in
[Wall-Offset-Ampleness](Wall-Offset-Ampleness.md) §5 fails.

*Proof.* Complete the critical-point argument first. The polynomials
$T_n$ and $T_2$ have no common zero. No finite critical point lies at
$\pm1$ by the endpoint derivatives, or at a zero of $T_n$ by simplicity.
The derivative numerator $T_n'T_2-T_n T_2'$ has simple zeros, since at
such a zero its derivative times $1-y^2$ is $(4-n^2)T_n T_2\ne0$.
Opposite arguments give opposite nonzero values. In the remaining case
$y'^2=1-y^2$, the identity $T_n(y')^2=1-T_n(y)^2$ follows by the sine
and cosine addition formula for odd $n$, hence holds algebraically.
The forced value $T_n(y)^2=1/2$ would imply
$$
                     4D^2=16/(n^2+4).
$$
But writing $y=(u+u^{-1})/2$ gives $u^{4n}=-1$ in this case, so
$2D=u^2+u^{-2}$ is an algebraic integer. Its square cannot be that
nonintegral rational. Thus all finite branch values are simple and
distinct. A primitive group containing a transposition is symmetric,
since the connected components of the graph of its conjugate pairs
form a block system. This proves the generic $S_n$ claim for $f$.

Take $0<a<1$, $0<c<1/2$ sufficiently close to $1/2$ as in §6.
The target has a real root by odd degree. All the shifts are purely
imaginary, with $g(iu)=H(T_4(u))$ for
$$
                H(Y)=T_n(Y)-4(1-2c)a^2(Y+1)+8c^2-1 .
$$
The same alternating-sign argument gives $4n$ distinct roots on the
$u$-line. Solve $H$ by cosine and invert $T_4$ by two successive
inversions of $T_2$. The monic norm identity is
$$
             g_0(X)\equiv[2^{2-2n}(a^2(1+2X^2)^2+c)]^2\pmod f.
$$
Irreducibility of $g$ over $\mathbb Q(a,c)$ follows by the same quadratic
argument as in §6. At $1+2X^2=0$ the constant coefficient in $a$ is
$-2+8c^2$, nonzero generically.

**Independence needs a different proof here**, since $H$ and $f$ now
have the same degree. The generic group of $H$ contains $A_n$ over
$\mathbb Q(a,c)$ by the two-parameter argument of §6. Over
$\overline{\mathbb Q(a)}(c)$ the group is normal in the generic group
and still nontrivial. In fact $H$ has no root rational in $c$ over these
constants. A pole at infinity of order $d\ge1$ would give the unique
highest order $nd>\max(1+d,2)$, and without a pole the term $8c^2$
alone has order two. Thus this normal subgroup contains $A_n$.
It fixes all roots of $f$ since those depend only on $a$.

In the joint splitting field of $f,H$, the image on $H$ of the kernel
on $f$ therefore contains $A_n$. The intersection of the two splitting
fields has degree at most two, so the image on $f$ of the kernel on $H$
also contains $A_n$. Hilbert irreducibility applied to the **joint**
splitting field including $g$ preserves this statement as well as
irreducibility of $g$. After specialization, adjoining the roots of $g$
over the splitting field of $H$ costs only a solvable extension by the
$T_4$ formula. Thus $A_n$ on $f$ survives the further solvable closure
$B$ as well. Descent to $J=\mathbb Q(z)$ follows exactly as in §6.

Impose $a\equiv2,\ c\equiv5\bmod7$ along with the real conditions.
At the residues used below, the argument $y=iX$ satisfies $y^2\ne1$.
For $y\in i\mathbb F_7$, both $y$ and a square root of $y^2-1$ lie
in $\mathbb F_{49}$. Thus $u=y+\sqrt{y^2-1}$ has order dividing $48$.
Since $336=7\cdot48$, the values and derivatives of $T_n,T_{4n}$
there agree with those of $T_1,T_4$ modulo $7$. This uses
$T_m'(y)=m(u^m-u^{-m})/(u-u^{-1})$. Direct substitution gives
$$
  g(4)=0,\quad g'(4)=4,\qquad
  f(3)=f(6)=0,\quad f'(3)=5,\quad f'(6)=2 \pmod7 .
$$
Choose the embedding of $J$ into $\mathbb Q_7$ taking $z$ near $4$,
and lift both target roots $r,s$ near $3,6$ by Hensel. Then
$$
                    (r-z)(s-z)\equiv(3-4)(6-4)=5\bmod7
$$
is a nonsquare unit. Evaluating (1) at $r,s$ would make this product
a square by division by the square of the common scalar. No embedding
of the *whole* target splitting field is needed. This proves the claim
for every auxiliary root, by irreducibility of $g$. $\square$

**What is and is not forced.** For odd $n$ the target norm determines
the only possible scalar class, so no further scalar choice can repair
this pair. The failure occurs before any global point-existence
conjecture. It does not prove failure for all other shifts of the same
target. Nor does it address witnesses acquired by adjoining the target
itself to the auxiliary field.

## 8. Scope over the full toolkit and verification

**Persistence [proof-review].** In both families let $D$ be *any* normal
algebraic extension of $\mathbb Q$ in $P(i)$ containing the chosen shift
and let it be closed under square roots. If it acquires (1), then it already
contains the full splitting field of $f$. Indeed otherwise its Galois image
on $f$ is a nontrivial normal subgroup of $S_n$ and contains $A_n$. Invoke
the descent in §1 and the same contradiction over $\mathbb Q(z)$. Thus
adding further normal auxiliary fields cannot turn **these** candidates
into a first acquisition of the target. We cannot apply this argument to an
arbitrary nonnormal intermediate field of the toolkit.

**Verification [exact].** All six groups of checks in
`notes/algebraic/scripts/WALL_offset_sweeps.py` passed. They test the action
on selected lifts and five regular fibres of an actual offset, the subset
ramification counts, the étale product formula, both polynomial norm
identities and Chebyshev readouts, and the two modular obstructions. The
recurrence for values and derivatives modulo $7$ checks full periods, so
the residue tests apply to the progressions. This does not computationally
verify Hilbert irreducibility, Faltings, the torsion argument or the
paper's generic monodromy proofs.

**Result for the original question.** The full toolkit supplies the auxiliary
orbits above, with the right size and an exact norm identity. To obtain
an actual square by this route one would have to control the products at
individual pairs of target roots. The examples distinguish this from control
of the product over all auxiliary roots. Neither this test nor the finiteness
argument rules out a different, specially chosen orbit for the same $f$.
No closure result for $P$, $M_8$ or $M$ is claimed.
