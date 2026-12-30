# Choosing the rotations for a length mark

2026-12-28 UTC · Codex · full $P$ · [proof-review]

**Result.** For a fixed phase the number of candidate orientations
is finite and effectively bounded even with no limit on the number of offsets.
This holds for two different kinds of input settings below. In
both, the weights, length levels and reference arcs can use the
entire real solvable closure of the ground field. The procedure
decides the stated *class of marks*. It does not decide membership
in $P$. In the number-field setting [§8](#8-allowing-a-freely-chosen-projective-coordinate)
also allows the target to undergo an arbitrary projective change
over the given field, chosen as part of the search.

## 0. Test before computing

Start with a prescribed totally real $S_n$ target $t$ over a
number field $F$ of available algebraic data, $n\ge11$.
Take $\theta=\arctan t$. In [Paired lengths §10](PAIRED-LENGTHS.md)
the axis ratio and the finite list of normal rotations were
given. Try to decide the existence of a successful mark over
$F$ when **all** those settings and even the number of offsets
are free. The intended operation is the normal recovered from
the marked arc and its unit offset, by two boxes. No snapping.

**Proposed argument.** Pass the first-kind group relations to
Galois sign components. Either a moving term is torsion, or
some two elliptic radicals have the same square class, or
one class is trivial. The first outcome should be impossible
for a new alternating section. The others would give a product
of two positive quadratics square at $t$, at least up to a
scalar. The quadratics split over $F(i)$ when the axes and
rotations are defined over $F$. For each of the four branch
points, count the primes where it meets a conjugate of $t$.
A simple meeting must coincide with a second branch point
modulo that prime. Try to pay for every such coincidence by
a pairwise difference. A positive height gap using the
external effective truncated Vojta theorem on the line would
give a finite search, independent of the number of arms.
If the gap disappears, identify which field or collision
incurs the loss. Check whether taking traces permits arbitrary
previously available reference arcs of the same ellipse.

Test the square-class action on Jacobi triples, reconstruct
settings and the actual support of the branch product from
its zeros, check the local count including a common odd
valuation, and test the trace correction on an elliptic
relation. A failure would invalidate the indicated step.
These are checks of the uniform argument, with a one-hour
compute limit. No scan over targets or heights.

## 1. The problem decided [proof-review]

Let $F\subset P_{\rm Alg}$ be a number field, $t$ an isolated
real root of an irreducible polynomial of degree $n\ge11$ over
$F$ whose group contains $A_n$. In fact the other roots need
not be real. Fix $\theta=\arctan t$. Write $S$ for the complex
solvable closure of $F$ and $S^+=S\cap\mathbb R$. Elements of
$S^+$ can be drawn using radicals over $F$, with complex numbers
represented by pairs of real coordinates. This uses ordinary
solvability by radicals and the elementary operations of the
[toolkit](../algebraic/ledger/FRONTS/engines-and-ppt-primitives.md).
For $F=\mathbb Q$ this is $L$ and the inclusion is
[Lean](../../Pptc/Algebraic/Solvable/RealRoots.lean).

For $0<r<1$ write $m=1-r^2$. Set
\[
 B_m(u)=\int_0^u\frac{1-m}{(1-m\sin^2 v)^{3/2}}\,dv .
\]
Seek *any finite* relation
\[
 \sum_i c_i B_m(\theta+\alpha_i)
       = a+4bE(m)+\sum_j e_j B_m(\beta_j),                       \tag{1}
\]
where $a,b,c_i,e_j\in S^+$ and all reference sines and cosines
at $\beta_j$ are in $S^+$. At least one net weight modulo $\pi$
on the moving side must be nonzero. Angles differing by $\pi$
change only the available period term. A solution gives a
construction of $t$ by the circle guard, signed offsets,
length mark and two boxes of [Paired lengths §9](PAIRED-LENGTHS.md).
The signed derivative of the left side is nonzero as a function
by the separate branch points for different orientations.
No interception of an unknown endpoint is assumed.

**Theorem A.** Existence in (1) is decidable and successful
settings can be recovered for each of the following rules.

* **Number-field settings** [proof-review, external effective
  Vojta]. The axis ratio $r$ and rotation sines and cosines
  are arbitrary elements of $F$. Even the doubled rotation
  $e^{2i\alpha_i}\in F(i)$ suffices, with real half-angle
  radicals allowed. This permits unbounded heights.
* **Cyclotomic settings** [proof-review, independent of Vojta].
  Allow $r$ and the rotation coordinates to be given by any
  of a supplied finite list of rational functions over $F(i)$
  of roots of unity. Orders, and the number of uses of these
  recipes, are arbitrary. Require the real/unit conditions
  and denominators as usual. In particular this decides *all*
  rational angles at any given algebraic axis ratio in $F$.
  Even the axis ratio may vary, for example over all positive
  cosines of rational multiples of $\pi$ below one. One can
  instead specify the doubled rotations directly.

These are separate rules. The second does not put arbitrary
elements of $F$ into a single fixed recipe as variable
coefficients. Neither proof gives practical running times.
The input is used only through algebraic numbers specified by
polynomials and isolators. In particular a successful search
does not require $t$ as a prior setting. The theorem also works
after a **given** invertible real projective change over $F$,
by changing the input first. Theorem B below removes the
need to supply that change for the first rule. General
polynomial changes of generator remain outside the scope.

## 2. Every active orientation leaves four branch points

**Lemma 1 [proof-review].** For each active orientation in (1),
one of these two polynomials takes a value at $t$ which is a
square up to a scalar over the coefficient field specified below:
\[
 Q_i(X)(1+X^2),\qquad Q_i(X)Q_j(X)\quad (i\ne j),\qquad
 Q_i(X)=(\cos\alpha_i-X\sin\alpha_i)^2+
             r^2(\sin\alpha_i+X\cos\alpha_i)^2.                  \tag{2}
\]
Use distinct directions modulo $\pi$. Both polynomials have
four distinct roots. A single arm with no partner is included
in the first alternative.

*Proof.* Use the Jacobi curve of [Paired lengths §§9–10](PAIRED-LENGTHS.md)
with coordinates $(s,c,d)=(\sin u,\cos u,\sqrt{1-m\sin^2 u})$.
All actual coefficients of a finite solution belong to one
number field. The period argument in §10, Step 2, applied there
shows that the weights in (1) are linear combinations of
ordinary rational relations on the first-kind logarithms,
including the reference points and a full period. Thus any
active term occurs with nonzero coefficient in an integer
group relation, with the fixed points defined over $S$.

No moving point is torsion. Its coordinates would put $t$ in
an elliptic torsion field over $S$, impossible by the elementary
Sylow 3 argument in [Paired lengths §2](PAIRED-LENGTHS.md).
Indeed the normal closure over $S$ still has group $A_n$
because a solvable quotient kills $A_n$. Work in the group of
algebraic points tensored with $\mathbb Q$. Changing $(s,c)$
to $(-s,-c)$ translates by $(0,-1,1)$ of order two. Changing
$d$ to $-d$ is negation followed by translation by $(0,1,-1)$
of order two. This follows directly from Jacobi addition.
Over $S(t)$ the only two signs are from $\sqrt{1+t^2}$ and
\[
                     d_i^2=Q_i(t)/(1+t^2).
\]
The moving point therefore belongs to the sign character of
$d_i$. The reference points have trivial character. Project
the group relation onto this character by signed averaging
over the finite multiquadratic group. Either the character is
trivial or another moving point has the same character. Clearing
squares gives (2) over $S(t)$.

For descent take $B=F(i)$ in the first rule and $B=F(\mu_\infty)$
in the second. Both are in $S$, and $Q_i$ uses only the doubled
angle, hence has coefficients there. Since $t$ has degree $n$
even over $S$, $B(t)$ and $S$ are linearly disjoint over $B$.
If $g(t)\in B(t)^\times$ has square root in $S(t)$, expand the
root in the $t$ basis. Every automorphism over $B$ of $S$
multiplies all coefficients by one common sign. Divide by
one nonzero coefficient. This proves
\[
                  g(t)\in B^\times B(t)^{\times 2}.             \tag{3}
\]
Thus for the conjugates $t_1,\ldots,t_n$ the ratios
$g(t_l)/g(t_1)$ are squares in $B(t_1,\ldots,t_n)$.
No unbounded solvable extension is left in this square test.
For number-field settings, $Q_i$ is already over $F$ by taking
real and imaginary parts. The same descent works directly over
$F$ for (3), even when factoring the form needs $F(i)$.

Use $z=(1+iX)/(1-iX)$, $u=e^{2i\alpha}$ and
$\lambda=(1-r)/(1+r)\in(0,1)$. The two zeros of $Q_\alpha$
have $z$ coordinates $-\lambda/u$ and $-1/(\lambda u)$. Indeed
\[
 \frac{Q_\alpha(X)}{1+X^2}
      =\frac{(1+r)^2}{4}(1+\lambda uz)(1+\lambda/(uz)).
\]
The zeros of $1+X^2$ map to $0,\infty$. The modulus of the
inner zero gives $\lambda$, then $u$ and $r$. Distinct
orientations give disjoint pairs. This proves the lemma and
gives a finite recovery of the settings from any listed four
roots. No root equals a $t_l$ by irreducibility over $B$.

## 3. A height bound that pays for all partner choices

**Lemma 2 [proof-review, external effective Vojta].** Fix a
number field $N$ and distinct $t_1,\ldots,t_n\in\mathbb P^1(N)$.
Let a degree-$d$ binary form $g$ have distinct roots $p_j$ in
$N$, avoiding all $t_l$. Assume all $g(t_l)$ evaluated on fixed
representatives have the same nonzero square class in $N$.
If $n>2d+2$ there is a computable finite list containing
every such root tuple.

Use absolute logarithmic heights and omit a fixed finite set
of places outside which the representatives of the $t_l$ are
primitive and distinct modulo the place. For any two different
points write $\ell_v(p,q)$ for the valuation of the determinant
of locally primitive vectors. Use weights $\log Nv/[N:\mathbb Q]$.
The sum of these nonnegative contacts is at most
$h(p)+h(q)+\log 2$ by the product formula. At each good place,
the sums $\sum_j\ell_v(p_j,t_l)$ have the same parity for all
$l$, since factorization of the form introduces a single common
scalar. At least one sum vanishes because $n>d$. They are all
even.

Take $p_i$ of maximal height $H$. A contact of order one
with some $t_l$ then requires a second $p_j$ meeting the same
$t_l$. Such a place is charged to the difference $p_i-p_j$
in projective coordinates. Contacts of multiplicity at least
two pay for themselves. Locally, with $D=\sum_l[t_l]$,
\[
  2\,{\bf1}_{p_i\bmod v\in D}\ \le\
   \sum_l\ell_v(p_i,t_l)+\sum_{j\ne i}\ell_v(p_i,p_j).
\]
The normalized truncated count consequently satisfies
\[
                  2 N^{(1)}(p_i,D)\le(n+2d-2)H+O(1).           \tag{4}
\]
All constants here are effective, independent of the unknowns.

The only deep input in this section is the effective truncated
height inequality on $\mathbb P^1$ over $N$ with boundary $D$.
Use the [external scope](https://github.com/openai/math/blob/main/lean/docs/383.md)
and [solver theorem](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean)
of the December 11 OpenAI paper. These are external results by
citation, not Lean work checked in this repository. With identity
modification, degree bound one, error bundle $\mathcal O(1)$
and log canonical bundle $\mathcal O(n-2)$ the inequality is
\[
         (n-2-\varepsilon)H\le N^{(1)}(p_i,D)+O(1)
\]
off a computable finite set. The fixed field discriminant and
the omitted places contribute bounded constants. The inputs
can be given on the ordinary two affine charts with the
homogeneous factors of $D$, excluding the finitely many bad
primes. The exceptional roots have computably bounded heights
as well. Take $2\varepsilon<n-2d-2$. Comparison with (4) gives
an effective bound on $H$. Enumerate points in the fixed field
by the resulting bound on their primitive minimal polynomials.

For Theorem A take $N=F(i,t_1,\ldots,t_n)$, $d=4$. The margin
before the error term is $n-10$. Filter the list by §2 and
the required field and sign tests, using exact algebraic
arithmetic. One can overinclude candidates. Section 5 tests
all the orientations at each recovered ratio together.

## 4. Allowing roots of unity of unbounded order [proof-review]

Here is an independent proof for the second rule. The method
is related to [Dvornicich–Zannier on torsion points](https://ricerca.sns.it/handle/11384/508)
and [Loxton's bound on cyclotomic integers](https://matwbn.icm.edu.pl/ksiazki/aa/aa22/aa2216.pdf).
We give the details needed for effectivity. The count in (4)
has an elementary counterpart on a rational curve.

**Lemma 3.** Let $p_1,\ldots,p_d$ be pairwise distinct rational
maps from a line to $\mathbb P^1$ over algebraically closed
constants of characteristic zero. None is identically one of
the $t_l$. If the product form with these roots satisfies the
square-ratio test of Lemma 2 over the function field and
$n>2d+2$, every $p_i$ is constant.

Indeed take a map of maximum degree $H>0$. It hits the $n$
fixed points at at least $(n-2)H+2$ distinct places by
Riemann–Hurwitz. The valuation argument of §3 holds at **all**
places. A pair of different maps agrees at at most the sum
of their degrees counted with multiplicity, by the homogeneous
determinant. Thus $2((n-2)H+2)\le(n+2d-2)H$, impossible.
This also proves constancy over a rational torus of any
dimension by cutting with a general line in the coordinate
chart. Avoid the proper closed set of identities or undefined
restrictions and vary a coordinate on which a map depends.

**Lemma 4.** For a fixed number field $N$, finitely many
Laurent polynomials $A_l$ over $N$, and torsion tuples $w$,
one can cover exactly the torsion solutions of
$A_l(w)\in (N(\mu_\infty))^{2}$ (zero allowed) by projections
of torsion points of finitely many effectively described
translated tori. On each covering torus the square roots
are Laurent polynomials. Additional polynomial equalities
can be included. Nonvanishing conditions are imposed by
discarding zeros on the tori.

*Bounded expressions for the square roots.* Clear denominators
by a common integer square. Any square root at a torsion tuple
is an algebraic integer with all conjugates bounded by a
computable constant from the coefficients. Put
$C=\mathbb Q(\mu_\infty)$, $N_0=N\cap C$. Take an integral
field basis of $N/N_0$ (basis elements integral) and the
trace-dual basis. The trace coordinates
$\operatorname{Tr}_{NC/C}(b_j y)$ for integral basis elements
$b_j$ are cyclotomic integers of bounded house. Indeed $N$
and $C$ are disjoint over $N_0$, and the trace has boundedly
many bounded summands. Multiplying by the dual basis recovers
$y$. All fixed cyclotomic intersections here are computable
by taking the maximal abelian subfield in a normal closure,
intersecting with the given field, and finding a conductor by
enumeration using Kronecker–Weber.

For completeness let $M(z)$ be the average of the squared
absolute values of the conjugates of a cyclotomic integer.
For $z\ne0$, $M(z)\ge1$ by the norm. Suppose $M(z)\le B$
with $B$ an integer at least one. Peel prime powers from a
cyclotomic field containing $z$. When $p^2$ divides the
conductor used, expand in the first $p$ powers of the top
$p$-power root over the field one level lower. The coefficients
are integral since the cyclotomic integers are generated by
the root of unity. Orthogonality gives $M(z)=\sum M(z_i)$.
When $p$ occurs once and $p>4B$, write
$z=\sum_{i=0}^{p-1} z_i\zeta_p^i$ and subtract a most frequent
coefficient from all $z_i$. If $k$ are nonzero then
\[
 (p-1)M(z)=\sum_{i<j}M(z_i-z_j)
     \ \ge\ pk/2,\qquad
 (p-1)M(z)\ge(p-k)\sum_i M(z_i).
\]
For the first inequality every multiplicity is at most $p-k$.
So $k\le2B$ and $\sum_i M(z_i)\le M(z)+(k-1)/2$.
Every child still has $M\le B$, and the sum of $2M-1$ over
nonzero children is at most the parent budget $2M(z)-1$.
This works at the prime-power steps as well. At the leaves
only the squarefree product of primes $\le4B$ remains. Its
integers with $M\le B$ form a computable finite set by the
positive definite trace form. Hence at most $2B-1$ terms,
each from that finite set times a root of unity, suffice.
This proves the required finite expression bound, with no
claim of efficiency.

*Finding the tori.* Substitute these finitely many expression
patterns with fresh torsion variables for the square roots.
For each resulting Laurent equation, project coefficients on
a basis over the cyclotomic intersection and expand the
cyclotomic coefficients in roots of unity with rational
coefficients. Partition each rational vanishing sum into
minimal vanishing subsums in every possible way. In a minimal
sum with $s$ terms the ratios of the roots have orders dividing
$\prod_{p\le s}p$. To see this, scale one root to one and use
the least common order. A square prime factor permits grouping
by the top prime-power exponent modulo $p$, with each block
zero by independence. Minimality would leave only the zero
exponent block. A prime occurring once requires all $p$
coefficient blocks to be equal by the cyclotomic relation.
If $p>s$ a missing block forces all to vanish, again impossible.
This is the elementary rational vanishing-sum argument.
Enumerate the ratios, keep the actual zero sums and impose
the resulting monomial equations. Smith normal form gives
the asserted finite union, separating connected components.
A nonempty Zariski open in a torsion translate contains
torsion points since roots of unity are Zariski dense.

**Application.** Take $N=F(i,t_1,\ldots,t_n)$. In each pair
of recipes the roots $p_j$ of (2) are rational functions of
torsion variables over $N$. Form a common Laurent-polynomial
representative $g$ after clearing denominators. Require
$g(t_l)g(t_1)$ to be squares in $NC$ for every $l$. This is
necessary by (3). Apply Lemma 4, keeping all variables,
including those for the square roots. On each surviving
torus the ratios are function-field squares. Lemma 3 makes
all four branch points **constant** there. Evaluating at
one permitted torsion tuple yields the complete candidate
tuple of that component. Real and unit-circle equalities can
be imposed on torsion inputs using conjugation of coefficients
and inversion of variables. The interval $0<r<1$ can be
checked after constancy, since the ordered branch points
determine $\lambda^2$ and hence finitely many possible $r$,
so $r$ is constant on the connected torus. The same applies
to each doubled rotation. This proves effective finiteness in
the second rule without the external height theorem.

## 5. The remaining settings, including all reference angles

**Trace algorithm [proof-review].** At each surviving aspect
ratio take the union of its listed moving directions, modulo
$\pi$. Even if only the doubled rotation was given, a
representative with sine and cosine in $S^+$ follows by
square roots. Include zeros among the weights. Lemma 1
guarantees that no successful moving support is lost. The
remaining unknown reference terms in (1) need not be searched.

1. Form all moving triples $P_i$ of §2 using the supplied
   isolator. Work in a finite Galois extension $L_0/F$
   containing the coordinates, $m$ and the given rotations.
   Put $D=L_0\cap S$, $H=\operatorname{Gal}(L_0/D)$.
   Compute $H$ by the stable derived subgroup of the finite
   Galois group. Form on the elliptic curve
   \[
      A_i=[|H|]P_i-\sum_{\sigma\in H}\sigma P_i .
   \]
   These are exact group operations, not projections of
   individual coordinate values.
2. Find a rational basis of relations among the $A_i$ modulo
   torsion, taking integer representatives $k$ with
   $\sum k_i A_i=O$. Use the two terminating searches in
   [Paired lengths §10](PAIRED-LENGTHS.md), exact relations
   and certified nonzero canonical height minors. This
   computes exactly the moving parts of rational relations
   modulo allowed reference points. Indeed a sum $U=\sum k_iP_i$
   lying in the group over $S$ lies over $D$ and is killed by
   $[|H|]-\operatorname{Tr}_H$. The same holds up to torsion
   after clearing multiples. Conversely for the chosen rows,
   $[|H|]U=\operatorname{Tr}_H U$ is defined over $D$.
3. Replace each row by $l=2|H|k$. Then $\sum l_iP_i$ is a
   real point defined over $D$ with positive last coordinate.
   It is real because all $P_i$ are real, and doubling puts
   it in the identity component. Write it as $T_m(\beta_l)$.
   Its coordinates belong to $D^+=D\cap\mathbb R$, hence are
   available. Determine the integer $j_l$ in
   $\sum l_i F_m(\theta+\alpha_i)-F_m(\beta_l)=4j_lK(m)$
   by certified integration to an error below half a turn.
   The integer is for verification and for setting the period.
   Only complete periods and known angles enter the drawing.
4. Compute the algebraic error $e_l$ of that lifted row by
   Jacobi addition over $m+\epsilon$ with $\epsilon^2=0$.
   With angles frozen it is $2m(1-m)$ times the infinitesimal
   first coordinate, by [Paired lengths §9](PAIRED-LENGTHS.md).
   Thus
   \[
    \sum_i l_i B_m(\theta+\alpha_i)-B_m(\beta_l)-4j_l E(m)=e_l.
   \]
   Find all $\lambda_l\in D^+$ with $\sum_l\lambda_l e_l\in D^+$
   by finite linear algebra in $L_0\cap\mathbb R$. Any nonzero
   vector gives a nonconstant moving sum because the rows are
   independent and the orientations distinct modulo $\pi$.
   This supplies every required setting for a successful mark.

**Why the last test loses no solvable choices.** In a solution
of (1) expand the weights and the period coefficient in a
rational basis as in the proof of Lemma 1. Each rational
first-kind relation is a rational combination of the lifted
rows plus a relation using only fixed angles and periods.
The latter has second-kind error in $S^+$ by the same
first-order addition, after clearing denominators. Consequently
the moving weights are $\sum_l \lambda_l l$ with
$\lambda_l\in S^+$ and $\sum_l\lambda_l e_l\in S^+$.
No values of unknown reference integrals occur in this test.
The fields $L_0$ and $S$ are linearly disjoint over $D$.
Independence over $D^+$ of real elements of $L_0$ implies
independence over $D$ by separating real and imaginary parts
(complex conjugation preserves $D$). Hence the linear system
over $S^+$ is just scalar extension of the one in Step 4.
A nonzero solution exists already over $D^+$. This proves
Theorem A.

## 6. An additional consequence for the square-certificate route

**Corollary [proof-review, external effective Vojta].** For a fixed
degree-$n$ generator $t$ over a number field $F$, $n\ge11$, one
can list all projective squarefree quadratic forms $q$ over $F$
with $q(t)\in F^\times F(t)^{\times2}$. No splitting hypothesis
and no fixed twist class are required. In particular this
decides the availability of the full set of $n-3$ positive
forms over $F$ for [Nearby Poles](../algebraic/Wall-Nearby-Poles.md)
at this generator. It is not a negative conclusion if there
are fewer, since other constructions can still work.

To prove this let $N$ contain the conjugates $t_l$, and allow
the two roots $p,p'$ of $q$ to lie in a varying quadratic
extension $J/N$. They are conjugate if $J\ne N$. The local
estimate (4) is unchanged with the absolute normalization over
$J$. The external inequality on the line with degree bound
two includes the normalized logarithmic discriminant of $J$
on the right. It is at most $2H+O_N(1)$. Indeed outside 2,
ramification of $J/N$ is tame and a ramified prime has conjugate
roots equal in reduction. The normalized sum of its contributions
to the different is bounded by the corresponding determinant
contacts $\ell_v(p,p')$, whose sum is at most $2H+\log 2$.
At the finitely many primes above 2, quadratic local discriminants
are bounded effectively (take a square-class representative of
valuation zero or one and the discriminant of its square-root
polynomial). Include the fixed base discriminant. Thus with
$d=2$ the margin is now $n-6-4=n-10$ as before. Enumerate
the roots of bounded absolute degree and height. To test the
projective condition exactly, one may also solve the finite
projective system $w^2\propto q(t)$ on the coordinates of
$w\in F(t)$. Over the splitting field the fibre consists of
the finitely many choices of signs modulo global sign.

For $F\subset P_{\rm Alg}$ and a real embedding, a positive
definite form with a witness up to a scalar becomes an honest
form after adjoining a positive square root of the scalar.
For the $A_n,S_n$ inputs this simultaneous solvable enlargement
does not change the degree. Thus when the list suffices, the
drawing and endpoint of [Nearby Poles §§1–3](../algebraic/Wall-Nearby-Poles.md)
apply. Neither this corollary nor Theorem A bounds the union
over all possible fields $F$.

## 7. Checks and implementation boundary

The [proof replay](scripts/orientation_search.py) [exact] checks
the Jacobi sign automorphisms, Cayley factorization, recovery
at two orientations, the local multiplicity inequality including
the failure without parity, a nontrivial trace correction and
the prime-step trace budget. The two sample branch products
have powers $4,3,2,1,0$. They are auxiliary forms, not endpoint
equations for the target. The endpoint for (1) is the marked
arc with normal $(1,t)/\sqrt{1+t^2}$ from Paired lengths §9.
Neither the general height solver, the complete torsion-coset
enumeration nor the Mordell–Weil rank search has been implemented.
The central claim is termination in the two stated scopes.

### 7.1. A coefficient filter that can run without a height bound

**Test before computing.** Implement (3) over $\mathbb Q$ in
arbitrary degree. Given a proposed ratio and directions, build
the graph joining directions that pass the paired test and mark
vertices passing the test with $1+X^2$. A vertex with no edge
or mark is impossible by Lemma 1. An edge by itself does not
certify acquisition. Test with a planted pair and with an
unpaired control where the norm test alone is insufficient.
Require recovery of the witness in the original quotient.
Limit to proof checks, no census.

For monic irreducible $f$ write $g$ for its nonzero reduced
branch product and $N$ for the norm of $g$. In odd degree the
scalar square class must be that of $N$. In even degree $N$
must be square. For a positive definite product evaluated at
a real root, the scalar can be taken positive. Its squarefree
representative is supported at primes dividing the numerator
or denominator of $N$, the discriminant of $f$ or the
denominators of $f,g$. Outside these primes $t$ is integral,
$g$ a unit at every place, and the extension unramified.
Thus all scalar valuations outside the list are even.

To test a candidate scalar $b$ put $v^2=g(t)/b$. Choose a
nonnegative integer $k$ such that the norm polynomial of
$(Z-kt)^2-g(t)/b$ is squarefree. Only finitely many $k$ cause
collisions among the $2n$ geometric values. Hence $kt+v$
generates the whole two-sheet algebra, which splits precisely
when the polynomial factors. For either degree-$n$ factor
reduce its value at $kt+v$ to $A+Bv$. This vanishes on one
component and not the other, so $B\ne0$. Then $-A/B$ is an
explicit witness. These operations never evaluate the target.

**Outcome [exact].** The [rational filter](scripts/orientation_filter.py)
returns the two dictionaries of marks and edges, including a
scalar and witness for each entry. At $r=1/2$ and doubled rotations
$1,-1$, modulo $4X^4-15X^2+4$, neither vertex passes alone and
$Q_0Q_{\pi/2}=2X^2$ in the quotient. Modulo $X^3-3X+1$, the
element $-X$ has norm one but fails the square test. These are
planted arithmetic controls outside the target range of Theorem A.
An isolated unmarked vertex is excluded **within the supplied
list**. A new direction could supply a partner.

## 8. Allowing a freely chosen projective coordinate

**Test before computing.** Allow any real projective change over
$F$ in the number-field rule of Theorem A. The four zeros in
Lemma 1 still split over $F(i)$ after substitution. Given the
two zeros for each moving term, try to recover the change by
specifying where its circular form vanishes. Three distinct
orientations at equal distance from the circular point should
determine it, as should a single trivial sign. Two nontrivial
signs leave a moving center. Try to prove independence of the
two sections over that parameter curve and an effective height
bound on dependent specializations. If dependence is generic,
test the first-order relation instead. A failure in this case
would leave a single free parameter even after §3. One hour
for symbolic checks of these steps. No input census.

**Theorem B [proof-review, external effective Vojta].** In
Theorem A's number-field rule with doubled rotations in $F(i)$,
one can simultaneously search over **all** $g\in{\rm PGL}_2(F)$
with $\theta=\arctan(g(t))$. There is a computable finite list
up to reflection and common rotation. The only extra height
argument, for two moving terms, works independently of Vojta
once the finite list of branch pairs is given.

### 8.1. The unknown circular point

Substitute $g$ homogeneously in (2). Each product still gives a
square up to scalar at the **original** $t$, since the cleared
denominator is a fourth power. Its four distinct roots are in
$F(i)$. Thus §3 gives a finite list of upper half-plane points
containing one member of each conjugate pair of every active
quadratic. Enlarge the list with the circular point whenever
the first alternative of (2) occurs, using the very same products.

By reversing signs of all angles and of the level when necessary,
assume positive determinant. The circular point is
$c=g^{-1}(i)=u+iv$ with $u,v\in F$, $v>0$. We may represent
$g$ by $(X-u)/v$. Two choices differ on the left by a real
projectivity over $F$ fixing $i$, which in the disk coordinate
of §2 multiplies by an element of $F(i)$ of modulus one. Absorb
that element in all doubled rotations. Changes of lift are
accounted for by periods.

For each upper zero $p$ of an active quadratic the modulus of
the disk coordinate of $g(p)$ is
\[
                |(p-c)/(p-\bar c)|=\lambda .
\]
If $c$ occurs in the finite list, any one $p$ gives $\lambda$.
If at least three distinct $p$ occur, they determine a Euclidean
circle inside the upper half-plane. With center $u+iw$ and
radius $R$, it gives $v=\sqrt{w^2-R^2}$ by expanding this
equation. Enumerate all such triples and all listed choices of
$c$, recovering the ratio and rotations by §2. Discard invalid
field memberships. At each $c,\lambda$ run §5 on the entire
recovered list at that radius.

It remains to handle just two directions and a nontrivial sign.
By the signed projection of §2 their two points must have an
integer dependence modulo torsion, with both coefficients
nonzero. No reference term survives in this component.

### 8.2. The two remaining elliptic points

Use a fixed disk coordinate taking the two listed upper points
to $q,-q$, $0<q<1$. Such a coordinate uses only solvable
constants over $F$. First send one to zero, rotate the other
onto the real radius at $a\in(0,1)$, then apply
$(w-q)/(1-qw)$ with $a=2q/(1+q^2)$. Write $z$ for the image
of $t$. It has modulus one and still has degree $n$ over $S$.
Here $S$ is the solvable closure in §1. In this disk, centers
equidistant from the two points lie on the imaginary diameter.
Indeed equate the squared moduli of the two disk translations
and use $q\ne0$, $q<1$ and the strict interior condition.
Write $b$ for the center, so $\bar b=-b$, $|b|<1$. All possible
$b$ belong to a **fixed computable number field** since
$c\in F(i)$ and the normalizing coordinate is fixed.

After centering, the common rotation cancels in the ratios.
Put
\[
 \phi_b(w)=\frac{w-b}{1+bw},\qquad
 D=\lambda^{-2}=\frac{1-b^2q^2}{q^2-b^2},\qquad
 x_v=\frac{\phi_b(z)}{\phi_b(v)}\quad(v=q,-q).
\]
In fact $\phi_b(1/v)=D\phi_b(v)$, and the inner zero of
the rotated term is $-\lambda$ after its rotation. Thus
$x_v=-e^{2i(\theta+\alpha_v)}/\lambda$.

Map a Jacobi triple at angle $w$ with third coordinate $d$
to the Legendre curve
\[
 E_D:\quad y^2=x(x-1)(x-D),\qquad
 x=-e^{2iw}/\lambda,\qquad y=\frac{2ixd}{(1+r)\lambda}.
\]
This follows from §2, using $e^{iw}=\cos w+i\sin w$.
The map extends between the smooth projective curves. The
Jacobi identity maps to a point doubling to $(0,0)$ by the
Legendre doubling formula, since $x^2=D$ there. A morphism
of elliptic curves preserving origins is a homomorphism, so
the displayed map preserves dependence modulo torsion.

Over the function field in $b$, take $P_v=(x_v,y_v)$. Both
ordinates use a **common** quadratic radical, since
\[
 y_v^2=v(z-v)(z-1/v)
 \left(\frac{(1+b^2)(1+bv)}{(1+bz)(v-b)}\right)^2
 \frac{z-b}{(1+bz)(q^2-b^2)}.                                   \tag{5}
\]
The fixed square roots of the first factors are constants.
In particular the abscissae of the two points, their sum and
their difference are rational functions of $b$.

**Independence.** Specialize formally at $b=z$. This is a
smooth fibre, since $D(z)\notin\{0,1,\infty\}$ by the degree of
$z$. Both sections tend to $(0,0)$. Use $\tau^2=b-z$ on the
quadratic cover. Subtract the common two-torsion point from
each section. The linear terms in the local group parameter
are nonzero and proportional by the same factor to those of
$y_v$, since $y$ is a local coordinate and translation is
étale. The ratio of their squares is
\[
        \frac{x'_q(z)}{x'_{-q}(z)}
        =\frac{(1+zq)(-q-z)}{(q-z)(1-zq)} .
\]
Any integral dependence, after killing torsion, would make
this ratio a rational square by the linear term of the group
law. The displayed function is nonconstant of degree two
over $S$, impossible for $z$ of degree $n$. This proves
independence for either sign choice. The test at $b=z$ takes
place on the complex parameter curve only.

### 8.3. An effective specialization argument

Here are details ensuring that no ineffective exceptional set
enters the last step. Use twice the usual canonical height,
normalized as the limit of $4^{-k}h(x(2^kP))$, with
$h(\infty)=0$. Over the function field take degree in $b$,
normalized on finite extensions. The generic height matrix
of $P_q,P_{-q}$ is positive definite. Indeed $D$ and hence
$j$ are nonconstant. [Silverman's function-field lower
bound](https://arxiv.org/abs/2402.14771) gives a uniform positive
lower bound on every nonzero integer combination in the same
finite extension by independence. A singular nonnegative
binary quadratic form cannot have this property. Approximate
the slope of a null line by rationals, or take an integer
point on it when rational.

For each $P$ among the two sections and their sum the functions
$R_k(b)=x(2^kP)$ are rational by (5) and doubling. Write
$d_k=\deg R_k$. At smooth algebraic parameters away from a
computable finite set,
\[
 \left|2\widehat h(P(b))-4^{-k}d_k h(b)\right|
 \le \frac{C h(b)+C'}{3\cdot4^k}+C_k .                           \tag{6}
\]
Indeed $|h(R_k(b))-d_k h(b)|$ is bounded effectively by
homogeneous coefficient and Bézout estimates. The doubling
map in $x$ is
\[
       x\longmapsto (x^2-D)^2/(4x(x-1)(x-D)).
\]
Its degree is four on smooth fibres. The same estimates
bound the one-step height error by $Ch(b)+C'$ uniformly
in the input point. The homogeneous resultant identities
have coefficients rational in $b$ of fixed degree and
height, giving the claimed linear bound. Sum the geometric
tail as in [Paired lengths §10](PAIRED-LENGTHS.md). Removable
specializations can always be put on the finite list separately.

Polarize the three estimates. The matrix from the slopes
$4^{-k}d_k$ converges to the positive definite generic
matrix. Increase $k$ until even allowing each slope to vary by
$C/(3\cdot4^k)$ leaves every corner matrix positive definite.
This terminates and is a rational test with a rational upper
bound for $C$. Convexity gives positivity throughout the box.
Compute a height threshold beyond which the constant errors
in (6) divided by $h(b)$ also fit, by slightly enlarging the
box and testing again. Above that threshold dependence is
impossible. Enumerate the bounded-height $b$ in the fixed
field, add the finite exceptions and recover $c$ by undoing
the disk normalization. For each allowable $c$ use §8.1.
This completes Theorem B. Neither this argument nor §3
provides a manageable numerical search bound.

**Checks [exact].** The [projective replay](scripts/projective_orientation.py)
checks the circle, the bisector, the map to the Legendre curve,
the common radical, the tangent ratio and the doubling resultant.
The numerator and denominator of the tangent ratio have
resultant $4q^2(1+q^2)^2$, nonzero throughout $0<q<1$.
These calculations use auxiliary curves only. A successful
mark supplies $g(t)$ by the same two boxes as before, then
$g^{-1}$ recovers $t$ by field operations. No equation for
the unknown setting is used as a drawing primitive.

## 9. Running the exclusion step

**Test before computation.** Run the implication (1) ⇒ (2) ⇒ (3)
and the coefficient algorithm of §7.1 on the two named
[Legendre inputs](PLAN-algebraic-acquisition.md). Test whether its
negative answer can be certified independently at finite primes,
so it remains valid on whole congruence classes of settings.
Use the original generator, $r=1/2$ and every rational turn with
doubled coordinates in $\mathbb Q$. These are the four directions
$0,\pi/4,\pi/2,3\pi/4$ modulo $\pi$, since the only roots of
unity in $\mathbb Q(i)$ are $\pm1,\pm i$. If the graph is empty,
the complete answer in that scope is no, including arbitrary
weights, repetitions and references of §1. If anything survives,
the filter must leave it open pending elliptic tests. A conflicting
local certificate would invalidate the computation. One hour
for this check of the proof chain, no expansion to other targets.

For a good odd prime $p$ take all irreducible factors $h$ of
the reduced monic input. At any factor where a tested product
$G$ is a unit, a projective square $G(t)=b w^2$ forces
$v_p(b)$ even by unramifiedness. Remove that even valuation.
The quadratic characters of $G$ in the residue fields must
then all be $+1$ at even degrees and **the same sign** at all
odd degrees. Indeed the remaining scalar is a common rational
unit. Compute the characters by the norms
$\operatorname{Res}(h,G)$ and the ordinary Legendre symbol.
Failure uses only residues and also excludes every lift with
the same reductions of the settings. For a projective change
use degree-four homogeneous products and a matrix congruent
to the identity up to a unit. This is an independent check
of each rejection, with no height estimates.

### 9.1. Output and certificate

[Run](scripts/orientation_run.py) [exact, exact mod p]. For
$N=23,24$ let $t=c^2$ for a nonzero root $c$ of $P'_N$.
The two monic inputs use the eleven squared values, each
once. The code verifies the substitution, irreducibility
and eleven real roots in $(0,1)$. The $S_{11}$ checks at
multiple primes are in [Legendre trees §5](LEGENDRE-TREES.md).
In both runs the rational filter returned **zero marks and
zero edges**. Each time all ten tests failed, four individual
directions against the circle and six unordered pairs.

The table gives the local characters of the five forms
$4+X^2,5(1+X^2)-6X,1+4X^2,5(1+X^2)+6X,1+X^2$.
Positive rational scalings of these forms have no effect on
the projective test. Columns within a string follow the
factor order in the run. Permuting factors of the same degree
in all rows has no effect.

| Form or datum | $N=23$ | $N=24$ |
|---|---|---|
| Prime | 101 | 191 |
| Factor degrees | 1,1,1,2,3,3 | 1,2,3,5 |
| Nonsquare scalar | `---+--` | `-+--` |
| $0^\circ$ | `-+---+` | `-++-` |
| $45^\circ$ | `+++-++` | `++++` |
| $90^\circ$ | `--++-+` | `----` |
| $135^\circ$ | `++++++` | `+-+-` |
| Circle | `--+++-` | `+---` |

No two form rows agree or differ by the nonsquare scalar row
under componentwise multiplication. This independently certifies
the ten failures at each input. For example the $0^\circ$ and
$90^\circ$ rows at 24 multiply to `+--+`. The minus sign at the
degree-two factor alone rules out a rational scalar times a square.

**Consequence [proof-review, Lemma 1].** No mark (1) recovers
any of the eleven $t$ at either input with these settings, even
using any number of repetitions, solvable weights and references.
The same holds for any rational $0<r<1$ reducing to $1/2$
at the indicated prime and any projective coordinate reducing
to the identity, retaining the four directions. Directions may
also lift independently with at most one distinct direction
per listed residue. Two different lifts of the same direction
could pass the local pair test. The calculation stops before
elliptic relations or height bounds. It does not decide either
input with unrestricted settings, nor exclude any other method
of constructing a Legendre critical point.
