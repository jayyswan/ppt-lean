# Four odd traces in degrees eleven and twelve

2026-12-25 UTC · Codex · Beyond octics · full $P$

## Tests

Use a generator $y$ of the input algebra with $p_1=p_3=p_5=p_7=0$,
where $p_j=\operatorname{Tr}(y^j)$. The last step will be one sextic
graph against a cubic Bézier. Test the following ways of obtaining
the generator **before** that crossing.

* Allow $y$ to be a quotient of two quadratics in the original root
  $x$. After removing translation and scale the parameter count is
  exact. If the valid fibre is a single orbit whose size has a prime
  factor above ten, this method cannot give a generic formula using
  arbitrary towers of degree at most ten for the preparation. Excess
  points where a pole coincides with an input slot have to be removed.
* Allow $y$ to be a polynomial of degree at most three in $x$. Test
  whether a successful presentation can be recovered over the input
  field without the coefficients of the change. More than one solution
  at the generic successful input would defeat the proposed linear
  recovery. Require real inputs in every signature, including both
  totally real signatures.
* For degree eleven also allow a free twelfth entry. See if varying it
  and changing the original coordinate by a fractional linear map can
  supply the missing trace. Dimension and descent both matter.
* To make the cubic test square, allow the fourth power too, or in
  degree eleven keep the cubic and add the spare slot. Test the
  anticipated 105 choices for low-degree branches on **totally real**
  rational inputs. A large alternating group would exclude preparation
  of these changes by small steps there. A small orbit would instead
  give a candidate route to actual acquisition.

## 1. A coefficient test that constructs all the real roots [proof-review]

**Result.** For each of $n=11,12$ there is an irreducible hypersurface
in the space of monic polynomials on which a generic input admits a
unique centered cubic change up to scale. A rank test on the original
coefficients suffices, even at nongeneric inputs. It works on real
open pieces *of the hypersurface* in every signature, including the
totally real ones. It does not settle either all-input question.

Let $f$ be monic of degree $n$ over a real subfield $F\subseteq P$,
$x$ the class of $X$ in $F[X]/f$, $T$ the trace, $s_j=T(x^j)$.
All these data can be computed before knowing any root. Form
$$
 w=a(nx-s_1)+b(nx^2-s_2)+c(nx^3-s_3),\qquad
 g_j(a,b,c)=T(w^j),\quad j=3,5,7.
$$
Make a matrix $A$ with the 105 monomials of degree 13 in $a,b,c$
as columns. Its rows are the coefficients of $m g_j$ as $m$ runs
over the monomials of degree $13-j$. Only $s_0,\ldots,s_{21}$ enter.

* Rank 105 rules out every such change, over any extension.
* **Rank 104 constructs all real roots of $f$ in $P$.** Take a
  nonzero right kernel vector $v$. With $Z=(a,b,c)$ choose $i$
  such that $v_{Z_i^{13}}\ne0$. Use
  $Z_j=v_{Z_i^{12}Z_j}/v_{Z_i^{13}}$ for all three coordinates.
* More generally, for ranks 95 through 104, **one real projective
  solution is sufficient**, even if given only by a real existence
  argument. This range uses the degree-ten result of
  [D9–D10](D9-D10-quintic-graphs.md) [proof-review].

Indeed every geometric common zero gives a kernel vector by evaluation.
Conversely, with no common projective zero the three forms are a regular
sequence in the polynomial ring in three variables. Their quotient has
Hilbert series $\prod_{j=3,5,7}(1+t+\dots+t^{j-1})$, of top degree 12.
Thus any deficiency gives a point. Any $k\le14$ distinct projective
points give $k$ independent evaluations in degree 13. For each point
multiply linear forms vanishing at the other points and nonzero there,
then fill the degree using another such nonvanishing form. This proves
the ratio formula in corank one. In corank at most ten there are at
most ten geometric points, so the normalized coordinates of any real
point have degree at most ten over $F$. They lie in $P$. Nothing
about the reality of a lone evaluation needs to be assumed in corank one.

### 1.1. Crossing and inversion [proof-review]

Write $e_j$ for the elementary symmetric functions of the $n$ slots
of $w$, with $e_{12}=0$ in degree eleven. Newton's identities give
$e_1=e_3=e_5=e_7=0$. For $\chi_w$ the characteristic polynomial,
$$
 \begin{aligned}
 X^{12-n}\chi_w(X)&=E(X^2)-e_9X^3-e_{11}X,\\
 E(U)&=U^6+e_2U^5+e_4U^4+e_6U^3+e_8U^2+e_{10}U+e_{12}.
 \end{aligned}
$$
Cross the graph of $E$ with $(t^2,e_9t^3+e_{11}t)$, on successively
large intervals with rational endpoints if needed. An affine change to
$[0,1]$ gives cubic Bernstein coefficients in $P$. There are only
finitely many crossing points, so isolate each by a rational box
even at a tangency. The abscissa and its two signed square roots
give all candidates for $t$. If the ordinate vanishes identically,
one can also just solve $E$. These are the rules
[poly_graph, cubic_bezier, restrict and inter_x](../../Pptc/Defs.lean)
and [degree eight](../../Pptc/Algebraic/AllOctics.lean) [Lean].

For each real input root $\alpha$, $w(\alpha)$ is among these $t$.
Solve $w(X)-t=0$ and retain just the real roots satisfying $f$.
This is always a nonconstant polynomial of degree at most three.
The argument requires neither distinct transformed values nor an
irreducible input. It also works for a nonconstant rational change
of degree at most eight with no poles at the slots, by clearing its
denominator on inversion. For an extra twelfth entry at $n=11$ use
the characteristic polynomial on the product with $F$ and omit the
factor $X^{12-n}$, now allowing $e_{12}\ne0$. The spurious candidate
is harmless. Algebraic input gives output in $P_{\rm Alg}$.

### 1.2. Why the test has codimension one [proof-review]

Work over $\mathbb C$ with ordered roots. Set
$W_n=V(\sum y_i,\sum y_i^3,\sum y_i^5,\sum y_i^7)\subset\mathbb A^n$.
It is an integral complete intersection of dimension $n-4$.
The finite map to elementary symmetric coordinates identifies its
equations with four coordinate equations by Newton. The Jacobian
has rank four whenever there are four distinct squares, by Vandermonde.
The remaining set has dimension at most three. Thus the cone is
generically reduced, Cohen–Macaulay and regular in codimension one,
hence normal. All components contain the vertex, proving irreducibility.

Use the incidence $R(x_i)=y_i$ with $y\in W_n$ and $R$ monic cubic
with three free coefficients. Monicity fixes the simultaneous scale.
It is finite free over $W_n\times\mathbb A^3$ and has dimension $n-1$.
It is irreducible. To see this, fix generic distinct $y_i$ and the
nonconstant coefficients of $R$, and vary its constant term. The
two simple finite branch values for each inverse cubic are disjoint
from all the others, since the coincidences impose proper equations.
Their loops act by transpositions on that factor alone. For each
factor these generate a transitive group, since the cover is connected
and the loop at infinity is the inverse product of the finite loops.
The product action is transitive on all tuples of choices. Equivalently
the finite étale cover on the complement of the discriminants is
connected already on this line. Freeness excludes extra vertical
components.

The rank-104 open condition on this incidence is nonempty by §1.3.
Translation in $R$ is forced by the mean, so the ratio formula recovers
the monic $R$ on that open set and then all $y_i$. Projection to the
ordered $x_i$ is generically one-to-one. Passing to unordered
coefficients preserves dimension and irreducibility, and the same
recovery works there. The image closure is an irreducible hypersurface.
Degree one and two changes alone have image dimension at most $n-2$
by the same parameter count. Rank 104 therefore detects genuine cubic
changes beyond the originally supported polynomials.

### 1.3. Nonemptiness, signatures and exact tests [proof-review, exact]

Use the two seeds
$$
 Y\prod_{j=1}^5(Y^2-j^2)+Y^2+1,\qquad
 \prod_{j=1}^6(Y^2-j^2)+Y^3+Y .
$$
[odd_traces.py](scripts/odd_traces.py) checks alternating signs at
rational separators and rank 104 modulo $1000003$. The direction
$[1:0:0]$ gives an exact kernel over $\mathbb Q$, proving equality
in characteristic zero. The actual degrees after padding are
$12,10,8,6,4,3,2,1$ and $12,10,8,6,4,3,2,1,0$, respectively.

Among supported monic polynomials the nonvanishing minor is open dense
in the free coefficients. Every feasible real signature contains an
open set in this space. Start at
$Y^{n\bmod 2}\prod(Y^2-A_j)$ with distinct nonzero real $A_j$ of the
required signs. Choose a nearby rank-104 polynomial with simple roots
$y_i$ and $e_9e_{11}\ne0$. Take the inverse branches near $x_i=y_i$ of
$x_i+\delta x_i^2+\epsilon x_i^3=y_i$ for small real $\delta,\epsilon$
with $\epsilon\ne0$. They respect conjugation, preserve the signature
and preserve the minor. They give a kernel, so the rank is still 104.
The inverse function theorem in the individual slots, followed by the
rational recovery, gives real pieces of dimension $(n-4)+3=n-1$
when the constant coefficient of the change is varied too. Rational
choices of the supported polynomial and of the change give coefficients
of the resulting input in $P_{\rm Alg}$ by §1.1 and cubic inversion.
This last observation checks availability of examples. The algorithm
in §1 starts with **only the input coefficients**.

For an independent recovery check the script uses $u^2+uv+v^2=3$.
Taking the second intersection with lines through $(1,1)$ of successive
integer slopes starting at four produces slots $u,-v$ and also zero
in degree eleven. The raw trace is nonzero. The script reconstructs
$[-3:0:1]$ from the coefficients modulo the prime, and the rational
identity $u^3-3u=v^3-3v$ gives the exact upper rank bound and the
characteristic polynomial check over $\mathbb Q$. The surviving
degrees are $12,10,8,6,4,2$ and $12,10,8,6,4,2,0$. These split
examples test recovery. The seeds above test the nonzero cubic ordinate.
