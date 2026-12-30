# A single equation for the translated offset construction

This continues [Solving nonics with one cubic offset and a conic](offset-nonics.md). The two residual equations there can be replaced by **one explicit determinant**, with no algebraic root extraction at all for the translation or the curve parameters in the smooth, nondegenerate case. The verification of the matrix ranks is computer-assisted. The geometric degree argument below is a proof for review.

**Local theorem.** There is an open neighborhood \(\mathcal U\) of the rational polynomial \(f_*\) from Section 4 of the offset note, in the real coefficient space of monic nonics, and an explicit polynomial \(\mathcal D\) over the integers, such that on \(\mathcal U\)
\[
 \mathcal D(f)=0 \quad\Longleftrightarrow\quad
 \text{a translate of the parameter admits the real offset construction.}
\]
The zero is simple at \(f_*\), transverse to a projective change of parameter. On this patch the translation and curve data are rational functions of the input coefficients. Thus **every** \(f\) in this patch with coefficients in \(P\) and \(\mathcal D(f)=0\) has all nine roots in \(P\).

The polynomial has weight 1638 under scaling of the roots. It defines the irreducible closure of the translated family over the complex numbers. One can use the local theorem without the degree and irreducibility proof in Section 4.

## 1. Building the matrix

Write \(f(t)=\sum_{i=0}^9 f_i t^i,\ f_9=1\). For a polynomial \(N(t)=F(t^2)+tO(t^2)\) of degree at most ten write
\[
 O(s)=As^4+Bs^3+Cs^2+Ds+E,\qquad F(z-r)=\sum_{j=0}^5 e_j z^j.
\]
Let \(L(N)\) be the column of the five linear forms
\[
 \begin{pmatrix}
 C-4Ac+6Ar^2+Br\\
 D-4Acr+8Ar^3-3Bc+5Br^2\\
 E-3A(c^2-r^4)-3Br(c-r^2)\\
 e_0-c^2 e_4\\
 e_1-c(e_3+3ce_5)
 \end{pmatrix}.
\]
The last form includes \(e_5\) because we allow a nonmonic polynomial. Use the columns
\[
 \alpha=L(t f(t+h)),\qquad \beta=L(f(t+h)).
\]
Then \(\alpha-w\beta=0\) exactly asks for the translated crossing with additional root \(w\). In particular all ten minors \(G_{ij}=\alpha_i\beta_j-\alpha_j\beta_i\) must vanish.

Give \(h,r,c\) weights \(1,2,4\), and \(f_i\) weight \(9-i\). The five entries of \(\alpha\) have weights \(m=(5,7,9,10,8)\), those of \(\beta\) have weights \(m_i-1\). Form the coefficient matrix \(M(f)\) with

* columns indexed by the 888 monomials in \(h,r,c\) of weight at most 31,
* rows the 1801 products of each \(G_{ij}\) with every monomial of weight at most \(31-(m_i+m_j-1)\).

A common zero makes the vector of monomial evaluations a right null vector. Its entry for 1 is 1. All matrix entries are at most quadratic in the input coefficients.

## 2. Choosing one minor

Use
\[
 f_*=t^9+90t^8+1996t^7-839t^6-29942t^5+3899t^4+113892t^3-18095t^2-53271t+4077.
\]
The solution is \(h=0,r=1,c=10,w=0\). Write \(v\) for its monomial vector. Let
\[
 \dot f=9tf_*-t^2 f_*'-90 f_* .
\]
This is the derivative of \((1+ut)^9 f_*(t/(1+ut))\) at zero after monic normalization. The corresponding roots are \(t_i/(1-ut_i)\).

Replace the constant column of \(M(f_*)\) by \((dM_{f_*}[\dot f])v\). **Only the row selection uses this replacement.** Work modulo 31 and sort the rows by increasing total weight, keeping their previous order for ties. Select the first available pivot in each column, keeping the relative order of unselected rows. The [exact script](check_translation.py) defines the monomial and pair order and returns the 888 original row indices. Write \(M_0(f)\) for these rows of the **unmodified** matrix, and set \(\mathcal D(f)=\det M_0(f)\).

The modified matrix has 888 pivots modulo 31. In the unmodified determinant add to its constant column the other columns times the corresponding entries of the fixed vector \(v\). At \(f_*\) the new column is zero. Its derivative is the replacement above. Therefore
\[
 \mathcal D(f_*)=0,\qquad d\mathcal D_{f_*}[\dot f]\ne0 .
\]
The same calculation shows \(M_0(f_*)\) has rank 887. Each determinant term has weight the sum of the row weights less the sum of the column weights. The script checks that this is 1638. The number 31 in the cutoff and the prime 31 play independent roles.

## 3. Real construction and descent

Normalize the conic coefficient of \(x^2\) to 1. Its other five coefficients, \(r,c,h\), and the marked root \(w\) have one constraint, the conic equation at the marked point. Near the example it determines the constant coefficient since \(w^2+r\ne0\). This gives eight free parameters and a rational map to \(f\) by division by \(t-w\) and undoing the translation.

On the image near the example the kernel of \(M_0(f)\) recovers \(h,r,c\) by setting the constant component to 1 and reading the three linear monomials. The other 887 columns are independent at the example, so this procedure is rational and regular on a neighborhood. A nonzero entry of \(\beta\) gives \(w=\alpha_i/\beta_i\). The original conic then follows by Section 2 of the offset note. These rational functions provide a left inverse, hence the parameter map has rank eight. Its image is contained in the smooth eight-dimensional manifold \(\mathcal D=0\) and contains a relative neighborhood of \(f_*\) in that manifold by the inverse function theorem. Shrink the ambient neighborhood to retain \(r>0,c\ne0\), simple roots and the nonzero denominators. This proves the local theorem.

**Application to an arbitrary totally real nonic.** In the nine real embeddings one can approximate the nine ordered roots of \(f_*\) by one element of the target field, using rational coefficients in any rational basis. Distinct images ensure generation. For its polynomial \(f\), let \(f_u\) be the monic normalization of \((1+ut)^9 f(t/(1+ut))\). For sufficiently close approximation, \(\mathcal D(f_u)=0\) has a unique nearby real solution in a fixed small interval about zero, by transversality. If this one number belongs to \(P\), the whole construction works and the original generator is recovered by inverting the fractional linear map. This is a scalar reduction. The determinant may have high degree in \(u\), and real existence of the parameter does not prove reachability.

## 4. Why the weight 1638 is intrinsic

Here we work over the complex numbers. Let \(H\) be the irreducible closure of the eight-parameter rational image just described. It is a hypersurface by the rational left inverse. The same nonvanishing minors make the inverse regular on a dense open set. Thus the general fiber is a single reduced point. We show that \(H\) has weight 1638, proving the determinant has no extra factor.

The construction is invariant under scaling the roots, so the irreducible equation is weighted homogeneous. Substitute general binary forms \(f_i=F_{9-i}(a,b)\) of degree \(9-i\) for \(0\le i<9\). The number of parameters \([a:b]\) on \(H\), counted with multiplicity, is its weight. A generic substitution avoids any given exceptional subset of codimension at least two, since evaluation at a fixed \([a:b]\) is surjective in a local frame. It is transverse to the smooth locus by the same count with first jets, which are also free since all degrees are positive. We can therefore count at generic points of \(H\).

To do so put \(r=R^2,c=C_0^4\). On ordinary \(\mathbb P^5\) with coordinates \([a:b:h:R:C_0:w]\), use the five equations \(\alpha_i-w\beta_i=0\) of degrees \(5,7,9,10,8\).

**Exceptional loci with \((a,b)\ne(0,0)\).** For fixed \(h,r,c,w\) a monic decic \(N\) with \(L(N)=0\) has five free coefficients. Indeed (1) and (2) determine three odd and two even coefficients, leaving \(A,B,e_2,e_3,e_4\) free. Requiring \(N(w)=0\) imposes one independent linear constraint whenever \(w^2+r\ne0\), by varying \(e_2\). Division then gives \(f\) uniquely. Thus on this open set the incidence is the irreducible rational family used above. Each of \(r=0,c=0\) cuts its dimension to at most seven. If \(w^2+r=0\) and \(c\ne0\), variation of \(e_4\) changes \(N(w)\) by \(c^2\), so dimension is again at most seven. If \(w^2+r=c=0\), two conditions were imposed on \(h,r,c,w\) and at most five coefficients remain free. All these exceptions are avoided by a generic substitution. Also \(\beta=0\) on its own projects to dimension at most seven, since \(L\) imposes five independent conditions on a monic nonic for fixed \(h,r,c\), by the same triangular equations with \(e_5=0,A=1\). This last observation will be used at infinity.

**The point at infinity.** For \(a=b=0\), \(f(t)=t^9\). The minors specialize to their highest-weight parts in \(h,r,c\). The script verifies that multiples of these parts span all monomials of weight 20. Indeed the corresponding block has 36 independent columns modulo 31 and hence in characteristic zero. The minors cannot vanish together except at \(h=r=c=0\), since \(h^{20},r^{10},c^5\) belong to their ideal. The only projective point above \(a=b=0\) is therefore the point with \(w=1\).

In this chart the lowest-degree parts of the equations are \(-\beta_i\), of degrees \(4,6,8,9,7\). They have no common nonzero zero in \((a,b,h,R,C_0)\). For \(a=b=0\) use the same block of minors, and elsewhere use the dimension count for \(\beta=0\). Hence the local length is \(4\cdot6\cdot8\cdot9\cdot7=12096\).

Here are details of the length calculation. A homogeneous system of parameters in the polynomial ring is a regular sequence by the Cohen–Macaulay property ([Stacks Project, Lemma 10.104.2](https://stacks.math.columbia.edu/tag/02JN)). The associated graded quotient of the local ring is the quotient by these initial forms. Induct on the equations, observing that multiplication by each next equation raises order by precisely its initial degree because its initial form is a nonzero divisor in the previous graded quotient. The Hilbert series is then \(\prod_i(1-T^{m_i-1})/(1-T)^5\), whose value at 1 gives the length.

The projective complete intersection is zero-dimensional, so its total length is \(5\cdot7\cdot9\cdot10\cdot8=25200\) by Bézout, or by the same regular sequence Hilbert series calculation in six variables. The finite part has eight lifts per parameter, from the two choices for \(R\) and four for \(C_0\). They are unramified off \(rc=0\), and the incidence projects isomorphically to the general point of \(H\) by the inverse already proved. Thus the weight of \(H\) is
\[
                  (25200-12096)/8=1638 .
\]
Since the nonzero determinant of this same weight vanishes on \(H\), it is a scalar multiple of its irreducible equation.

## 5. What to check on other inputs

The rational inverse also works away from the example whenever the required columns remain independent, the kernel has a nonzero constant component and some entry of \(\beta\) is nonzero. On this open set the parameter identities extend by polynomial identity from the dense image. Check \(r>0\) and \(c\ne0\) for the real drawing. A singular or degenerate zero of the determinant alone is insufficient.

Run `python check_translation.py` with NumPy and SymPy. Row reduction is over the prime field, using signed 16-bit arrays. All input residues are from 0 through 30 and each multiply or subtraction is reduced immediately, so the intermediate values fit. The script verifies the transverse derivative, row selection, weight and block at infinity. It does not certify the geometric arguments or infer accessibility of arbitrary real roots of the determinant.

## 6. The projective parameter has generic degree at least 2430

The following bound uses Section 4. Regard \(\mathcal D\) as a symmetric polynomial in the nine roots and let \(d\) be its degree in one root. It is invariant under translating all roots, because the irreducible hypersurface is translation-invariant and a translation can only multiply the equation by a unit, necessarily 1 by the highest homogeneous part. It has total degree \(W=1638\) in the roots.

For generic roots \(x_i\), substitute \(x_i/(1-u x_i)\). At each pole \(1/x_i\), the order of the pole is exactly \(d\), since the remaining eight transformed roots are still independent over the field of \(x_i\). At infinity add \(1/u\) to every transformed root. The new entries are \(1/(u(1-u x_i))\) with leading terms \(-1/(u^2 x_i)\). Thus the order of vanishing there is \(2W\). The reduced numerator in \(u\) has degree \(9d-2W\).

It is also irreducible over the generic coefficient field. On the open set of coefficient space times the parameter line where all transformed roots are finite, the change \((f,u)\mapsto(f_u,u)\) is an isomorphism onto its inverse domain with inverse parameter \(-u\). Pulling back the irreducible hypersurface therefore gives an irreducible divisor with multiplicity one. Clearing denominators introduces no further component after removing the pole factors. The positive degree shown below gives dominance over coefficient space.

The [exact degree checker](check_pole.py) establishes \(d\ge634\). It uses the same rows as Section 2 and substitutes \((t-v)g(t)\) modulo 31, where \(g\) has ascending coefficients \((1,9,13,5,-5,3,12,-1,1)\). The selected matrix becomes \(A+vB+v^2 C\), reconstructed from the values at \(0,1,-1\). Here \(A\) is invertible. The characteristic polynomial of
\[
 \begin{pmatrix}-A^{-1}B&-A^{-1}C\\I&0\end{pmatrix}
\]
is \(z^{1776}\det(A+z^{-1}B+z^{-2}C)/\det A\) by a block determinant. Its order at zero is 1142, giving degree 634. Run `python check_pole.py` with python-flint, NumPy and SymPy beside check_translation.py. This gives the stated lower bound \(9\cdot634-3276=2430\). It does not exclude specializations, solvable towers or mixed operations. For a much smaller auxiliary equation using the cubic graph see [the independent-field reduction](independent-auxiliaries.md).

