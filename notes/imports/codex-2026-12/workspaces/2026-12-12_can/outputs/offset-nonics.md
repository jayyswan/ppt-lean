# Solving nonics with one cubic offset and a conic

Let \(P\) be the field defined in `Pptc/Defs.lean`, with the repository's theorem that it contains all real roots of polynomials over itself through degree eight. This note uses the full toolkit.

**Result.** There is a test for a monic nonic \(f\) over \(P\). It asks whether its roots, in the given parameter, are nine of the intersections in a particular offset construction. **Real existence suffices.** The extra tenth root and all curve parameters can be recovered in \(P\), even when a real representation was given with arbitrary real parameters. In the ordinary case the only root steps for the parameters are a sextic and a cubic. In the exceptional case a septic suffices in addition to small steps. The final crossing is essential.

There are two residual equations in this test. They impose no rationality condition on the coefficients. The construction solves an infinite family of totally real \(S_9\) nonics passing neither the rational quintic test B5 nor any of its fractional linear changes of parameter. This exclusion concerns the given generator and transformations applied simultaneously to its nine conjugates. A general polynomial change of generator is a larger freedom.

The family, allowing rational projective reparametrizations, is dense in a real open set of monic nonics. It contains a sequence with linearly disjoint splitting fields. The missing step for an arbitrary field is to find a *reachable* choice of generator giving the two residual equations. The real inverse function theorem alone cannot do this.

## 1. Draw the offset

Use the cubic Bézier \((u^3-3u,3u^2)\). Its speed is \(3(1+u^2)\) and its left unit normal is \((-2u,u^2-1)/(1+u^2)\). Offset by \(-3c_0/2\), add \(3c_0/2\) to the second coordinate and divide that coordinate by 3. Put \(u=t/\sqrt r\), \(r>0\), \(c_0=c/r^2\), and scale the two coordinates by \(r^{3/2},r\). Writing \(s=t^2\) and \(z=s+r\), the result is
\[
 x=t(s-3r+3c/z),\qquad y=s+c/z .
\]
We take \(c\ne0\). For any specified real parameter a short interval with rational endpoints in \(u\) makes the original cubic injective, because the velocity is nonzero. Its tracing is regular and has distinct endpoints. Thus the offset constructor applies to the whole of this short Bézier. The rational interval may simultaneously isolate any specified root of a nonzero crossing polynomial.

Use a conic
\[
 x^2+(A y+B+rA)x+Q(y)=0,\qquad \deg Q\le2.
\]
With coefficients in \(P\), its smooth real branches are drawable by diagonalization, scales, translations and the repository's affine transformations. The prototypes are the circle, the parabola and the positive branch of \(XY=1\) from the power law, with reflection for the other branch. A real degenerate conic is handled by lines or a point, with at most quadratic steps. In the irreducible nonic case a split conic is impossible since each line gives degree at most five.

At a crossing the two coordinates are recovered by `inter_x` and `inter_y`. The parameter follows by the quartic \((y-t^2)(t^2+r)=c\). This avoids any assumption that the entire offset curve is one-to-one.

## 2. The test and its ordinary inverse

Write
\[
 (t-w) f(t)=F(s)+t\,O(s),\qquad
 O(s)=A s^4+B s^3+C s^2+D s+E .
\]
All five letters are affine in the extra root \(w\). The even part \(F\) is monic of degree five. Require \(r>0,c\ne0\) and the following three odd identities
\[
\begin{aligned}
 C&=4Ac-6Ar^2-Br,\\
 D&=4Acr-8Ar^3+3Bc-5Br^2,\\
 E&=3A(c^2-r^4)+3Br(c-r^2).
\end{aligned}\tag{1}
\]
Write \(F(z-r)=\sum_{j=0}^5 e_jz^j\). The two remaining tests are
\[
                 e_0=c^2 e_4,\qquad e_1=c(e_3+3c).               \tag{2}
\]

**Derivation.** Multiply the conic by \(z^2\). Its odd coefficient after removing \(t\) is
\[
 ((s-3r)(s+r)+3c)\big(A(s(s+r)+c)+(B+rA)(s+r)\big).
\]
Expanding gives (1). For the even part, put \(R(z)=(z-r)(z-4r+3c/z)^2\). Then
\[
 R(z)-R(c/z)=(z-c/z)^3.
\]
Consequently \(F(z-r)/z^2-R(z)\) is invariant under \(z\mapsto c/z\) exactly when (2) holds. Its Laurent degrees are between \(-2\) and 2, so invariance makes it a quadratic in \(z+c/z=y+r\). This supplies \(Q\) by linear algebra over the field of the parameters. Both implications are exact.

**Recovery.** If \(f\) is reducible over \(P\), all real roots are already available. Assume otherwise. The even and odd parts \(f=f_0(s)+t f_1(s)\) have no common factor and are independent, since otherwise there is a proper factor of \(f\). In particular \(O=f_0-w f_1\) cannot vanish identically. If \(A=0\), then \(w\) is the coefficient of \(t^8\) in \(f\). Equation (1) forces \(B\ne0\), \(r=-C/B\), \(c=(D+5Br^2)/(3B)\).

For \(A\ne0\), substitute \(c=(C+6Ar^2+Br)/(4A)\) into the last two right sides of (1), subtract \(D,E\) respectively and multiply by \(4A,16A\). Call the results \(J,K\). For example
\[
 J=-8A^2r^3+2ABr^2+(4AC+3B^2)r-4AD+3BC .
\]
The resultant satisfies
\[
 \operatorname{Res}_r(J,K)=-16384 A^8 S(A,B,C,D,E)
\]
where \(S\) is homogeneous of degree six, as verified symbolically in [the checker](check_offset.py). Thus \(w\) solves a sextic unless \(S\) vanishes on the entire pencil. Then \(r\) solves the cubic \(J=0\). Retain only candidates satisfying the original equations and inequalities. No rationality requirement analogous to the quintic graph invariant is imposed.

## 3. When the sextic vanishes identically

Assume \(S\) vanishes on the pencil, and first regard \(w\) as indeterminate. The polynomial \(O=f_0-w f_1\) is irreducible in \(P(w)[s]\) by coprimality and linearity in \(w\). It has degree four. A common root of \(J,K\) exists over an algebraic closure because their leading coefficients are nonzero. Equation (1) factors \(O/A\) into two monic quadratics. Write \(U,V\) for the sum and product of the first pair of roots, and \(W,Z\) for those of the other pair. Directly from the displayed factorization,
\[
 U=2r,\quad V=3(c-r^2),\quad W=-2r-B/A,\quad Z=V/3-rW.
\]
Thus \(6Z=2V-3UW\). A transitive group on four letters carries a given pair to its complement. Indeed the orbit graph is regular, hence a matching, a four-cycle or the complete graph. The same relation therefore holds with the pairs exchanged. It follows that \(Z=V\) and \(3UW=-4V\). Comparing coefficients now gives
\[
 C=2VA/3,\qquad D=VB,\qquad E=V^2 A.
\]
In particular \(4AE=9C^2\). As \(A\) is linear nonconstant in \(w\) and \(C,E\) are affine, \(V=3C/(2A)\) is a constant \(v\in P\). It is nonzero by irreducibility. The ratio \(b=B/A\) is an invertible fractional linear function of \(w\), since a constant ratio would make \(f_0,f_1\) dependent.

Specialization can create additional decompositions, so one must check (1) again. For \(A\ne0\), divide \(J,K\) by \(A^2\). Substitution gives, up to nonzero scalar factors,
\[
 (4r-3b)(3br+6r^2-2v),\qquad (15br+30r^2+22v)(3br+6r^2-2v).
\]
If the common factor is nonzero then \(3b=4r\) and \(50r^2+22v=0\), so only a quadratic is needed. Otherwise \(b=2v/(3r)-2r\), \(c=r^2+v/3\). Hence \(w\) is a quotient of polynomials of degree at most two in \(r\). It stays bounded at infinity since \(B/A\) has a finite pole. After clearing its denominator the first condition of (2) has degree at most seven. It is nonzero because \(F(-r)-c^2e_4=4r^5+O(r^4)\) as \(r\to\infty\). Thus all real solutions still have parameters in \(P\).

## 4. A full-dimensional family after projective changes

Set \(r=1,c=10\). Use the hyperbola
\[
       (x+50(y-7))(x+40(y-10))+x=0 .
\]
The crossing at \(t=0\) leaves the nonic
\[
 f_*(t)=t^9+90t^8+1996t^7-839t^6-29942t^5+3899t^4+
        113892t^3-18095t^2-53271t+4077 .
\]
Sturm count gives nine real roots. The factor degrees at 11, 23 and 7 are \(9\), \(1+8\) and \(2+7\), respectively. The Galois group is transitive, doubly transitive by the eight-cycle, and contains a transposition by taking the seventh power. Hence it is \(S_9\).

To see how freely the roots vary, put \(d=1+t^2\), \(X=t((t^2-3)d+3c)\), \(Y=t^2d+c\), and \(N=d^2\,\mathrm{conic}(X/d,Y/d)\). At the example, \(N=t f_*\). In coefficient space of degree at most ten the following eleven vectors are independent
\[
 X^2,XY,Y^2,Xd,Yd,d^2,\ \partial_cN,\ N',tN',t^2N'-10tN,\ f_*.
\]
Their determinant in ascending coefficients is \(8941856672986214552640000\). The first six vary the conic including overall scale. The next varies the offset. The three derivative vectors are infinitesimal projective changes of parameter on binary decics. The final vector moves just the marked root at zero. Indeed the derivative of a simple root is minus the variation of the polynomial there divided by its derivative. Evaluating at the nine retained roots has kernel spanned by \(N,f_*\). Thus the map to nine retained roots has full rank.

This is a rational parametrization of inputs with a marked extra crossing. Vary \(c\), four of the five normalized conic coefficients, the marked parameter and three projective parameters. The conic constant is forced by passing through the marked point. Near the example the normalized crossing and division by the marked linear factor are regular, so rational parameters produce rational nonics. The claimed open image follows from the inverse function theorem. Congruences on those parameters at finitely many primes, in neighborhoods of their example values, preserve density in this real open image by weak approximation. The test in Section 2 applies before reparametrizing. A known rational projective change can of course be inverted after obtaining the roots.

**Independent fields.** Already changing the terminal \(+x\) to \(+(1+\lambda)x\) gives
\[
 f_\lambda=f_*+\lambda((t^2-3)d+30)d.
\]
The discriminant \(\Delta(\lambda)\) is a squarefree degree-14 integral polynomial. Keep \(\lambda\) real-small and congruent to zero at \(7,11,23,31\). To get a fresh prime of odd discriminant valuation, take a prime outside any finite list with a simple root of \(\Delta\bmod p\). Such primes exist by Schur's elementary argument. If all prime factors of the nonzero integer values were in a finite set with product \(M\), then \(\Delta(M\Delta(0)n)/\Delta(0)\) would be integral, congruent to 1 modulo \(M\), and arbitrarily large in absolute value. Omit primes dividing the leading coefficient or the polynomial discriminant. Lift the simple root modulo \(p^2\) so the valuation is one, and impose this condition too by weak approximation. At each step exclude the ramified primes of the preceding compositum. The new quadratic discriminant field is ramified at \(p\) and so cannot belong to that compositum. Every nontrivial Galois subextension of an \(S_9\) splitting field contains its discriminant field. This proves the asserted linear disjointness.

## 5. Why a fractional linear B5 change cannot replace the construction

Here B5 means a crossing of a rational quintic graph up to affine transformations with the cubic parametrized by \((t^2,at^3+bt)\), allowing terms of degree at most one in \(t^2\) to be transferred between the curves. See [the rational B5 note](nonic-b5.md) and Sessions 61–62 of the repository's imported *RealAlgebraicsProject*. The statement concerns a *single* fractional linear transformation of the nine input roots, with a freely chosen tenth entry. It does not concern changing to a different primitive element by a general higher-degree polynomial.

For ten entries \(y_i\) with moments \(m_j=\sum_i y_i^j\), B5 requires \(m_1=m_3=m_5=0\). Newton's identities followed by depressing the quintic give its cubic and quadratic coefficients
\[
 B_3=(m_2^2-10m_4)/40,\qquad B_2=-(m_2^3-15m_2m_4+50m_6)/300 .
\]
For ten real entries with at least nine distinct, \(B_3<0\) by strict Cauchy–Schwarz on the squares. The ratio \(B_2^2/B_3^3\) must be rational, since shifting and scaling the abscissa, scaling the ordinate and adding an affine function preserve this ratio. An affine map carrying one quintic graph to another must have its first coordinate independent of the original ordinate by degree comparison.

Here is a certificate working for **every monic rational nonic congruent to \(f_*\) at 31** with nine distinct real roots. Write \(g(z)=\prod(z-t_i)\) for that nonic. For a finite pole \(z\ne t_i\) every fractional linear choice, up to overall scaling, has entries
\[
 y_i=\delta_i+h,\quad \delta_i=9g(z)/(z-t_i)-g'(z),\qquad y_{10}=-9h .
\]
The polynomials \(\delta_i\) have degree at most seven. Their leading coefficients at degree seven are \(9t_i-\sum t_j\), giving the affine case at infinity. With \(p_j=\sum_{i=1}^9\delta_i^j\), the two equations left are
\[
 L_3=p_3+3p_2h-720h^3,\quad
 L_5=p_5+5p_4h+10p_3h^2+10p_2h^3-59040h^5 .
\]
The checker obtains all \(p_j\) by Newton's identities, using \(g^{k-1}g^{(k)}/k!\) for the elementary symmetric functions of \(g(z)/(z-t_i)\).

The resultant in \(h\) has degree at most 105 in \(z\), by assigning weight seven to \(h\). Its leading coefficient at 105 is nonzero modulo 31, which also excludes the affine case. A factor \(g^3\) is automatic. Near \(z=t_i\), choose \(h\) to center the other eight entries. Each of those eight is \(O(z-t_i)\), and the remaining two are opposites. Both equations then vanish to order at least three. The polynomial Bézout identity for the resultant proves divisibility.

Divide out \(g^3\). The remaining polynomial \(M\) has degree 78 and unit leading coefficient at 31. Every eligible pole is a root of \(M\), hence integral at every place above 31. The linear subresultant \(a(z)h+b(z)\) also vanishes at a common solution. Its coefficient \(a\) is a unit modulo \((31,M)\). Thus \(h\) is integral there too, and we compute in the finite algebra \(\mathbb F_{31}[z]/(M)\) with \(h=-b/a\). Put
\[
 U=m_2^2-10m_4,\qquad V=m_2^3-15m_2m_4+50m_6,\qquad I=V^2/U^3 .
\]
The checker verifies that \(U\) is a unit and \(\gcd(M,I^{31}-I)=1\). Therefore no residue of \(I\) can lie in the prime field. A rational \(I\) would be integral at 31 and reduce to an element of the prime field. This contradiction excludes B5, since \(B_2^2/B_3^3\) is a fixed nonzero rational multiple of \(I\). All computations use the same reduction for the whole congruence class. The property is also invariant under real fractional linear reparametrization of the nine roots.

## 6. Verification and scope

Run `python check_offset.py` with SymPy. It checks the algebraic identities, ordinary and exceptional elimination formulas, example, rank, discriminant pencil and modular obstruction. The arguments about the toolkit, field extensions, density and reduction are mathematical proofs for review. No Lean formalization is claimed.

For every totally real nonic field the nine real embeddings identify its scalar extension to the reals with \(\mathbb R^9\). A rational basis therefore lets one pick a generator arbitrarily close to the ordered roots in Section 4. This supplies real projective parameters near the example. To use Sections 1–3 those projective parameters must be reachable, or one must choose another generator that already has the untransformed shape. The sextic and cubic solve the **marked root and offset** problem, leaving this separate difficulty. Nothing here implies closure under all real nonics or a solution with trinomials and octics alone.

