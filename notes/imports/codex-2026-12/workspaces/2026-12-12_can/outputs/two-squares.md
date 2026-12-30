# Two simultaneous squares in a prescribed nonic field

This note uses the offset method in the repository's Y1a, Q3 and R2. Write P for the full construction field. The original [MathOverflow operations](https://mathoverflow.net/questions/518307) do not include the offsets in Section 5.

**Result.** Let K be any totally real field of degree nine. There are a real field B of degree at most three over the rationals and two fixed nonproportional positive definite binary quadratic forms Q and R over B such that
\[
 Q(s,1)=u^2,\qquad R(s,1)=v^2
\]
has solutions in \(K\otimes B\) whose nine real slope coordinates are dense in \(\mathbb R^9\). We fix the chosen embedding of B throughout. The slopes can be required to generate this algebra over B. In the primitive case the algebra is a field. All these solutions can be generated using a single integral multiplier on one genus-one curve. In particular this gives exact simultaneous squares with a fixed pair of forms even for the prescribed nonic fields of large discriminant. The coordinates here are elements in a presented degree-nine algebra. Their real numerical values are still to be constructed.

Section 5 shows how **six** simultaneous forms, subject to two explicit open rank tests, would recover all roots by offsets and one real octic. The previous joint linear argument used seven forms in degree nine. This leaves a gap of four forms. Neither density nor separate successes with different slopes fill it.

## 1. A rational quartic with nine conjugate points

Choose an algebraic integer b generating K with conjugates \(b_i\). Require that the vectors \((\sigma b_1,\ldots,\sigma b_9)\), as \(\sigma\) runs over the Galois group of the normal closure, span dimension nine over that closure. This is possible. Approximate a real vector with one entry 1 and the others 0 in the nine embeddings, then clear denominators. By transitivity nine permutations give a nonzero determinant. Choose a prime \(p>3\), outside \(7,11,31\), unramified in this closure and avoiding the norm of this determinant.

Take a small positive rational number \(e\) with positive valuation at \(11,31,p\), for instance their product divided by a sufficiently large integer coprime to that product. Put
\[
 f(t)=\prod_i(t-e b_i),\quad F=(t-1)f(t).
\]
Take the unique monic quintic r for which \(q=r^2-F\) has degree at most four. The coefficients of powers 9 down to 5 are matched one at a time by dividing by two. When \(e=0\) this gives
\[
 r_0=t^5-t^4/2-t^3/8-t^2/16-5t/128-7/256,\qquad
 65536q_0=2688t^4+768t^3+324t^2+140t+49 .
\]
This quartic is strictly positive on the real projective line and its discriminant before multiplication by 65536 is \(3^5 7^9/2^{71}\). Positivity follows also by completing squares on the pairs of terms with negative signs after replacing t by \(-t\). The checker uses exact real root counts.

For small e the compact smooth quartic model \(E:y^2=q(t)\) is therefore a genus-one curve with two real components, and good reduction at the three indicated primes. Use the rational origin \(O=(1,r(1))\). The points
\[
 P_i=(e b_i,r(e b_i))
\]
are conjugate and defined in the respective original fields. All ten points are prescribed by the intersection with \(y=r(t)\).

## 2. Independence, including the sum

We prove that no nonzero integral linear combination of the nine points is torsion. For the elementary reduction facts used below see Silverman, [The Arithmetic of Elliptic Curves, Chapter IV](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=142). In a local parameter at the origin the sum is \(X+Y+O((X,Y)^2)\) over the valuation ring. Thus in the kernel of reduction torsion has residue characteristic power order. Over an unramified field of odd residue characteristic p this kernel is torsion free. Indeed the quadratic coefficient of multiplication by p is a multiple of \(\binom p2\) by iterating the addition law. If the parameter has integral valuation \(m\ge1\), the linear term of multiplication by p has valuation \(m+1\), strictly below all the rest.

At 11 and 31 all the \(P_i\) reduce to \(A=(0,-7)\) and O to \(D=(1,63)\), using the ordinate \(Y=256y\) in the reduced model. The order of \([A-D]\) is 3 at 11 and 2 at 31. Here is a small check. For \((l,m)=(11,3),(31,2)\), seek
\[
 (a(t)+b(t)Y)/(t-1)^m,\qquad \deg a\le m,\quad \deg b\le m-2 .
\]
Impose vanishing of the first m Taylor coefficients of the numerator at A and at the point \((1,-63)\). The two square matrices of order \(2m\) are singular modulo l, as verified in check_two_squares.py. The numerator cannot vanish identically for a nonzero solution. There is no pole at infinity or over 1 except possibly at D, and there is a zero of order at least m at A. Thus the divisor is \(m(A-D)\), proving the claims as A and D are distinct and m is prime.

Consequently the rational point \(\sum_i P_i\) reduces to zero at 11 and to a point of order two at 31. It cannot be torsion. Averaging a torsion relation over the Galois group now shows that its coefficients \(m_i\) sum to zero.

At a prime above p the nine points reduce to the same smooth point with nonzero ordinate. Use the local parameter t near the lift \((0,\sqrt{q(0)})\) with the corresponding residue sign, which exists by Hensel. After translating that lift to the origin, a formal parameter takes the values \(u e b_i+O(e^2)\) for a common unit u, since translation is an isomorphism and t is a parameter there. Translation leaves a sum-zero relation unchanged. Such a torsion relation is zero by the unramified kernel calculation. Divide its coefficients by a common power of p if necessary, still obtaining a torsion relation. Applying each Galois permutation, dividing the parameter equation by \(u e\) and reducing gives
\[
 \sum_i m_i\,\sigma b_i=0\pmod{\mathfrak p}
\]
for all permutations from the group. This contradicts the unit determinant and proves independence.

## 3. From one point to two fixed square forms

The identity component of \(E(\mathbb R)\) is a circle. The multiples \(([2k]P_i)_i\) are dense in the product of nine such circles by the torus form of Kronecker's theorem. Indeed a character killing the generated subgroup would give a nonzero integral relation among the doubled points. The t-coordinate on either component covers the whole real projective line by strict positivity of the quartic. All the multiplications use rational group operations in K.

Consider the partition of the four complex roots of q into the two upper half-plane roots and the two lower ones. The projective involution J interchanging the two roots within each pair is unique. For existence, a real fractional linear change puts the roots at \(\pm ia,\pm ib\), where \(a,b>0\) are distinct. For instance map the circle through the two upper roots orthogonal to the real line to the imaginary axis, using a translation for a vertical line. In this coordinate J sends \(t\) to \(-ab/t\). Uniqueness follows from three images, and the Galois orbit of the partition has size at most three. Thus J has a matrix M over a real field B of degree at most three. It has trace zero and positive determinant d.

Write \(q_h\) for the binary quartic. Choose a B-basis U,V of the two-dimensional space of binary quadratics satisfying \(H(MX)=-dH(X)\), and a nonzero W in the complementary eigenspace with sign plus. There are unique binary quadratic forms over B satisfying
\[
 W^2=Q(U,V),\qquad q_h=R(U,V).
\]
To check all statements over the reals use the above normalized coordinate and \(U=t^2-ab,\ V=t,\ W=t^2+ab\) in the affine chart. Then
\[
 Q=U^2+4abV^2,\qquad R=C(U^2+(a+b)^2V^2),\quad C>0 .
\]
Linear algebra descends the identities to B. Positivity and nonproportionality are independent of the chosen bases. The real map \(U/V\) is surjective since \(t-ab/t\) is.

At the multiples above take
\[
 s=U(t,1)/V(t,1),\quad u=W(t,1)/V(t,1),\quad v=y/V(t,1).
\]
Avoid poles and coincident slopes using open neighborhoods in the product. This proves the theorem. Distinct coordinates give a generator by the Vandermonde determinant. For a primitive nonic its minimal polynomial stays irreducible over B. Indeed \([KB:K]\le3\) is divisible by \([B:\mathbb Q]\) when the latter is two, and in the cubic case reducibility of the cubic over K would put a cubic subfield in K.

## 4. Two explicit inputs

The script checks the unmodified generators of the repository's \(q_3\) and \(\mathrm{PSL}_2(8)\) examples. Take respectively
\[
 (p,e)=(41,1271/90909091),\qquad(17,527/90909091).
\]
The modulo p polynomials are irreducible and the nine Frobenius powers of the residue generator form a normal basis. This supplies the required unit determinant. Indeed the matrix of conjugate rows is the embedding matrix of that basis over the finite field, nonsingular by separability. The check also verifies positivity, smoothness, the two local order calculations, and the real rank example below. Run python check_two_squares.py with SymPy and assertions enabled.

## 5. Six square forms suffice under two open rank tests

Suppose the nonic is still irreducible over P, since otherwise every real root is available by degree eight. Let \(s\in K_P=K\otimes P\) be a generator, with conjugates \(s_i\), and let
\[
 \rho_j^2=Q_j(s),\quad \rho_j\in K_P,\quad Q_j(t)=a_j t^2+2b_j t+d_j,\qquad 1\le j\le6
\]
with positive definite forms over P. Use the chosen signs in each embedding to set \(h_j(s_i)=\rho_{ji}\) for the local branches \(h_j=\pm\sqrt{Q_j}\). Write \(D_c h=(t-c)h'-h\). The tests are

1. The six columns \((h_j''(s_i))_i\) are independent. The entries are \((a_jd_j-b_j^2)/\rho_{ji}^3\).
2. For some index i, the following eight columns on the eight remaining rows k have nonzero determinant,
\[
 1,\quad (D_{s_i} h_j)(s_k)\ (1\le j\le6),\quad 1/(s_k-s_i).
\]

These tests do occur on an open set of real data. Take \(s_i=0,1,\ldots,8\), \(Q_j=t^2+j\), all positive signs and omit the zero slot in the second test. The checker proves nonvanishing with rational bounds. This is a split example only.

**The missing parameter is an octic.** Use a rational pole z away from the slots and the two base functions \(g_m=(t-z)^{-m}\), \(m=1,2\). Take the determinant with columns
\[
 1,\quad D_c h_1,\ldots,D_c h_6,\quad D_c g_1,D_c g_2
\]
evaluated at the nine slots. Up to a fixed nonzero factor this is a polynomial over P of degree at most eight in c, by writing each column in a fixed P-basis of the field. In fact
\[
 D_c g_1=-2/(t-z)+(c-z)/(t-z)^2,\qquad
 D_c g_2=-3/(t-z)^2+2(c-z)/(t-z)^3 .
\]
Multiply row i by \((s_i-z)^3\) and let z tend to \(s_i\). Only the last entry survives, with value \(2(c-s_i)\). At \(c=s_i\) the complementary minor is precisely the second test up to a nonzero factor. Therefore for all sufficiently close rational z the determinant has a simple real root near \(s_i\), and the complementary minor stays nonzero there. The root belongs to P by the real octic rule. The one-dimensional column relation is over P with nonzero last coefficient.

**Regular base and offsets.** Choose z also to make the six second derivatives together with \(g_1'',g_2''\) independent. To see this is possible, quotient the nine-dimensional real column space by the first six derivative columns. The image of \(((s_i-z)^{-3})_i\) spans this three-dimensional quotient as z varies, by the distinct poles. It and its z-derivative are generically independent, since otherwise every ratio of two nonzero coordinates would be constant. This excludes at most finitely many z.

Let H be the linear combination of the eight functions from the column relation, with the constant column kept separate. Its curve is
\[
             (x,y)=(H',tH'-H).
\]
The base with \(H=A g_1+B g_2\) has both coordinates polynomial of degree at most three in \(1/(t-z)\), so is a cubic Bezier on a bounded parameter interval. Its derivative in t is \((1,t) H''\), as it is after each addition. The coefficient B is nonzero. By derivative independence no partial sum can have zero second derivative at even one selected embedding, since that would be a zero in the field and hence in all slots.

For clarity on real signs, one draws a separate short arc for each desired embedding. To add \(\lambda h_j\), let \(n=(t,-1)^T\) and choose a real matrix L over P such that
\[
 LL^T=\begin{pmatrix}a_j&-b_j\\-b_j&d_j\end{pmatrix}=M_j.
\]
Apply \(L^{-1}\), offset by the appropriate signed distance of magnitude \(|\lambda|\), then apply L. The new summand is \(\lambda M_j n/h_j\), exactly the prescribed pair of coordinates, since the transformed normal is proportional to \(L^T n\). This only uses positive square roots, affine maps and the offset rule. Choose the original rational parameter interval sufficiently short for all partial curves to be regular and injective by a nonzero coordinate derivative. Each offset acts on the entire current arc.

**Recovery.** The column relation says that \(y-cx\) takes a P-value at the chosen slot. Intersection with that line is isolated since its derivative along the last arc is \((t-c)H''\) and \(s_i\ne c\). Shrinking the rational parameter interval ensures uniqueness. The abscissa \(H'(s)\) must generate the field in the situation of the assumed irreducible nonic. First it cannot belong to P. Otherwise differentiating the determinant in c gives zero there, since the derivative of the matrix applied to its kernel vector is \(-H'(s)\), a multiple of the first column. More explicitly one can replace the last column by the fixed kernel combination divided by its last coefficient, then differentiate at its zero. This contradicts simplicity. A proper intermediate field of degree three is excluded by real cubic closure. Thus one can recover the prescribed root by P-linear algebra in powers of the abscissa. In fact the intersection already contradicts irreducibility by making that abscissa a P-number.

Consequently any six-form solution passing the two tests suffices. The determinant proof spends one octic in the line parameter, beyond the purely linear method of Q3. Sections 1-4 supply two forms in the actual field. No construction of the other four at the same slope is established here.
