# Totally real nonics with the PowerPoint operations

## What is proved

Let \(K\) be **any** degree-nine number field. Set \(A=K\times\mathbb Q\) and \(p_j(y)=\operatorname{Tr}_{A/\mathbb Q}(y^j)\). Consider
\[
 V_A=\{p_1=p_3=p_5=0\}\subset\mathbb P(A).
\]

**Local theorem, with a finite computer check.** For every place \(v\) of \(\mathbb Q\), \(V_A\) has a smooth \(\mathbb Q_v\)-point. The result includes wild ramification. No restriction on the Galois group or the discriminant is needed.

**Consequence for the full toolkit.** If a totally real rational nonic has a root outside the PowerPoint field, its \(V_A\) supplies a counterexample to the Hasse principle with trivial Brauer obstruction on a smooth projective rationally connected sixfold, subject to the geometric argument in Section 6. In particular the Colliot-Thélène conjecture for those varieties would give every totally real rational nonic. The local theorem is unconditional. I have no unconditional proof of the required rational point.

**Provenance.** This builds on the repository's imported *RealAlgebraicsProject* notes, Sessions 61–62 (B5), 63–64 (the rational construction, pairing points and tame cases), and 65–66 (geometry and isolated plane tests). The contribution here is a uniform local proof closing the outstanding ramified cases, including a new deformation at two nonzero triple values, exhaustive small-prime certificates with an independent integer checker, and a shorter geometric argument using linear sections. The geometry is a proof for review, not a Lean proof. The file paths in the repository are under `notes/imports/RealAlgebraicsProject/claude`.

## 1. Why the rational point solves the prescribed nonic

Write \(y=(u,-\operatorname{Tr}u)\). The equations on the nine rational coordinates of \(u\) in \(K\) are
\[
        \operatorname{Tr}(u^3)=(\operatorname{Tr}u)^3,\qquad
        \operatorname{Tr}(u^5)=(\operatorname{Tr}u)^5.                  \tag{1}
\]
If \(K\) has a proper nontrivial subfield, it is a tower of two cubics and the chosen real embedding is accessible. Otherwise any projective rational solution of (1) generates \(K\), since \(9a^3=(9a)^3\) for rational \(a\) implies \(a=0\).

Newton's identities give
\[
       (T+\operatorname{Tr}u)\chi_u(T)=E(T^2)+R(T),
       \quad \deg E=5,\quad R(T)=aT^3+bT ,
\]
with **rational** coefficients. Here \(\chi_u\) is the characteristic polynomial of multiplication by \(u\). Cross the rational quintic graph \(Y=E(X)\) with the cubic Bézier parametrizing \((t^2,-R(t))\) on a suitable rational interval. A rational affine change of parameter to the unit interval gives rational Bézier controls by the Bernstein basis. The intersections are finite, and a rational rectangle isolates any desired crossing. The repository's constructors are `poly_graph`, `cubic_bezier`, `restrict` and `inter_x` in `Pptc/Defs.lean`. Take the signed square root of the first coordinate to recover the desired embedding of \(u\). The original element is a rational polynomial in \(u\), obtained by linear algebra.

In particular no separate genericity or weak approximation assumption on the rational solution is needed. The restriction to a rational quintic graph is essential. A point with arbitrary reachable coefficients need not provide such a graph. This construction uses tools beyond the trinomials and octics of the [MathOverflow question](https://mathoverflow.net/questions/518307).

**Example in the repository.** The input called \(q_3\) in `notes/algebraic/D0.md` is
\[
 X^9-4X^8-148X^7+461X^6+6268X^5-13296X^4-81715X^3+
 88440X^2+151202X+1 .
\]
It has nine real roots by Sturm count. The squarefree factor degrees at 41, 29 and 11 are respectively \(9\), \(1+8\) and \(2+7\). Hence its group is transitive, doubly transitive by the eight-cycle, and contains a transposition by taking the seventh power. It is \(S_9\). It is included in the theorem. No rational B5 generator for it is claimed.

## 2. Reducing the local problem

All subsequent local algebras are étale over \(k=\mathbb Q_p\) unless stated otherwise. Smoothness is easy to test after extending scalars to an algebraic closure. The gradients of the three equations have rows \(1,3y_i^2,5y_i^4\), so three distinct squared values give rank three. At the real place one can choose at least two opposite pairs of distinct nonzero magnitudes and fill the rest by zero. A complex slot supplies the pair \(it,-it\), and two real slots supply \(t,-t\). This works for every signature.

**Splitting off a quadratic algebra.** Suppose \(A_k=Q\times B\) with dimensions \(2,8\), allowing \(Q=k^2\). It suffices to have a smooth nonzero point on
\[
                     [w]_B=[w^3]_B=0.                               \tag{2}
\]
Smoothness here means that \(w^2\) is not scalar. Choose \(\epsilon\in Q\) with trace zero and \(\epsilon^2=D\in k^\times\), and choose \(a\in B\) with \([a]_B=1\). For \(w\) trace zero put
\[
 y=(\epsilon-\lambda^5 b/2,\ \lambda(w+\lambda^4 b a)).
\]
Its trace vanishes. Divide \(p_3,p_5\) by \(\lambda^3,\lambda^5\), respectively. The resulting polynomials at \(\lambda=0\) are
\[
                      [w^3]_B,\qquad [w^5]_B-5D^2 b .
\]
At a smooth solution of (2) the first has nonzero differential in \(w\) on the trace hyperplane, and the second has nonzero derivative in \(b\). Solve at zero and continue by the local implicit function theorem to small nonzero \(\lambda\). Rank is preserved, so the resulting point is smooth.

If \(B\) itself has a degree-two factor or two degree-one factors, a nonzero trace-zero element of that quadratic algebra extended by zero solves (2) smoothly. Thus the only partitions of eight requiring a test are
\[
           (8),\quad(7,1),\quad(5,3),\quad(4,4),\quad(4,3,1).
\]
If \(K_k\) has a degree-one factor, pair it with the extra scalar in \(A_k\). If it has a quadratic factor, use that. In the absence of both, the full nine-dimensional test (1) only needs
\[
                       (9),\quad(6,3),\quad(5,4),\quad(3,3,3).
\]
These lists index all products of local fields, not just unramified splitting types.

## 3. All primes \(p\ge11\)

In these degrees ramification is tame. Write a field factor as \(U_f(\pi)\) with \(U_f/k\) unramified of degree \(f\), and \(\pi^e=p\xi\) with \(\xi\in U_f^\times\) a unit when \(e>1\). This description follows by taking a uniformizer, lifting the residue of its \(e\)-th power divided by \(p\) to \(U_f\), and removing the principal unit by Hensel's lemma. The relative trace of \(\pi^j\) vanishes unless \(e\mid j\).

For (2) use a factor of degree \(4,5,7\) or \(8\) in each listed partition. If \(e>1\), it is \(2,4,5,7\) or \(8\). For \(e\ge4\) the uniformizer works. For \(e=2\), take \(a\pi\) with \(a\in U_f\) making \(a^2\xi\) nonscalar, possible since \(f\ge2\). An unramified even factor of degree at least four contains the unramified quadratic subfield, over which one can instead use the involution of order two of the whole factor: choose an anti-invariant element for that involution with nonscalar square. Explicitly start with any nonzero anti-invariant element and scale by the fixed field, of degree at least two. For an unramified odd factor of degree \(5\) or \(7\), reduce to the trace-zero hyperplane over the residue field. Its dimension exceeds three. Chevalley–Warning gives a nonzero zero of the trace cubic. Its square cannot lie in the ground field since the residue extension has odd degree and a scalar of trace zero must vanish. The point is smooth and lifts. Extend by zeros outside the chosen factor.

For (1) the type \((5,4)\) is immediate from the four-dimensional factor. The preceding choices in that factor have vanishing first, third and fifth moments, at least two distinct nonzero squares and a further zero outside the factor.

For a degree-nine field, \(e=9\) is immediate using \(\pi\). If \(e=3,f=3\), use \(a\pi\) and solve \(\operatorname{Tr}_{U_3/k}(\xi a^3)=0\). Modulo \(p\) this is a smooth plane cubic, since over the algebraic closure it is diagonal with nonzero coefficients. Hasse–Weil gives a point and Hensel lifts it. The first and fifth traces vanish automatically. If the field is unramified, apply Chevalley–Warning to (1) in nine variables, since \(3+5<9\). A nonzero residue element outside the ground field has odd orbit length 3 or 9, and so does its square. A nonzero scalar would require \(9=9^3\) in the residue field, impossible for \(p\ge11\). Thus a nonzero solution is smooth and lifts.

**Deformation with six nonzero slots.** This deals with the remaining types without a search at large primes. Suppose \(A_k=C\times D'\) of dimensions \(6,4\) and \(C\) contains \(\epsilon\) with \(\epsilon^2=d\in k^\times\), \([\epsilon]_C=0\). Its two geometric values each occur three times. This holds for a product of two cubic fields using \(1,-1\), and whenever a sextic field contains a quadratic subfield. In particular it covers type \((3,3,3)\). A tame sextic in \((6,3)\) either has even residue degree or \(e=2\) or 6. For odd residue degree and \(e=2\) over \(U_3\), the trace-zero quadratic generator scaled to have nonscalar square works directly, extending by zero. For \(e=6\) the uniformizer works directly. The even-residue-degree cases use the deformation.

Choose \(v\in C\) satisfying \([v]=[\epsilon v]=0,\ b=[\epsilon v^2]\ne0\). The bilinear form \([\epsilon v w]\) is nondegenerate on the complement specified by those two linear equations, since on \(\langle1,\epsilon\rangle\) its Gram matrix has zero diagonal and off-diagonal \(6d\). Choose \(w\in D'\) with \([w]=0,\ c=[w^3]\ne0\). The cubic is not identically zero on the trace hyperplane, as seen over an algebraic closure using \((1,1,1,-3)\).

Set \(y=(\epsilon+\lambda^3s v+\lambda^6 h,\ \lambda^2 t w-3\lambda^6 h/2)\). Its trace vanishes. After division by \(\lambda^6\) the two equations at zero become
\[
              18d h+3b s^2+c t^3=0,\qquad 30d^2 h+10d b s^2=0 .
\]
Eliminating \(h\) gives \(ct^3=3b s^2\). Write \(r=3b/c\). Choose \(t=r,\ s=r\) and solve for \(h\). The derivative in \((h,t)\) has nonzero determinant. The implicit function theorem again gives smooth points at small nonzero \(\lambda\). This finishes the large primes.

## 4. Finite certificates for \(2,3,5,7\)

For each degree and prime, use [PARI/GP's padicfields](https://pari.math.u-bordeaux.fr/dochtml/html/Polynomials_and_power_series.html) with flag 1, which supplies representatives up to isomorphism. Count products up to reordering equal-degree factors, including repetitions. The generator and the independent checker use the nine partition types in Section 2.

| prime | representatives in degrees 1 through 9 | cubic tests (2) | two-equation tests (1) |
|---:|---|---:|---:|
|2|1, 7, 2, 59, 2, 47, 2, 1823, 3|3717|219|
|3|1, 3, 10, 5, 2, 75, 2, 8, 795|95|1775|
|5|1, 3, 2, 7, 26, 7, 2, 11, 3|107|203|
|7|1, 3, 4, 5, 2, 12, 50, 8, 7|101|85|

For (2), on an affine line \(a(z)\) use \(w=a-[a]/8\). The scalar polynomial tested is
\[
       R(z)=64[a^3]-24[a][a^2]+2[a]^3=64[w^3].
\]
A simple local root gives the required smooth point.

For (1), substitute an affine plane \(u(z,Y)\). Let \(F,G\) be the cubic and quintic left sides minus right sides. Verify that their leading coefficients in \(Y\) are nonzero constants. Set \(R(z)=\operatorname{Res}_Y(F,G)\). A simple \(k\)-root of \(R\) gives a smooth \(k\)-point of (1). Indeed at that root the Sylvester matrix has corank exactly one, since higher corank would force its determinant derivative to vanish. The gcd has degree one and gives a \(k\)-rational common root. At least one polynomial has a simple \(Y\)-root there. Solve that one locally for \(Y\) and factor out its linear factor. The complementary resultant is nonzero at that point. Simplicity of \(R\) therefore implies transversality of the two plane equations.

For each certificate the checker computes the integer \(R(t)\) and tests
\[
        v_p(R(t))\ge2m+1,\qquad v_p(R'(t))=m .
\]
The derivative test uses the exact difference with step \(p^{m+1}\), divided by the step modulo \(p^{m+1}\). Hensel's lemma gives a simple local root, even for the singular reductions. The largest \(m\) in the certificates is 33. All **6,302** certificates passed. The search used random planes. The verification is deterministic and uses integer arithmetic.

**Reproduction.** Keep [the Python verifier](check_b5_local.py), [field representatives](b5-fields.jsonl) and [certificates](b5-certs.jsonl) in one directory and run `python check_b5_local.py` without optimization. No packages are needed. The checker verifies coverage relative to the supplied representatives. The classification of the representatives themselves relies on PARI. To regenerate both data files use [b5-generate.gp](b5-generate.gp) with PARI/GP 2.17.3 in a fresh directory. It appends to the two files. A different ordering of representatives can change which planes are used.

## 5. What this does and does not yield globally

Smooth local points give adelic points on a smooth projective resolution that is unchanged over the smooth locus. A rational point on that resolution would suffice by Section 1. No argument above passes from the local points to a rational point. In particular weak approximation in the ambient vector space only approximates the equations.

## 6. The conditional implication in detail

Here is a check of the geometric input of the archive's S65. Work first over the complex numbers, where all the twists agree. A singular point has at most two different squares. If the nonzero values are among \(\pm a,\pm b\) with \(a^2\ne b^2\), then \(p_1=p_3=0\) forces equality of the positive and negative multiplicities within each pair of values, by the determinant \(ab(b^2-a^2)\). The same balance holds with one nonzero magnitude. Hence the rank-deficient locus has dimension at most one. Every component of the intersection has dimension at least six, and at full rank has dimension six. This proves the complete-intersection assertion. The variety is normal by the complete-intersection property and regularity in codimension one, and is connected by projective connectedness, so it is integral. Its anticanonical class is the hyperplane class.

**Singularities.** We check that the variety is klt (Kawamata log terminal) by taking general linear sections through each singular point. The input is [inversion of adjunction, Theorem 1.93](https://web.math.princeton.edu/~kollar/book/modbook20170720.pdf#page=56). A normal klt Cartier section here makes the ambient variety klt near it. The intervening general sections are normal locally by the complete-intersection property and Bertini away from the base point, since after one cut through the point the old singular locus there is isolated. Use a general flag so the final section and all intermediate cuts are general.

* With two distinct nonzero squared values, eliminate \(p_1,p_3\) locally. The residual Hessian is that of \(p_5-\frac53(a^2+b^2)p_3+5a^2b^2p_1\) on the common tangent kernel. Its diagonal entries before restriction are \(10y_i(2y_i^2-a^2-b^2)\). The kernel constraints say the sums of variations on the two blocks separately vanish. In each block the restricted form has radical the signed block vector, since the diagonal there is a nonzero constant times its signs. Thus the rank is six, unchanged on quotienting out the radial vector.
* With \(2h\) entries equal to \(\pm1\) and the rest zero, \(1\le h<5\), the corresponding residual function is \(p_5-\frac53p_3\) on \(p_1=p_3=0\). Its quadratic part has rank \(2h-2\) by the same restriction on the nonzero block. Whenever the rank is at least two, including the previous case, a general surface section has hypersurface quadratic rank at least two in three variables. Its singularity is isolated. Splitting off two nondegenerate variables gives the analytic form \(xy+z^l\) after a local change and rescaling, since the one-variable remainder cannot vanish identically. This is a Du Val singularity.
* For \(h=1\), use a projective slice fixing the difference of the two nonzero coordinates. The first variation of their sum vanishes by \(p_3\). In fact writing them \(1+s,-1+s\) gives \(6s+2s^3+\sum u_i^3=0\) on the other eight coordinates. Thus \(s\) has order at least three. After \(p_1\) is eliminated, the lowest term of the remaining equation is a nonzero multiple of \(\sum u_i^3\) on \(\sum u_i=0\). Its projectivization has only finitely many singularities, since all squares must agree. A general four-variable restriction gives a smooth projective cubic surface as tangent directions. Blowing up the point resolves the resulting threefold germ with discrepancy \(3-3=0\).
* With five \(+1\)'s and five \(-1\)'s, use \(p_1\) and a projective slice so the variations \(u_i\) and \(v_i\) on the two groups each sum to zero. The initial forms of \(p_3\) and \(p_5-\frac{10}3p_3\) are proportional to \(\sum u_i^2-\sum v_i^2\) and \(\sum u_i^3+\sum v_i^3\). The quadric is nonsingular and the projective intersection has only finitely many singularities. Indeed dependence of the gradients forces \(3u_i^2-2\lambda u_i\) constant on the first block and \(3v_i^2+2\lambda v_i\) constant on the second. A nonzero block has two distinct values, with ratio fixed by their multiplicities. Their sum cannot vanish because the block size is odd. The multiplier fixes their common scale, leaving finitely many projective possibilities. Thus a general six-variable slice has smooth \((2,3)\) tangent intersection in projective five-space. Blowing up the point resolves that germ with discrepancy \(5-2-3=0\).

In the last two cases smoothness of the projective tangent intersection makes the strict transform smooth along the exceptional divisor directly by the Jacobian criterion in blowup charts. This proves the klt assertion without requiring terminality. [Zhang's theorem](https://arxiv.org/abs/math/0408301) gives rational connectedness for this log Fano variety, hence for a smooth projective resolution \(X\).

**Brauer group.** Put \(U=V_{A,\mathrm{sm}}\) and choose the resolution over \(\mathbb Q\) to be an isomorphism over \(U\). Over the algebraic closure, the [factoriality theorem for local complete intersections](https://jcreinhold.github.io/sga/ii/11-application-to-the-picard-group.html) applies because the singular locus has codimension at least five. Grothendieck–Lefschetz for projective complete intersections of dimension at least three (SGA 2, XII, 3.7) gives
\[
     \operatorname{Pic}(\overline U)=\operatorname{Cl}(\overline V_A)
          =\operatorname{Pic}(\overline V_A)=\mathbb Z H.
\]
On \(\overline X\) add the exceptional prime divisors as free generators. Indeed a principal divisor supported on them would give a unit on \(\overline U\), necessarily constant by normality and projectivity of \(\overline V_A\). Pullback of \(H\) splits the restriction. The resulting Picard group is a permutation lattice, so its first Galois cohomology vanishes.

For the geometric Brauer group use [Hamm–Lê's Lefschetz theorem for quasi-projective varieties](https://numdam.org/articles/10.24033/bsmf.2023/) on the smooth complex \(U\). Two successive general hyperplanes preserve degree-two cohomology with \(\mathbb Z/n\) coefficients. Their intersection misses the singular lines, giving a smooth projective complete intersection of dimension four. Ordinary Lefschetz there shows \(H^2(U,\mathbb Z/n)\) is generated by the hyperplane class. By comparison and the Kummer sequence \(\operatorname{Br}(\overline U)[n]=0\) for every \(n\), so \(\operatorname{Br}(\overline X)=0\) by restriction to the dense open. Hochschild–Serre now gives \(\operatorname{Br}(X)/\operatorname{im}\operatorname{Br}(\mathbb Q)=0\).

**Precisely what is conjectural.** By Sections 2–4 there are local points everywhere on \(X\). The Brauer–Manin set is therefore nonempty. The [Colliot-Thélène conjecture on rationally connected varieties](https://math.mit.edu/~poonen/papers/random.pdf#page=2) would yield \(X(\mathbb Q)\ne\varnothing\). Its image gives (1), which suffices for every primitive totally real nonic by Section 1. Only the Hasse-principle part of the conjecture for these particular twists is needed. That part has not been proved here.
