# Constructions for all totally real fields of root discriminant at most 14

**Theorem.** Let \(P\) be the field from the PowerPoint toolkit in `Pptc/Defs.lean`. Every embedding of every totally real number field \(K\) with
\[
                 |D_K|^{1/[K:\mathbb Q]}\le14
\]
has image in \(P\). The same holds for the compositum of their normal closures. In particular the six primitive nonics in this range yield six linearly disjoint totally real \(S_9\) splitting fields inside \(P\).

This is unconditional, using Voight's published enumeration and the repository's real octic theorem. It uses rational quintic graphs and cubic Béziers. It does not establish the claim with the MathOverflow operations and octics alone. Nor does it establish that every totally real nonic is reachable.

## Which fields must be constructed?

[John Voight, *Enumeration of totally real number fields of bounded root discriminant*, corrected version](https://jvoight.github.io/articles/ANTS144-fixed-errata-052714.pdf), Theorem 2 and the table of nonic fields at the end, give 1,229 fields, all of degree at most nine. Eleven are nonics. Five have a cubic subfield, so two cubic steps suffice in each real embedding. Every degree through eight is covered by the real octic theorem in `Pptc/Octic/Main.lean`. The six remaining fields were selected by this enumeration independently of the drawing construction.

## The construction

Let \(f\) be a defining polynomial, \(K=\mathbb Q[\alpha]\), and \(u=U(\alpha)\). Define \(s=\operatorname{Tr}u\). We exhibit nonconstant generators satisfying
\[
          \operatorname{Tr}u^3=s^3,\qquad \operatorname{Tr}u^5=s^5 .
\]
These traces mean the traces of the indicated powers. For the ten entries consisting of the nine conjugates of \(u\) and \(-s\), the first, third and fifth power sums vanish. Newton's identities give
\[
           (T+s)\chi_u(T)=E(T^2)+aT^3+bT,\qquad \deg E=5. \tag{1}
\]
This is the B5 construction of the repository's imported *RealAlgebraicsProject*, Sessions 61–64. Here the witnesses are integral, so \(E\) has rational coefficients as required.

Draw the graph \(Y=E(X)\) and a cubic Bézier with parameter \((X,Y)=(t^2,-at^3-bt)\). Any bounded rational parameter interval works after rescaling to the unit interval and changing to the Bernstein basis. For each intended conjugate, choose the interval to contain it in its interior and no other root of (1). This is possible by real root isolation. The intersection therefore consists of one point. Read its first coordinate and take the square root with the sign of the chosen parameter. Invert the basis change from \(1,u,\dots,u^8\) to \(1,\alpha,\dots,\alpha^8\) to recover the chosen conjugate of \(\alpha\) by field arithmetic. All conjugates are obtained, so their splitting field is included.

## Explicit certificates

In the order of the six fields below, \(U\) is specified by its coefficients **starting with the constant term**. Each \(\alpha\) is a root of Voight's polynomial in the corresponding row. The exact [checker](check_voight.py) includes those polynomials as well.

| Field discriminant | Coefficients of \(U\) | \(s\) |
|---:|---|---:|
|9685993193|2, −1, −15, −1, 23, 0, −9, 0, 1|2|
|11779563529|11, 12, −74, −30, 120, 14, −52, −3, 6|4|
|16898785417|−9, −29, 32, 66, −41, −40, 19, 7, −3|−2|
|18625670317|2, 11, −13, −21, 8, 9, −1, −1, 0|−2|
|18756753353|−2, −10, 24, 31, −30, −21, 13, 4, −2|−4|
|20370652633|−27, −25, 243, 136, −465, −175, 226, 37, −26|2|

For example the smallest field has
\[
 f(X)=X^9-9X^7+24X^5-2X^4-20X^3+3X^2+5X-1 .
\]
In the original generator the trace is zero but the fifth power sum is 10. With the new generator \(u=\alpha^8-9\alpha^6+23\alpha^4-\alpha^3-15\alpha^2-\alpha+2\), identity (1) becomes
\[
 (T+2)\chi_u(T)=T^{10}-11T^8+43T^6-70T^4-T^3+40T^2+3T-2 .
\]
The two curves are \(Y=X^5-11X^4+43X^3-70X^2+40X-2\) and \((t^2,t^3-3t)\).

For a concrete instance restrict the Bézier to \(-1/3\le t\le-1/4\). The polynomial on the right of (1) has one root there by Sturm count. Read \(t=-\sqrt X\) from the crossing. The smallest root of \(f\) is
\[
       -1+3t-6t^2-10t^3+14t^4+6t^5-7t^6-t^7+t^8 .
\]

The [drawing data](nonic-controls.txt) give the inverse polynomial and all four rational control points for each of the 54 requested embeddings. Roots are indexed in increasing order of the original generator. The list for \(E\) starts with its leading coefficient. The inverse starts with its constant term. Use the sign of the recorded interval to recover \(t\) from \(X\). Run `python check_voight.py --draw` to regenerate and check the data, including the root ordering by rational interval arithmetic. The interval for the smallest root in that file is narrower than the simple one just given.

## Verification and independence

Run `python check_voight.py` with Python 3.10 or later and SymPy. It checks irreducibility, the real root counts, the polynomial discriminants, the two trace equations, (1), generation and the inverse polynomial identity by exact matrix arithmetic. The original search used PARI integral bases, small integer combinations of the eight nonscalar basis vectors and integer shifts. A numerical filter on the cubic equation reduced the number of fifth powers to test. Only the exact certificates enter the proof. Completeness of the field list relies on Voight.

The checker also verifies factorizations of types \((1,8)\) and \((2,7)\) at two unramified primes per row. Transitivity and an eight-cycle give double transitivity. The seventh power of the other permutation is a transposition. Its conjugates give all transpositions, proving \(S_9\). The six polynomial discriminants are pairwise coprime. Consequently each successive splitting field intersects the compositum of its predecessors in a field unramified at every finite prime of \(\mathbb Q\). By Minkowski's discriminant bound that field is \(\mathbb Q\). Thus the Galois group of the sixfold compositum is \(S_9^6\).

The search supplies rational points on six prescribed twists. The [local result](nonic-b5.md) holds for arbitrary fields. There is no uniform bound here on how far one must search, or a proof of existence outside this range.

