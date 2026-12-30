# Real octics and a complete ordering in degree 13

Let \(F\subset\mathbb R\) be closed under taking every real root of every polynomial through degree eight and every real root of \(X^n+aX+b\) with coefficients in \(F\). The main example is \(F=M_8\) from the [question](https://mathoverflow.net/questions/518307). Write \(B=F(i)\).

**Results.**

* There is a rational one-parameter family of degree-72 equations all of whose real roots are obtainable. At \(q=31/63\) the equation is irreducible over \(\mathbb Q\), has 14 real roots and has group \(S_9^8\rtimes S_8\). None of these 14 roots can be reached from \(L\) by real octics alone. The construction uses a real octic followed by a real degree-13 trinomial. The group and real count persist for infinitely many rational inputs.
* In the space of ordered roots of real, separable trinomials of degree 13 with three real roots, configurations with **all thirteen roots** in \(B\) and coefficients in \(F\) are dense, with any prescribed labeling of the conjugate pairs. We can require that the residual nonic in the construction have group \(S_9\) over the field generated over \(\mathbb Q\) by the normalized quartic coefficients. The density conclusion also works in degree 12 with two real roots and in degree 11 with one or three.

The density statement varies the trinomial. The degree-72 result is pointwise, with its input specified. Neither asserts that the ordering of an arbitrary fixed trinomial can be recovered.

## 1. Selecting a quartic by one scalar

Given any four roots with nonzero sum, divide all roots by that sum. Write their monic quartic as
\[
 Q(X)=X^4-X^3+qX^2-rX+s.
\]
Thus \(q=e_2/e_1^2\) in the original coordinates. Define \(h_0=1\), put \(h_j=0\) for \(j<0\), and use
\[
 h_j=h_{j-1}-qh_{j-2}+rh_{j-3}-sh_{j-4}.
\]
The quotient in the division of \(X^n\) by \(Q\) is
\[
 G_n(X)=\sum_{j=0}^{n-4}h_j X^{n-4-j}.
\]
The coefficients of \(X^3,X^2\) in the remainder are \(f=h_{n-3}\) and \(g-f=h_{n-2}-h_{n-3}\). Consequently \(Q\) divides a trinomial of the required form exactly when \(f=g=0\). In that case
\[
 QG_n=X^n-h_{n-1}X-(h_n-h_{n-1}).
\]
For these three degrees both equations have degree at most two in \(s\). The Sylvester determinant \(R_n(q,r)=\operatorname{Res}_s(f,g)\) gives

| \(n\) | degree in \(r\) | leading coefficient |
|---|---:|---:|
|11|6|1|
|12|7|27|
|13|8|\(-18(6q+1)\)|

The [checker](check_orderings.py) expands all three identities. In particular for any real solution with \(q\in F\) and the indicated leading coefficient nonzero, \(r\) belongs to \(F\). Then \(s\) belongs to \(F\) as long as one equation is nonzero as a polynomial in \(s\). For \(n=13\), the coefficients of \(s^2\) in \(h_{10},h_{11}\) are \(6-3q,10-12q+3r\), respectively. For \(n=11,12\) the coefficient of \(s^2\) in \(h_8,h_9\) is \(1,3\), respectively. All uses below can exclude the finitely many exceptional scalar values. Spurious resultant roots can simply be discarded by the two equations.

## 2. An equation over the scalar field

Take \(n=13\). Put \(a=[s^2]f,\ b=[s^2]g\) and write \(ag-bf=Us+V\). For \(R=R_{13}\), work in \(F[r]/(R)\). When \(U\) is a unit set \(s=-V/U\) in that algebra. This gives the common root when \(a\ne0\), by the defining property of the resultant. Form
\[
 P_q(X)=\operatorname{Norm}_{F[r]/(R)\,/\,F}G_{13}(X).
\]
Equivalently multiply the eight monic nonics at the eight roots of \(R\). In this paragraph assume degree eight, \(a\ne0\), invertibility of \(U\), and separability of \(R,P_q\). These exclude only finitely many inputs, since they are rational-function conditions verified at one input below.

Each real root \(x\) of \(P_q\) occurs in **just one** of the eight factors. Complex conjugation preserves \(x\), so it fixes that factor's index \(r\). Thus \(r\) is a real octic root and \(s\in F\). The displayed trinomial \(QG_{13}\) recovers \(x\) directly. This proof works even when some indices are nonreal. It also gives an algorithm without needing to know the desired root in advance. Enumerate real indices, recover \(s\), take the real trinomial roots and retain those satisfying \(G_{13}=0\).

## 3. Exact example and necessity of a higher degree

At \(q=31/63\) let \(D\) be the primitive integral multiple of \(R\) and let \(P\) be the primitive integral multiple of \(P_q\) with positive leading coefficient. Here are the [expanded polynomial](polynomial72.txt) and [exact SymPy checks](check_orderings.py). Keep both files together and run `python check_orderings.py` without optimization. The equations above are an alternative compact specification. Real-root isolation gives eight distinct real roots of \(D\) and 14 of \(P\). The latter has degree 72 and is squarefree.

The table gives squarefree factor degrees modulo primes. For the nonic rows the index is a simple root of \(D\) modulo that prime, so it specifies a degree-one place of \(\mathbb Q(r)\). The script also verifies good denominators.

| Polynomial | prime | index \(r\) if needed | factor degrees |
|---|---:|---:|---|
|\(D\)|67||8|
|\(D\)|23||1, 7|
|\(D\)|17||1, 2, 5|
|\(G_{13}\)|29|12|9|
|\(G_{13}\)|53|29|1, 8|
|\(G_{13}\)|103|101|2, 7|
|\(P\)|881||1, 1, 1, 1, 2, 3, 7, 7, 49|

By Frobenius cycle types, the first three rows give a transitive group containing a seven-cycle and a transposition (take the fifth power in the last of the three rows). The seven-cycle makes it doubly transitive. Conjugating the transposition gives \(S_8\). The same reasoning with the next three rows gives \(S_9\) over \(\mathbb Q(r)\).

The group on the 72 roots preserves the eight blocks and acts on them as \(S_8\). Indeed the blocks are distinct and disjoint, and their permutation is exactly the action on the indices. A block stabilizer induces the full \(S_9\) on that block. The 147th power of the final Frobenius is a **single transposition**. It lies within a block. Conjugating first by the stabilizer and then by the full group produces all individual block transpositions. This proves the full wreath product and transitivity, hence irreducibility.

For the octics-only assertion, any finite tower from \(L\) descends to a tower over a finite solvable extension of \(\mathbb Q\) by retaining just the finitely many constants used. Consider the simple sections of the normal closure of this tower. At each step, after taking all conjugates, the new kernel embeds in a product of copies of \(S_8\). No subgroup of such a product can have \(A_9\) as a simple quotient. Filter the subgroup by successive coordinate kernels and use \(|S_8|<|A_9|\). This property persists through extensions and quotients. The normal closure of any one of our roots has \(A_9\) as a section, which is impossible in that tower.

All the displayed arithmetic conditions persist in sufficiently small neighborhoods of \(31/63\) at the indicated primes, by using the rational equations and scaling by the same constants as at the example. A simple index root lifts locally. Weak approximation gives rational parameters satisfying these conditions densely on the real line. Restricting to a sufficiently small real interval around \(31/63\) preserves the real counts as well.

## 4. From two pairs to all labels

We use the following fact about real sextics. All their complex roots belong to \(B\). After removing real roots, a residual quadratic or quartic splits over \(B\) by adjoining the sum and product of an unordered conjugate pair (at most six choices for a quartic), then using the quadratic formula. For a sextic without real roots, conjugation acts by three disjoint transpositions. The [outer automorphism of \(S_6\)](https://math.stanford.edu/~vakil/files/sixjan2308.pdf) changes this into a single transposition. In the resulting faithful action four letters are fixed by conjugation. Their individual stabilizer fields are real of degree at most six, so all four letters are fixed by the entire group. The splitting field therefore has degree two and equals \(B\), since positive elements of \(F\) are squares.

Choose two conjugate pairs as the quartic. Once its real coefficients are recovered, the quartic splits over \(B\). Adjoin all real roots of the trinomial using the permitted operation. There remain at most six nonreal roots in each of the signatures stated at the beginning. Apply the sextic fact. This recovers every label.

Here are details ensuring that the scalar \(q\) can actually be varied on every real arc. In the space of labeled distinct roots, the monodromy of \(X^n-X-t\) is \(S_n\). Its \(n-1\) simple critical points have distinct critical values, so the finite loops are transpositions generating a transitive group. This gives irreducibility of the ordered family, also allowing an overall scale. Indeed over \(\mathbb C\) any nonzero linear coefficient can be scaled to \(-1\). The sum of a given four roots cannot vanish identically, since permutation of a single label would force two roots to coincide. The ratio \(e_2/e_1^2\) cannot be constant either. If its constant were \(c\), fix three roots of sum \(u\ne0\) and second symmetric function \(v\). Every remaining root \(z\) would satisfy \(v+uz=c(u+z)^2\), an impossible polynomial identity for at least three distinct \(z\).

These are scale-invariant conditions after passing to the projective ordered curve. Hence outside finitely many points the sum is nonzero and the scalar is a local coordinate. The same holds on its real form with the indicated conjugation of labels, by local analytic continuation. On any real arc choose nearby rational scalar values, even imposing the finite-prime conditions from Section 3 in degree 13. The continued real quartic is then obtained by Section 1. Section 4 gives all normalized labels in \(B\), with their real parts and imaginary parts in \(F\). Approximate the original overall scale by real rationals. Exceptional points are reached in the limit. This proves density.

## 5. Where this leaves the original problem

This construction coordinates the entire ordering when the prescribed action on the labels over \(F\) is just complex conjugation. In the trace-curve reduction for an arbitrary target, the labels must also transform under the field embeddings of that target. The quartic chosen here need not be invariant under that action, and its normalized scalar need not be available. The construction gives no way yet to force that extra descent. The degrees used in this result are bounded by 13.

