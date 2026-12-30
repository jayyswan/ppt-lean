# Eight special values of a nonic

Let \(P\) use the full PowerPoint rules of the question. The constructions below use two ordinary cubic Béziers. The calculation builds on the two-Bézier row M1 of the repository's notes and its cubic coefficient comparison. There are no new drawing rules in the theorem.

**Theorem.** Let \(K\) be any totally real number field of degree nine. One can choose a generator with monic rational minimal polynomial \(f\) and exhibit eight distinct real solvable numbers \(r_1<\cdots<r_8\) such that

* every real solution of \(f(t)=r_i\) is in \(P\), by a single Bézier crossing per requested root after solvable operations,
* the numbers of real solutions in order are \(1,3,9,9,9,9,1,1\), with \(r_4<0<r_5\),
* the eight values form one Galois orbit. Over their splitting field the eight nonics have joint splitting group \(S_9^8\),
* the splitting field of the resulting degree-72 polynomial can be taken disjoint from any prescribed finite Galois extension of the rationals, including the normal closure of \(K\).

Thus one gets four independent, completely real, full symmetric nonics on the **same** polynomial map as the target, with precisely the same first eight power sums as the target. The normal closure of a tower using only solvable operations and roots through degree eight cannot contain even one root of any of those four nonics. Indeed such a closure has a filtration with subquotients solvable or sections of subgroups of \(S_8\), excluding \(A_9\). Taking the normal closure over the field of the eight values gives the contradiction.

**What this leaves open.** The required equation is \(f(t)=0\). Even knowledge of all the constructed roots gives no direct field-theoretic recovery, by the last assertion. Section 5 gives a second reduction retaining the target at the expense of one explicitly identified missing operation. Neither conclusion resolves the nonic problem or the original [MathOverflow question](https://mathoverflow.net/questions/518307).

## 1. A quartic followed by a quadratic

Centre the variable to kill the eighth-degree coefficient. In \(f(t+h)=\sum s_i t^i\), set
\[
\begin{aligned}
a&=s_8/3,& b&=s_7/3-a^2,& X&=t^3+at^2+bt,\\
u&=s_6-a^3-6ab,& v&=s_5-3a^2b-3b^2-2au,\\
w&=s_4-3ab^2-(a^2+2b)u-av,\\
j&=s_3-b^3-2abu-bv,& k&=s_2-b^2u-aj,& H&=s_1-bj .
\end{aligned}
\]
Direct comparison gives
\[
 f(t+h)=G(X)+(vX+k)t^2+wt^4+Ht,\qquad G(x)=x^3+ux^2+jx+s_0.
\]
The apparent weight-eight expression \(H\) has degree at most four in \(h\). Indeed if \(A,I,B,J,C,D,E\) are the coefficients of degrees seven down to one of the centred polynomial, put \(w_0=J-2AI/3,\ k_0=D-A^2I/9\). Then
\[
 v=B-A^2/3,\quad w=w_0+2hv,\quad
 H=-16vh^4-8w_0h^3-\tfrac43 Avh^2+(2k_0-\tfrac43 Aw_0)h
    +E-2A^4/81+A^2B/9-AC/3 .
\]

Take any real root \(h\) of \(H\) with \(w\ne0\). Write
\[
 R(x)=4wG(x)-(vx+k)^2,\qquad Y=2wt^2+vX+k .
\]
The identity becomes
\[
             4w(f(t+h)-r)=Y^2+R(X)-4wr.                    \tag{1}
\]
Choose \(c\) a real root of \(R'\) and \(r=R(c)/(4w)\). Then \(R(x)-4wr=4w(x-c)^2(x-d)\) for some \(d\). The second curve in (1) has a polynomial parametrization
\[
 x=d-m^2/(4w),\qquad y=m(x-c).
\]
Every real crossing off \(x=c\) occurs for real \(m\). At \(x=c\), a crossing would give a multiple root of \(f(t+h)-r\) by differentiation of (1). We use squarefree fibres throughout. Both parametrizations have degree at most three. Restrict to compact rational parameter intervals containing the wanted parameters in their interiors, convert to Bernstein form, and isolate the crossing in a rational rectangle. There are only finitely many crossings by (1). Recover \(t\) by the cubic \(X(t)=x\), then undo the shifts.

Thus all candidate levels are given by
\[
 L(r)=\operatorname{Res}_h\big(H,\operatorname{disc}_x(R(x)-4wr)\big).      \tag{2}
\]
When \(H\) is quartic and coprime to \(w\), and \(L\) is separable of degree eight, every real level comes from a real \(h,c\). Each level belongs to just one pair in the quartic-then-quadratic construction, so conjugation fixes that pair. This also proves solvability of the splitting field of \(L\).

## 2. Exact examples and reality

Run **check_nonic_levels.py** with SymPy. The two inputs are the repository's totally real \(\mathrm{PSL}_2(8)\) example and \(q_3\). For the original parameters the octics (2) are irreducible, with eight and four real roots respectively. Neither has zero as a root. The script supplies integer polynomials \(y\) of degree eight changing the generators. It forms the new \(f\) by the resultant \(\operatorname{Res}_t(f_{\rm old}(t),x-y(t))\) and checks squarefreeness. The nine images being distinct proves that the generator change is invertible.

For both new polynomials the level polynomial has eight real roots. Isolating those and the eight critical values of \(f\), the script verifies their exact order and the position of zero. As the level rises from minus infinity, the number of real roots starts at one, increases by two at the first four critical values, then decreases by two at the last four. This uses that \(f\) itself has nine distinct real roots. The decimal output is for orientation only. The intervals are disjoint by exact comparisons. The claimed counts and signs persist on an open set.

## 3. Galois verification

Let \(B=C_2^4\rtimes S_4\), acting on four pairs. The degree-72 polynomial is \(L(f(t))\), up to constant factor. Its group embeds in \(G=S_9^8\rtimes B\) by the two successive partitions. The script proves equality for each transformed input, as follows.

1. Squarefree reductions of \(L\) have types \(8,\ 1+1+6,\ 1^6+2\). On the four pairs the first two give a four-cycle and a three-cycle, generating \(S_4\) as a subgroup together. The last element switches one pair, so conjugation gives all four switches. This proves the level group is \(B\).
2. For primes with a simple residue root of \(L\), the corresponding \(f-r\) has squarefree types \(9,\ 1+8,\ 2+7\) at the primes and roots printed by the script. The simple residue root gives a degree-one place. Transitivity, double transitivity and a transposition follow, so the group over a single level is \(S_9\). Over the splitting field of \(L\) the group still contains \(A_9\) since \(B\) is solvable.
3. Write \(D(r)=\operatorname{disc}_t(f(t)-r)\). The sign character given by the product of all eight discriminants is nontrivial over the level splitting field. Otherwise it would factor through \(B\). All eight-cycles in \(B\) are conjugate, as they have a four-cycle on pairs and odd total switching parity. Yet the script finds two primes of type \(8\) with opposite quadratic characters of \(\operatorname{Res}(L,D)\). The leading coefficient correction is an eighth power. Both primes are unramified for this test.
4. The square-class relations among the eight discriminants over that splitting field form an invariant binary subspace. Any nonzero such subspace contains the all-ones vector, since an eight-cycle acts unipotently in characteristic two and has precisely this fixed line. Step 3 excludes that vector. Hence all eight signs are independent.
5. The group over the level splitting field therefore projects onto every \(S_9\) and contains elements of each possible sign pattern. Its commutator projects onto every \(A_9\). A subdirect product of nonabelian simple groups is a product of diagonals, by induction using Goursat's lemma. No two factors can be coupled here. An element odd in just one of the two acts by an outer automorphism there and an inner one on the other, incompatible with preserving a diagonal. Conjugation by an odd permutation is outer since the centralizer of \(A_9\) in \(S_9\) is trivial. This proves equality with \(G\).

## 4. Uniformity in the target field

First take the coefficients of a monic nonic algebraically independent. The arithmetic group is \(G\) by the good specializations just proved. It is also the geometric group. Here are details to check regularity.

The three characters are the signs on the four pairs, on the eight levels, and the product of the eight signs within the nonic fibres. Their square classes are represented by
\[
 \operatorname{disc}(H),\qquad \operatorname{disc}(L),\qquad
 \operatorname{Res}(L,D).
\]
For the real split specializations in the checker, the sign triples include \((+,-,+),(-,+,+),(+,+,+)\). The transformed examples give \((+,+,-)\). Hence no nonempty product is constant times a rational function square, since it takes both signs on real open sets. Unique factorization then shows independence even after algebraic closure of the constants.

The geometric group is normal. It maps onto these three signs, which generate the abelianization because the conjugate factors at each stage have the same image in every abelian quotient. It contains \(A_9^8\). Indeed it must move some level, and the commutator of such a move with a permutation supported on just one moved block has nontrivial support on that block and its image. Commuting once more inside the first block gives a nontrivial even permutation supported there alone. Normality and simplicity give all factors. The remaining quotient is solvable, so it has no nontrivial perfect quotient. Surjectivity on the abelianization now proves the assertion.

Next base change to nine independent labelled roots. This keeps the full geometric group. To see this, fix the eight nonconstant coefficients generically and vary only the constant term. Adding a constant simply translates the eight levels by the same amount and leaves all 72 points unchanged. In contrast, the polynomial with free constant term has geometric group \(S_9\) even over the algebraic closure of the field of the other coefficients. Indeed the finite branch values are generically distinct with simple ramification (use \(t^9-t\) as an example), so the transitive monodromy is generated by transpositions. The two extensions are therefore disjoint over the generic coefficient field with algebraically closed constant field.

Finally write a general element of \(K\) in a rational basis with nine indeterminates. After extending constants the passage to the nine labelled values is an invertible linear map. Thus this twisted family still has geometric group \(G\). Total reality gives the same invertible map over the reals, so the open region of Section 2 is available. Hilbert irreducibility with real approximation, applied with any prescribed finite Galois extension adjoined to the constants, gives a rational specialization preserving \(G\), disjointness and the real inequalities. This uses the same Hilbert specialization principle as Section 2 of [the independent auxiliaries note](independent-auxiliaries.md). The specialized element generates \(K\) since its nine images are distinct. This proves the theorem.

## 5. Keeping the desired level exactly

There is a related reduction which keeps \(f=0\). Here is the precise missing step. For every \(\eta>0\), a single crossing of a cubic Bézier with the positive branch
\[
          y=\sqrt{x^3+x^2+\epsilon},\qquad 0<|\epsilon|<\eta,
\]
in a short interval around an ordinary point suffices for any totally real nonic field. All drawing parameters, including \(\epsilon\), can be chosen real solvable. Either sign of \(\epsilon\) can be prescribed. The toolkit does not give this graph as a primitive.

Use the split model
\[
 X=t^3-3t,\qquad Y=X/20+t^2/50+t/40+1/5,\qquad f_*=X^3+X^2-Y^2 .
\]
The checker verifies nine distinct real roots and a simple root \(h=-5/8\) of \(H\) with \(w=-1/2500\). At that choice, completing the square in (1) recovers exactly \(X^3+X^2-Y^2\), up to translating the cubic coordinate and changing the sign of the square root. For nearby inputs take the nearby quartic root, so
\[
 f(t+h)=g(X)-Z(t)^2,\quad g=R/(4w),\qquad Z=Y_{\rm(1)}/\sqrt{-4w},
\]
where \(Y_{\rm(1)}\) denotes the ordinate in (1). Take the nearby local minimum of \(g\) at \(c\). Write \(g(c+s)=s^3+b s^2+e\), with \(b>0\) near 1. Then \(x=(X-c)/b,\ y=\pm Z/b^{3/2}\) give the displayed crossing with \(\epsilon=e/b^3\). At the model \(Y\) is strictly positive at the nine roots. For instance all roots have \(|t|<2\), and there \(X\ge-2\) and \(Y\ge1/5-2/20-2/40>0\). The sign can be fixed locally. One can use a small interval about just one of those crossings, then solve the remaining octic.

Adding a small constant to \(f_*\) changes \(e\) by exactly that constant with all other parameters fixed. Hence both signs occur on open sets arbitrarily close to zero. Approximate the corresponding nine real roots by the nine embeddings of one element of \(K\), using rational coordinates. Its polynomial is rational and the operations above require only a quartic, quadratics, and arithmetic. Recover the original generator by rational linear algebra. This gives the claimed reduction. At \(\epsilon=0\) the graph is parametrized by \((m^2-1,m(m^2-1))\), a legal Bézier. A nonzero perturbation gives a smooth cubic for sufficiently small \(\eta\). No limiting argument supplies the exact missing intersection.

## 6. One totally real octic field suffices for all the data

One can require substantially more of the exact reduction. Use the equation
\[
              d\,y^2=x^3+x^2+\epsilon,\qquad d>0.             \tag{3}
\]
All coefficients of the Bézier and of (3) can simultaneously belong to **one totally real solvable octic field** \(F=\mathbb Q(\epsilon)\), with normal closure disjoint from the target. Moreover \(\epsilon\) has a conjugate \(-4/27-\epsilon\) in \(F\). Again it can have either sign and arbitrarily small nonzero absolute value.

To verify the real conditions, take as split seed the polynomial whose roots are the following integers divided by \(10^8\),
\[
 -144801096,-109882503,-86323776,-48902358,-15899886,
 49515441,81669641,133349376,141275162 .
\]
The additional function **check_normalization** verifies eight distinct real levels. The sixth is between \(0.026\) and \(0.029\), with no critical value of the nonic between 0 and \(0.029\). At the largest root of \(H\) it comes from a local minimum \(c\) of \(g=R/(4w)\) with \(w<0\). These inequalities are certified by rational interval bounds for \(R\) and its derivatives. Thus subtracting this sixth level gives nine distinct real roots with that level now zero. A further arbitrarily small shift of either sign keeps all roots distinct and real.

As in Section 4, choose a rational generator of the prescribed field in a sufficiently small open region about this last configuration. Preserve the full group and disjointness by Hilbert irreducibility. Write \(r\) for its sixth level and \(r'\) for the other level at the same \(h\). For \(g(c+s)=s^3+b s^2+r\) we have \(b>0\) and
\[
       r'=r+4b^3/27,\qquad
       \epsilon=\frac{r}{b^3}=\frac{4r}{27(r'-r)}.
\]
Use \(x=(X-c)/b,\ y=Y\) from (1) and \(d=-1/(4wb^3)\). The nine target values, after shifting the parameter, are exactly the solutions of (3) along this cubic Bézier. A zero ordinate is impossible for an irreducible nonic over \(F\) since \(Y\) is a nonzero cubic or lower. Reflection permits using the positive branch locally.

The unique marked \(h,c\) over \(r\) both lie in \(\mathbb Q(r)\) by Galois invariance, as does \(r'\). The switch of that pair sends \(\epsilon\) to \(-4/27-\epsilon\), distinct for sufficiently small \(|\epsilon|\). This switch fixes the ratios from all other pairs. Hence none of those can equal \(\epsilon\), and transitivity gives eight distinct conjugates. Thus \(\mathbb Q(\epsilon)=\mathbb Q(r)\), as claimed. In fact \(\epsilon+2/27\) is a square root of an element of the totally real quartic field \(\mathbb Q(h)\).

This is an exact reduction for the requested input, with no new algebraic numbers needed to define the two curves. The unresolved step is to perform their crossing using only the actual rules. Passing to the singular limit, or taking the accessible roots at the other levels, does not justify it.
