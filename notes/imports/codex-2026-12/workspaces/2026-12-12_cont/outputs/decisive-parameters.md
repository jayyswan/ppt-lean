# Finiteness of the decisive parameters in a repeated tower

Consider [MathOverflow 518307](https://mathoverflow.net/questions/518307). Fix an irreducible polynomial of degree $m\ge5$ over $\mathbb Q$ whose splitting field $E$ has group $S_m$. The intended application is to a totally real polynomial. For $t\ne0$ put

$$ f_{n,t}(Z)=Z^n-tZ+t. $$

**Theorem.** Fix a number field $K$ with $E$ absent from its normal closure, and fix $n\ge2$. Then the set

$$ \{t\in K^\times:E\subseteq \operatorname{Spl}_K(f_{n,t})\} $$

is finite. Here $\operatorname{Spl}_K$ denotes the full splitting field. There is no degree bound on $K$, and the theorem does not assume solvability of $K$.

**Tower consequence.** A tower starting at $L=\mathbb R\cap\mathbb Q^{\rm solv}$ that reaches one root must, for some $n\ge m$, use a step with $ab\ne0$ and $t=b/(-b/a)^n$ in this finite set for $K=\mathbb Q(t)$. The parameter field at that step has normal closure missing $E$. Earlier roots may enter the coefficients without restriction. The same conclusion applies with arbitrary additional polynomial operations of degree less than $m$, even with complex roots. For a prescribed finite number field of possible parameters whose normal closure misses $E$, one can use that common field as $K$.

In particular for a totally real $S_5$ quintic and any fixed finite solvable coefficient field, only finitely many degree-ten parameters can account for the target. This assertion concerns a fixed target. It does not bound the union as $K$ or $n$ varies.

## 1. Why a single step must account for the target

A useful observation is that a Galois extension of group $A_m$ or $S_m$ inside a finite compositum of Galois extensions of the same base is contained in one factor. For two factors the restriction kernels commute, being normal with trivial intersection. Their images cannot both be nontrivial since every nontrivial normal subgroup of the target contains $A_m$. Induct on the number of factors.

Collect the finitely many elements of $L$ needed and start with their finite solvable normal closure and the square root of the target discriminant. Track the successive normal closures over $\mathbb Q$, retaining that initial field. The last one $F$ missing $E$ exists, since a final normal closure containing a root contains $E$. By simplicity $\operatorname{Gal}(EF/F)=A_m$. The next normal closure lies inside a compositum of splitting fields over $F$ of that step and its conjugates. The observation shows one contains $E$, and conjugating back gives the original one. A solvable step is impossible, as is any equation of degree below $m$, since $(m-1)!<m!/2$.

Rescale the decisive root by $x=(-b/a)z$. The resulting polynomial is $f_{n,t}$. Set $K=\mathbb Q(t)\subset F$. Its normal closure lies in $F$. If $J=\operatorname{Spl}_K(f_{n,t})$, we have $E\subseteq FJ$. Apply the same observation over $K$ to $EK$, whose group contains $A_m$ since $K\subset F$. Thus $E\subseteq J$.

## 2. The curve after adjoining the target

Assume $t$ is in the displayed set. Exclude the finitely many branch values from the outset. Put $H=\operatorname{Gal}(J/K)\le S_n$ by ordering the roots and $D=\operatorname{Gal}(J/EK)$. Then

$$ D\triangleleft H,\qquad H/D\simeq A_m\ \text{or}\ S_m,\qquad |H|\ge60|D|. $$

Indeed $E$ intersects the normal closure of $K$ in at most the discriminant field. This also forces $n\ge m$.

Let $X$ be the smooth projective Galois closure over $\mathbb Q$ of the map $z\mapsto z^n/(z-1)$. The geometric branch cycles are an $n$-cycle, an $(n-1)$-cycle and a transposition. The simple critical point away from zero and infinity is $n/(n-1)$. Transitivity and the long cycle fixing one point give double transitivity, and conjugating the transposition gives $S_n$. Thus the arithmetic and geometric groups are both $S_n$. Away from the branch locus $X$ parametrizes orderings of the roots.

Over $EK$ the chosen ordering is invariant modulo $D$, so it defines an $EK$-point on $X/D$ above $t$. This use of $D$ instead of $H$ is the key to the genus estimate. The group $D$ has index at least 60 in $H$.

## 3. A genus bound for the kernel quotient

Suppose $X/D$ has geometric genus at most one. Over an algebraic closure it admits a nonconstant function of degree at most two. Pull it back to $X$ to get a function $u$ of degree at most $2|D|$. This is strictly less than $n!$, so some transposition $\tau$ moves $u$, since transpositions generate $S_n$.

The transposition fixes $(n-2)!$ points above the simple branch value. Indeed the centralizer of a transposition has order $2(n-2)!$ and the inertia group there has order two. At each such point $u$ agrees with $u\circ\tau$ as maps to the projective line. Pulling back the diagonal in the product of projective lines gives

$$ (n-2)!\le 2\deg u\le4|D|,\qquad
 [S_n:H]\le n(n-1)/15. $$

We check the possibilities for $H$.

* If transitive and primitive, [Bochert's bound as stated by Maróti](https://www.renyi.hu/~maroti/primitive.pdf#page=1) gives index at least $\lceil n/2\rceil!$ unless $H$ contains $A_n$. This exceeds $n(n-1)/15$ for $n\ge5$, by checking 5 and 6 and stepping by two.
* If transitive and imprimitive, let $b$ be a block size with $2\le b\le n/2$. The index is at least the number of partitions into blocks of that size. For $b\ge3$, the block containing letter one already gives at least $\binom{n-1}{b-1}\ge\binom{n-1}{2}$ possibilities. For $b=2$ there are at least $(n-1)(n-3)$ by choosing the first two pairs successively. Both violate the index bound.
* If intransitive, an invariant subset of size between 2 and $n-2$ forces index at least $\binom n2$. Thus $H$ fixes one point and is transitive on the rest. In $S_{n-1}$ it has index at most $(n-1)/15$. This forces $n-1\ge15$ and the coset action has degree less than $n-1$. Its kernel contains $A_{n-1}$ by simplicity and the order bound, so $H$ contains $A_{n-1}$ on the remaining letters.

The surviving groups are alternating or symmetric groups in their natural actions on $n$ or $n-1$ letters. For each such group a nonsolvable quotient requires $D=1$. Yet $X$ itself has genus greater than one, since Riemann–Hurwitz gives

$$ 2g(X)-2=n!\left(\frac12-\frac1n-\frac1{n-1}\right)>0\qquad(n\ge5). $$

This contradiction proves that every relevant $X/D$ has genus at least two.

## 4. Conclusion and limitation

By [Faltings's theorem](https://math.mit.edu/~poonen/papers/ants2.pdf#page=9), each $X/D$ has only finitely many points over the fixed number field $EK$. There are finitely many subgroups of $S_n$, so only finitely many parameters occur. The finitely many excluded branch values do not affect the conclusion.

The proof does not decide whether the finite set is empty, and any one successful parameter could suffice. In the [local approximation result](local-tests.md), one finite solvable field admits a parameter satisfying any prescribed finite list of completion tests. In fact infinitely many parameters pass each such list by weak approximation, whereas only finitely many can yield global containment for that target and degree. This gap persists for the degree-ten construction for a totally real quintic.
