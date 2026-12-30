# A five-prime obstruction for real trinomial towers

Research note for [MathOverflow 518307](https://mathoverflow.net/questions/518307) · 12 December 2026

## 1. Statement

Put $L=\mathbb R\cap\mathbb Q^{\rm solv}$. Start at $L$, use field operations, and adjoin real roots of $X^n+aX+b$ with coefficients already available. Allow arbitrary real polynomial steps of degrees at most four as well. Consider

$$
f(X)=X^5-215X^4-6880X^3+52890X^2+105780X-52890.
$$

**Theorem.** This is a totally real irreducible $S_5$-quintic. In any tower reaching one of its roots there is a step of degree $n\ge10$, with $ab\ne0$, for which the following holds. Write

$$
z=x/(-b/a),\quad t=b/(-b/a)^n,\quad K=\mathbb Q(t),\quad
r=[K(z):K],\quad N=2\lfloor n/2\rfloor .
$$

Write $D=[K:\mathbb Q]$, let $\Gamma$ be the Galois group of the normal closure of $K$, and put $F_{20}=\operatorname{AGL}_1(\mathbb F_5)=C_5\rtimes C_4$. Unless at least one of the following occurs,

1. $3\mid D$ and $\Gamma$ has an $S_3$ section,
2. $5\mid D$ and $\Gamma$ has an $F_{20}$ section,
3. at some place above 2 the local normal closure of $K_w/\mathbb Q_2$ contains the full $S_4$ splitting field of $f$ over $\mathbb Q_2$,

the step satisfies

$$
\boxed{ n\ge36,\qquad 15\mid n(n-1),\qquad
\big[4\mid N\quad\text{or}\quad(6\mid N\ \text{and}\ 12\mid r)\big]. }
$$

A section is a quotient of a subgroup. In particular the displayed conditions hold for a decisive step with nilpotent normal closure, including abelian parameter fields and fields with normal closure of prime-power degree. The degree of $K$, its discriminant and its height are unrestricted. The conditions with no degree cap leave only the residue classes $0,1,6,16,21,25,30,31,36,40,45,55$ modulo 60. The scale $-b/a$ is unrestricted.

**Local version.** For the displayed conclusion it suffices that at each of $2,3,41$ there exists a place of $K$ where the local normal closure group has no $S_3$ section, and at each of $5,43$ one where it has no $F_{20}$ section. Only $2,3,5$ are needed for the divisibilities with no cap. In particular, globally excluding both sections suffices since $S_4$ itself has an $S_3$ quotient.

Thus if every genuine trinomial of degree at least ten has a parameter with nilpotent normal closure, no tower with degrees through 35 reaches this quintic. Steps through nine are completely unrestricted within the trinomial operation. This is a restriction on a class of constructions. The original $L$ already supplies parameters outside this class. Nothing here establishes that degree 36 works.

## 2. Which step matters?

Let $E$ be the splitting field of $f$. We first give the reduction for any totally real $S_5$-quintic.

If a Galois field with group $A_5$ or $S_5$ is in a finite compositum of Galois fields over the same base, it is in one factor. For two factors the kernels of restriction to the factors are normal with trivial intersection, hence commute. Their images in the target cannot both be nontrivial since every nontrivial normal subgroup contains $A_5$. Induct. The same argument says that a surjection onto either group factors through one of any finite collection of images with jointly trivial kernel.

Take the finite solvable normal closure of the finitely many initial elements of $L$ used, including the square root of the target discriminant. Track successive normal closures over $\mathbb Q$, retaining this initial field. The final normal field contains $E$. If $F$ is the last before $E$ first appears, then $\operatorname{Gal}(EF/F)=A_5$ by normality and simplicity. Solvable steps cannot account for this change, by applying the compositum observation to the conjugate splitting fields over $F$. This disposes of degrees through four and the cases $ab=0$.

For the step where $E$ appears, $z$ satisfies $Z^n-tZ+t=0$. Let $J$ be the splitting field over $K$ of the minimal polynomial of $z$. The next normal field is contained in the compositum of $FJ$ and its rational conjugates. One contains $E$, so $FJ$ does by conjugation. Over $K\subseteq F$, the group of $EK/K$ contains $A_5$. Apply the observation again to $F$ and $J$ over $K$. We obtain

$$
E\subseteq J,\qquad H=\operatorname{Gal}(J/K)
\ \xrightarrow{\ \phi\ }\ Q=\operatorname{Gal}(EK/K)=A_5\text{ or }S_5.
$$

The map is onto. In its faithful transitive action on $r$ roots, $H$ has complex conjugation $c\in\ker\phi$ fixing between one and three letters. Indeed $z$ is real, $E$ is totally real, and the derivative of a trinomial has at most two real zeros. We have $r\ge5$ by order, so $c$ is nonidentity. Section 5 gives $r\ge10$.

## 3. Five local groups

The values at $-110,-10,0,1,30,300$ are respectively

$$
-37797689690,\quad8808310,\quad-52890,\quad98686,\quad
-284888490,\quad507531781110.
$$

The polynomial is Eisenstein at 5 and at 43. At 2 and 3 the coprime factorizations modulo the prime lift by Hensel's lemma to factors whose residues are

$$
\begin{aligned}
 f&\equiv (X^4+2X+2)(X+1) \pmod4,\\
 f&\equiv (X^3+3X^2+3X+6)(X^2+7X+8) \pmod9.
\end{aligned}
$$

At $p=2,3,5$ the factor of degree $d=4,3,5$ respectively is Eisenstein with linear coefficient of valuation one. The other factor, if present, has separable reduction. For a root $\alpha$ of the Eisenstein factor $g$, normalize $v(p)=1$. Then $v(\alpha)=1/d$ and $v(g'(\alpha))=1$ since the linear coefficient dominates. All intermediate coefficients of $g(\alpha+Y)$ have valuation at least one, using $p\mid\binom dj$ for $0<j<d$. Hence each nonzero root of $g(\alpha+Y)$ has valuation $1/(d-1)$ by comparing its linear and leading terms. The ramification index is divisible by $d(d-1)$.

We use the [local ramification filtration](https://kskedlaya.org/cft/sec_filtration.html). Wild inertia is a normal $p$-group and the tame inertia quotient is cyclic of order prime to $p$. Inertia and wild inertia map onto their counterparts in Galois quotients.

* At 2 inertia has order divisible by 12 inside $S_4$. It cannot be $S_4$, which has no cyclic odd-order quotient with 2-group kernel. It is $A_4$, with wild subgroup $V_4$. The decomposition group is $S_4$ since Frobenius acts by squaring on the order-three tame quotient, whereas conjugation in $A_4$ acts trivially there.
* At 3 inertia is $S_3$ on the cubic, with wild subgroup $C_3$. At 5 the wild group is $C_5$ and inertia is its full order-20 normalizer in $S_5$, since its order is divisible by 20.
* Modulo 41 we have $X^3(X^2+31X+8)$ with separable quadratic and $v_{41}(f(0))=1$. The cubic factor is Eisenstein, so tame inertia has order three on its roots. At 43 tame inertia has order five by Eisenstein. In both cases the other roots are unramified. Conjugation by Frobenius raises tame inertia to the 41st and 43rd power respectively. These give inversion modulo 3 and a generator modulo 5.

In particular global transitivity and the order-24 subgroup fixing a letter at 2 give the entire $S_5$.

### Why these groups survive locally

Let $k=K_w$, let $B$ be its local normal closure over $\mathbb Q_p$, and let $D_p$ be the local splitting field of $f$. In the compositum $D_pB$ over $\mathbb Q_p$ take the inertia group $I$ and its kernel $I_B$ on $B$. Write $I_0$ for the original inertia on $D_p$ and $U$ for the image of $I_B$ there. Then $U$ is normal in the whole decomposition group on $D_p$, and $I_0/U$ is a quotient of inertia on $B$ compatible with Frobenius. We claim $U$ contains the following groups under the local exclusions of Section 1.

| $p$ | 2 | 3 | 5 | 41 | 43 |
|---|---|---|---|---|---|
| Group retained | $A_4$ | $C_3$ | $C_5$ | $C_3$ | $C_5$ |

At 3, loss of $C_3$ forces $U=1$ and gives the forbidden $S_3$ quotient of inertia on $B$. At 5, every nontrivial normal subgroup of the order-20 affine group contains its translations, since a subgroup missing them centralizes them. Thus loss of $C_5$ gives an $F_{20}$ quotient.

At 2, every proper $S_4$-normal subgroup inside $A_4$ is contained in $V_4$. So loss of any part of $A_4$ gives an equivariant quotient of inertia on $B$ of order three. At 41 and 43 loss of the indicated group likewise gives an equivariant quotient of order $\ell=3,5$ respectively. In all three cases Frobenius acts by $p$ of order $\ell-1$. Divide the group on $B$ by the invariant kernel in inertia. The resulting group is generated by $C_\ell$ and one Frobenius lift $u$, since the unramified quotient is cyclic. The intersection $\langle u\rangle\cap C_\ell$ is trivial because $u$ acts without nontrivial fixed points there. Factoring out the central subgroup generated by $u^{\ell-1}$ gives $C_\ell\rtimes C_{\ell-1}$, again forbidden.

Since $I_B$ is inertia over $B$, the groups in the table survive in inertia over $B$ and therefore over $k$ under the stated local exclusions. Wild inertia maps onto the unique Sylow $p$-subgroup of the inertia image. In particular at 2 its image is $V_4$. The local normal closure group is a quotient of a decomposition subgroup of $\Gamma$.

### Using the degree as well as the group

Here is why the weaker hypotheses in the theorem still give the table **over a suitable $k$ at each prime**. Suppose none of the three exceptions holds. At 3 and 41 use the preceding proof if $\Gamma$ has no $S_3$ section. Otherwise $3\nmid D$, so there is a place with $3\nmid e(w/p)$ since the local degrees sum to $D$. Multiplicativity of ramification indices in $D_pk$ forces the inertia image on $D_p$ to have order divisible by three. This suffices at these primes since the original inertia has a unique subgroup of order three. The same proof at 5 and 43 uses $F_{20}$ and five.

At 2 the only case left is $3\nmid D$. Again choose $w$ with $3\nmid e(w/2)$. The inertia image over $k$ is a subgroup of $A_4$ of order divisible by three. If proper it has order three, as $A_4$ has no subgroup of index two. Then $U$, being normal in $S_4$ and contained in that subgroup, is trivial. Let $R$ be the kernel on $B$ in $\operatorname{Gal}(D_2B/\mathbb Q_2)$. We have $[R,I]\subseteq R\cap I=I_B$. Thus the image of $R$ on $D_2$ centralizes $A_4$ and is trivial. This would give $D_2\subseteq B$, the third exception. This proves the table under the theorem's hypotheses. It also shows that if $n\le35$ and $\gcd(D,15)=1$, then **every** place over 2 with $3\nmid e(w/2)$ has $D_2\subseteq B$ and $4\mid e(w/2)$, the latter because the inertia left over $k$ has order three and $12\mid 3e(w/2)$.

## 4. Local actions on the trinomial

Use $k$ at one of the chosen places. If $t$ is a unit, reduction of $Z^n-tZ+t$ has at most one multiple root, of multiplicity at most two. A common zero with the derivative must satisfy $(n-1)Z=n$. If $p\mid n(n-1)$ there is none. Otherwise $p$ is odd and the second derivative there is nonzero. Inertia can at most transpose two roots, insufficient for each entry of the table (at 3 or 5 the required order is odd).

For $v(t)>0$ put $s=n$ and take $\gamma^s=-t$. For $v(t)<0$ put $s=n-1$ and take $\gamma^s=t$. Setting $Z=\gamma Y$ gives respectively

$$
Y^n+\gamma Y-1=0,\qquad Y^n-Y+1/\gamma=0.
$$

In the second case there is one distinguished root reducing to zero, fixed by the local group (it corresponds to $Z$ near 1). In either case the other residue labels, including all labels in the first case, are the $s_0$-th roots of unity, with $s=p^a s_0$ and $p\nmid s_0$. Each label accounts for $p^a$ roots counted with multiplicity, by reduction of the monic polynomial. On these labels inertia acts by multiplying by the residue of $\sigma(\gamma)/\gamma$. Its image is cyclic of order dividing $s_0$, and wild inertia preserves each label.

In particular at $3,5$ we must have $p\mid s$, proving $15\mid n(n-1)$. At 2 we must have $s=N$. If $4\nmid N$, wild inertia has all orbits of size at most two. The kernel of inertia on the labels acts by independent flips, so $3\mid N$ by the $A_4$ image. Section 6 will also give $12\mid r$.

When $p\nmid s$, an inertia generator acts on the $s$ labels in cycles of the same length, with just the possible additional fixed root in the second case. In particular for $n\le35$, the conditions at 41 and 43 imply respectively

$$
r\equiv 0,1\pmod 3,\qquad r\equiv 0,1\pmod 5.
$$

Indeed the target inertia order divides that common length and the chosen factor is invariant. These two congruences concern the same $r$.

## 5. Small transitive actions

We record details to avoid relying on a database of permutation groups. The hypotheses on $H,\phi,c$ are those of Section 2.

**Primitive case.** For a primitive action with nontrivial kernel take a minimal nontrivial normal subgroup $U$ of $H$ inside the kernel. Its orbits are blocks, so it is transitive. As a finite characteristically simple group it is a direct product of isomorphic simple groups. If abelian it is elementary abelian and regular, and $H$ acts affinely with point stabilizer in $\operatorname{GL}_d(p)$ for $r=p^d$. The stabilizer still surjects onto $Q$ since $U$ is transitive.

If $U=T^j$ is nonabelian and $r\le31$, its centralizer in $H$ is trivial. Otherwise that normal centralizer is transitive, forcing $U$ to act freely, impossible since $|T|\ge60$. Each factor has orbits of size at least five (its orbits have equal size by normality in $U$). To bound $j$, let $U_i$ be the product of the first $i$ factors. If the next factor preserves every $U_i$-orbit, it acts freely there by commutation with the transitive action on that orbit, impossible by order. Otherwise it joins at least five orbits, since a nontrivial permutation action of $T$ has degree at least five. All $U_i$-orbits have the same size, so $5^j\le r$. Thus $j\le2$. Conjugation embeds $H/U$ in $\operatorname{Out}(T)^j\rtimes S_j$, solvable by [Schreier's theorem](https://www.universiteitleiden.nl/binaries/content/assets/science/mi/scripties/bachelor/2016-2017/achterhof.pdf#page=15). This contradicts the quotient $Q$.

**Blocks.** For $l$ blocks of size $b$ with kernel $J_0$ on blocks, either $\phi$ factors through the action on $l$ blocks or $\phi(J_0)$ contains $A_5$. In the latter case $\phi$ on $J_0$ factors through its action on each single block, by Section 2 and conjugacy. The pointwise stabilizer of a block has commutator with $J_0$ acting trivially on that block, so its image centralizes $A_5$ and is trivial. Hence the setwise stabilizer induces a transitive group on $b$ points mapping onto $A_5$ or $S_5$. On a block containing a fixed letter of $c$ we retain the fixed-point hypothesis.

For degrees 5 through 9 all imprimitive groups are solvable. In the primitive case with nontrivial kernel the only affine possibilities are prime degrees or 8 and 9. The linear groups in prime degree are cyclic and the other two have orders 168 and 48, neither divisible by five. Therefore any such surjection in degrees through nine is faithful, which precludes our $c$. This proves $r\ge10$.

We will need the following short list.

* For $r=10,15,16$ the imprimitive action must factor onto $Q$ through the blocks since $b\le8$. The top action then identifies with $Q$ since $l\le8$. In particular $c$ fixes every block, so $b$ must be even or there would be at least five fixed letters. At 10 there are five pairs. At 15 this is impossible. At 16 the only potential $l\ge5$ is 8, but $A_5$ has no transitive action of degree eight by order, and $S_5$ has no subgroup of order 15 (it would be cyclic by Sylow's theorems). A primitive action at 16 would be affine in dimension four over $\mathbb F_2$. An involution fixing a point fixes at least four, since $(c-1)^2=0$ in coordinates centered at the fixed point. The other two degrees are not prime powers.
* At $r=10$ the order-three condition at 41 is impossible for $n\le35$. Its generator would fix exactly one letter by the common cycle length in Section 4. A permutation preserving a partition into pairs has an even number of fixed letters.
* At $r=21$ imprimitive block sizes are 3 or 7, so the same argument forces $c$ to fix every odd-sized block, with at least five blocks if the top maps onto $Q$. A primitive action is impossible. At 31 the prime-degree affine argument applies.
* At $r=25$ five blocks of five are excluded in the same way. Only an affine action on $\mathbb F_5^2$ remains.

## 6. The six-letter exception and a divisibility lemma

**Lemma.** In any faithful transitive action with a quotient $\phi$ onto $A_5$ or $S_5$, suppose a subgroup $W$ has orbits of size at most two and maps onto the Klein four subgroup of double transpositions fixing one letter in the natural action of $A_5$. Then $6\mid r$. If there is also a kernel involution $c$ with one to three fixed letters, then $12\mid r$.

**Reduction to primitive actions.** $W$ is elementary abelian, since it embeds into a product of groups of order two. For an imprimitive action use the blocks in Section 5. If $\phi$ factors through the top action, the image of $W$ still meets the hypothesis there. Inductively $6\mid l$. For the stronger assertion, if $b$ is even we are done. If $b$ is odd, each $c$-fixed block contributes at least one fixed letter, so the top action still has one to three fixed points of $c$, and induction gives $12\mid l$.

If $\phi(J_0)$ contains $A_5$, then $W$ preserves each block. Indeed if it moves a block, its stabilizer in $W$ has index two and fixes that block pointwise, since every orbit of letters there has only two points, one in each block. The stabilizer would thus map trivially under $\phi$, contradicting $|\phi(W)|=4$. Descend to the action inside a block as in Section 5, choosing one with a $c$-fixed letter when needed. This proves both inductions once the primitive case is established.

**Primitive with trivial kernel.** $A_5$ is transitive by normality. The three nonidentity elements of $\phi(W)$ are conjugate in $A_5$, and the union of their fixed sets covers the letters. Thus each fixes at least a third. The fixed fraction is the proportion of the 15 double transpositions lying in an $A_5$ point stabilizer, by counting conjugates. A proper subgroup of $A_5$ with at least five involutions must have order ten. Indeed an intransitive subgroup on the natural five letters lies in an $A_4$ or a stabilizer of a two-element subset, each with only three involutions. A transitive proper subgroup has order divisible by five and index at least five by simplicity, leaving orders five and ten. Hence $r=6$. The extra hypothesis on $c$ cannot hold here. The exception is real: on the six Sylow 5-subgroups, the Klein group has three orbits of size two.

**Primitive with nontrivial kernel.** Choose $U$ as in Section 5. Take a subgroup $W_0$ of $W$ mapping isomorphically to $\phi(W)$. The fixed sets of its three involutions cover all letters.

In the affine case at least one such involution fixes at least a third of the letters. A nonidentity affine transformation with a fixed point has fixed fraction $p^{-a}$ with $a$ the rank of its linear part minus the identity. Hence $p=2$ or $3$ and $a=1$. In $A_5$ there are two conjugate double transpositions whose product has order five, for example $(12)(34)$ and $(23)(45)$. Conjugate our involution in $H$ to obtain such a product in the quotient. The two linear parts act trivially modulo the sum of their two displacement images, an invariant space of dimension at most two. Their product has order prime to five, since $\operatorname{GL}_2(2)$ and $\operatorname{GL}_2(3)$ have orders 6 and 48, and the kernel acting trivially there and on the quotient is a $p$-group. Translations also form a $p$-group. This is impossible.

Finally let $U=T^j$ be nonabelian, now without any degree bound. If $U$ is regular, a nonidentity element of $H$ fixing a point acts in coordinates based at it as a nonidentity automorphism of $U$. Its fixed subgroup has index at least five, since $U$ has no nontrivial action on fewer than five points. Three such fixed sets cannot cover. If $U$ is not regular its centralizer is trivial by primitivity. The kernel of the permutation action on its simple factors is solvable modulo $U$ by Schreier's theorem, so $\phi$ factors through that permutation action.

Group the simple factors according to equality of their orbit partitions. Each class has size at most two. On a common orbit, two commuting transitive factors act regularly, and their mutual centralizer is trivial because a regular nonabelian simple group has trivial center and its full centralizer is the opposite regular group. Thus a third commuting transitive factor cannot occur. The kernel on classes, modulo the kernel on factors, is a subgroup of a product of groups of order at most two. Therefore $\phi$ still factors through the action on classes.

Each $w\ne1$ of $W_0$ consequently moves a factor $T_i$ to a factor $T_j$ with a different orbit partition. Consider a $T_i$-orbit containing a $w$-fixed point $x$. Its fixed letters lie in $T_i x\cap T_j x$. The subgroup of $T_i$ preserving $T_j x$ has this intersection as its orbit of $x$, by commutation. It is proper: otherwise $T_i x\subseteq T_j x$, equality by equal sizes under $w$, and equality of the two partitions follows by transitivity of $U$ and normality of both factors in $U$. Thus the intersection has size at most $|T_i x|/5$ by the subgroup index bound. Summing over orbits gives fixed fraction at most a fifth, again impossible. This proves the lemma.

Apply it at 2 to the wild image from Section 4 when $4\nmid N$. We obtain $12\mid r$. For $10\le n\le35$, Section 4 now gives

$$
 n,r\in\{10,15,16,21,25,30,31\},\qquad r\le n.
$$

Section 5 eliminates $10,15,16,21,31$ as values of $r$. At $n=30,31$ the lemma excludes both remaining values. Thus the only case left is $n=r=25$.

## 7. Why degree 25 fails

### The quaternion group forced by the affine action

Assume $n=r=25$. At 2 the required wild action implies $s=24$, so $v(t)<0$. The decomposition group fixes the distinguished root. By Section 5 identify the 25 letters with $\mathbb F_5^2$, taking that root as origin. The local group lies in the linear point stabilizer $G\le\operatorname{GL}_2(5)$, which maps onto $Q$.

The subgroup $G\cap\operatorname{SL}_2(5)$ has image containing $A_5$ since the determinant quotient is abelian. Its order divides 120 and is divisible by 60. Order 60 is impossible since it would give an embedded $A_5$, whereas the only nonidentity involution of $\operatorname{SL}_2(5)$ is $-I$ by diagonalization. Thus $G$ contains $\operatorname{SL}_2(5)$ and this subgroup maps onto $A_5$ with kernel $\{\pm I\}$ (an isomorphism to $S_5$ is impossible for the same reason).

Let $W$ be the image of wild inertia. It maps onto $V_4$. The subgroup $W\cap\operatorname{SL}_2(5)$ still maps onto $V_4$, since commutators of inertia with wild inertia have determinant one and map onto $[A_4,V_4]=V_4$. It is therefore the full inverse image of $V_4$ in $\operatorname{SL}_2(5)$: order four would give an embedded Klein group. This inverse image is quaternion of order eight, denoted $P$, since it has a unique involution and is not cyclic. It is normal in inertia. Each noncentral element squares to $-I$, so $P$ acts freely on the 24 nonzero letters. Moreover **no nontrivial character $P\to C_2$ is invariant under inertia**. All such characters kill $-I$, and the order-three action permutes the three nontrivial characters of $V_4$ cyclically.

### The 24 small roots

On the 24 letters other than the distinguished root put $y=1/Z$, $a=1/t$. They satisfy

$$
y^{24}(1-y)=a,\qquad v(y)=u=v(a)/24>0,\qquad v(2)=1.
$$

For each fixed $y$ the eight letters in its residue class after scaling are those with $v(y'/y-1)>0$. This follows by scaling by a 24th root of $a$ and reducing, which gives three labels of multiplicity eight. Wild inertia preserves each class. Since $P$ acts freely, each class is one $P$-orbit.

For two distinct roots in one class put $x=y'/y-1$, $h=v(x)>0$. Then

$$
(1+x)^{24}-1=\frac{yx}{1-y-yx},\qquad
v\big((1+x)^{24}-1\big)=u+h.
$$

The left valuation is bounded below by
$\psi(h)=\min(3+h,2+2h,1+4h,8h)$,
with equality off $1/4,1/2,1$. Indeed $v_2\binom{24}{j}\ge\max(0,3-v_2(j))$ with equality for $j=1,2,4,8$.

We use one elementary fact about wild inertia. For any nonzero algebraic $\delta$, the residue of $\sigma(\delta)/\delta$ is one for wild $\sigma$: this residue gives a character of a pro-2 group into a group of odd torsion. Hence on a stable set of roots with one mutual distance, the wild action is by translations on the distinct residue labels $(y-y_0)/\delta$ reduced modulo the maximal ideal, for a difference $\delta$ of that valuation. Such an action has exponent at most two. The same translation statement holds on the labels when some roots have identical labels.

**Case $u\le2$.** No $h\ge1/2$ is possible since $\psi(h)-h\ge5/2$ there. For $h<1/4$ one needs $u=7h$, and for $1/4<h<1/2$ one needs $u=1+3h$. At $h=1/4$ one needs $u\ge7/4$. Consequently either there is just one distance or the two possible valuations are $1/4$ and $(u-1)/3>1/4$. One distance contradicts the exponent of $P$ on a free orbit.

In the two-distance case, fix $y$ and scale $x$ by an element of valuation $1/4$. After division by an element of valuation 2 the right side reduces to zero since $u>7/4$. The only terms on the left of valuation 2 at this scale have degrees four and eight. The residue equation has the form $A X^4+B X^8=0$ with $AB\ne0$. Hence there are at most two labels in the class, including the reference root. On any nonempty label the stabilizer in $P$ has order at least four and all distinct roots in it have the single closer distance. The stabilizer acts freely but by translations of exponent two, impossible in a quaternion group with a unique involution.

**Case $u>2$.** Choose $\eta^2=a$. For every small root the unit $y^{12}/\eta$ has square $1/(1-y)$ differing from one by valuation $u>2$. Thus it is closer than valuation one to exactly one of $1,-1$, meaning $v(y^{12}/\eta-\epsilon)>1$ for exactly one sign $\epsilon$. This follows by factoring the difference of squares, since $v(2)=1$. The resulting signs are either preserved everywhere or exchanged everywhere by any inertia element, according to its action on $\eta$. This permutation of signs factors through the action on the roots, since an element fixing a small root cannot change its sign. It defines a character invariant under conjugation, so $P$ preserves the signs by the preceding group argument.

Two roots of the same sign in the same residue class satisfy $v((1+x)^{12}-1)>1$. This forces $h>1/4$, because for $0<h\le1/4$ the fourth-power term is uniquely smallest, of valuation $4h$. But a set with $h>1/4$ relative to one root contains at most four letters. To see this, choose rational $\rho>1/4$ sufficiently close to $1/4$ that it is less than all the finitely many relevant $h$, that $\rho<1/2$, and that $1+4\rho<u$. Substitute $x=DX$ with $v(D)=\rho$ in

$$
((1+x)^{24}-1)(1-y-yx)-yx=0 .
$$

The unique coefficient of least valuation has degree four, by the displayed formula for $\psi$. Scaling the polynomial to minimum valuation zero gives reduction of degree four, hence exactly four integral roots counted with multiplicity over the algebraic closure. This last count follows by factoring into linear factors and normalizing each to minimum coefficient valuation zero. Each integral root contributes a linear reduction and each nonintegral one contributes a constant. The eight letters of a $P$-orbit cannot all have the same sign. This final contradiction proves the theorem.

## 8. A consequence specific to the original degree-ten question

There is also an unconditional restriction on this example without any assumption on the normal closure of $K$. If the decisive step has $n=10$ or $11$, then

$$
\boxed{3\mid e(w/p)\text{ for every }w\mid p,\ p\in\{2,41\},\qquad 3\mid [K:\mathbb Q].}
$$

Indeed the selected degree is ten by Section 5 and the prime-degree argument at eleven. If $3\nmid e(w/p)$, then inertia on the target after base change still has order divisible by three by multiplicativity of ramification indices, since the original index is 12 at 2 and 3 at 41. The argument for five pairs in Section 5 excludes this at 41. At 2, for $s=10$ or $11$ the inertia on residue labels has order dividing 5 or 11 and the kernel is a 2-group, which is impossible. Units are also impossible. The remaining case $n=10$, $s=9$ has a distinguished fixed root and nine other letters with inertia cycles of common length divisible by three. This gives exactly one fixed letter for a generator, impossible on five pairs. Sum the local degrees to get the second conclusion.

## 9. A positive proportion of quintics

All the conclusions hold for every totally real monic integral quintic congruent to $f$ coefficientwise modulo $M_0=(2\cdot3\cdot5\cdot41\cdot43)^2$. Indeed the local data used in Section 3 depend only on these congruences. In the third exception of the theorem use the new polynomial's own local splitting field.

These polynomials have positive lower density among all monic integral quintics $X^5+\sum_{j=0}^4 a_jX^j$ in the boxes $|a_j|\le H^{5-j}$. Choose a small open rectangular box inside $(-1,1)^5$ of coefficients giving five distinct real roots, starting with five distinct roots near zero and using continuity. Require $(a_j/H^{5-j})_j$ to lie in that box. Substituting $X=HY$ preserves reality, and the fixed congruence conditions retain a limiting fraction $M_0^{-5}$ within the smaller box by elementary counting. This proves the density assertion. No uniformity in a varying modulus is needed.

The arithmetic and the finite lists in this note can be checked with [the companion script](check_quintic.py). The group and local arguments are mathematical proofs proposed for independent review. The script does not certify them.
