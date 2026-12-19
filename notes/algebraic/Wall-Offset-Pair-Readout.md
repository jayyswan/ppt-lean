# One positive offset sum via real pair data

2026-12-19 · Codex (GPT-6) · Front 4, full $P$. New proofs [proof-review].

**Result.** The drawing remains open. Once the known real roots are
removed, the smallest possible largest field step for **one** positive
sum is 15 at eight residual rows and $\binom d2$ thereafter. This is
attainable by real algebraic adjunctions, with an explicit PowerPoint
finish after the label inputs. The first primitive step changing the
signed group suffices for every form if all its real embeddings can
be drawn. Two proposed phase constructions fail for every frequency.
Sections 6–7 give the scope of the power and local tests.

## 0. Relevance gate and construction tests

Use [Wall-Offset-Generators](Wall-Offset-Generators.md) §6 after its
power and hyperbola crossings. Write $F=B_1^+$, $B_1=F(i)$,
$f_0$ monic of degree $d=2m\ge8$ with no real roots, and
$q=X^2+\lambda$ one of the actual offset forms. Choose $r_i$ with
$r_i^2=q(\alpha_i)$ compatibly with conjugation. Fix the positive
product $\prod_i r_i=\sqrt{\operatorname{Norm}_{f_0}(q)}$.
The goal is **one** $\tau=(\sum_i r_i)^2>0$ in $P$.
The input over $B_1$ has alternating group and full even signs by
the cited proposition. The sign characters of the $r_i$ are distinct,
so their independence over the splitting field guarantees positivity
for every compatible choice.

* Try real pair sums in place of adjoining a projective sign field in
  one step. The test in every degree is whether all real labels give
  genuine pairs with a decoder using only base arithmetic and square
  roots. Check the least possible maximum degree of a step in a real
  tower even if the tower acquires just one $\tau$. A smaller group
  index or a loss invisible to the row permutation would defeat
  optimality. In degree eight test the exceptional index 15 action,
  including the recovery after **one** real label. Success would
  replace the exponential root input by an optimal smaller one.
* For an alternative generator of the **same** field, use products
  of fractional linear functions of the signed radicals. Seek an
  Engine S drawing of the product phase. Test both sign separation
  and the number of conjugates on one ray. A collision could lose
  the field. Too many on a ray would exclude this entire family of
  readouts even allowing extra factors and unbounded frequencies.
* For the original additive weighted sum, test local clustering at
  two. Cancellation of the leading residue could spoil the test.
  Keep this attempt separate from the product argument.
* Test whether **every** first decrease in (5) visible through all
  real embeddings already gives the whole splitting. A nonsolvable
  simultaneous stabilizer would defeat recovery by radicals. In the
  eight-row exception check the centralizer orbits, the structures
  containing a given translation and their normal subgroups.
* Try putting every pair label in the allowed Chebyshev interval by
  taking the cosine of a quotient phase. A rank defect on ordered
  pairs would leave room for direct Engine S, while full rank excludes
  any such separated products or quotients in every degree.
* Try two power laws of arbitrary exponents, or a sequence of affine
  offsets of a power law against an algebraic partner. Test whether
  the required number of real embeddings can be attained with
  bounded offset count and partner degree as $m$ grows. A bound
  independent of the exponents excludes this whole primitive
  approach in high degree. Losing reality of the parameters under
  an embedding would invalidate the count.

The computations below test steps of these uniform claims. An upper
bound on required field degrees does not authorize a new root operation.

## 1. A smaller input that suffices [proof-review]

**Theorem 1.** For one positive sum, the smallest possible maximum
degree of a step in an unrestricted tower of real algebraic adjunctions
over $F$ is
$$
 D(d)=\begin{cases}
     15& d=8,\\
     \binom d2&d\ge10.
 \end{cases}                                                     \tag{1}
$$
In fact the upper bound gives **all** the sums for all the forms.
The lower bound applies to any generator of even one of the projective
fields. A step of degree $D(d)$ is not known to be drawable here.

| Nonreal rows | Single projective field | Sufficient root input | Sufficient labels with sextic finish |
|---:|---:|---:|---|
| 8 | 64 | 15 | one of seven |
| 10 | 256 | 45 | two of five |
| 12 | 1024 | 66 | three of six |
| $2m\ge10$ | $4^{m-1}$ | $m(2m-1)$ | $m-3$ of $m$ |

For $d\ge10$ use $m-1$ of $m$ with a quadratic finish or just
$m-3$ of $m$ by finishing a sextic as in
[Wall-Offset-Generators](Wall-Offset-Generators.md) §3, with its
degree-six input. Repeatedly reading roots of one polynomial is
allowed in the degree comparison. The result measures the **largest**
step. Total extension degree and intersection count are separate costs.

### 1.1 The ordinary pair labels

Form just one polynomial
$$
 C(T)=\prod_{i<j}(T-\alpha_i-\alpha_j),\qquad
 p_k(C)=\tfrac12\left(\sum_{a=0}^k\binom ka p_a p_{k-a}-2^kp_k\right), \tag{2}
$$
where $p_a=\operatorname{Tr}_{f_0}X^a$ and $p_0=d$. These moments
sum over ordered pairs and remove the diagonal. Newton's identities
give $C$ over $F$. All its roots are distinct. An equality on pairs
sharing a row is impossible. On disjoint pairs, cycle one of the four
rows with two fresh rows by an element of $A_d$ to get a contradiction.
Also $2\alpha_i$ cannot equal a pair sum, by the same argument.
Transitivity on pairs proves irreducibility. Its real roots are
precisely the $m$ sums on conjugate pairs.

At **any** real root $s$ of $C$, compute
$$
               \gcd(f_0(X),f_0(s-X)).
$$
The result is exactly the quadratic for that pair. This costs only
arithmetic over $F(s)$. Divide out the recovered pairs and split
the remaining quadratic or sextic as above. If convenient take the square root
of $q(\alpha)$ with positive real part and the conjugate on the
other row. No $\alpha$ is purely imaginary, since then conjugation
gives an opposite pair and transitivity forces every pair to be
opposite. Thus $q(\alpha)$ has nonzero imaginary part. For
$q(\alpha)=u+iv$, the resulting contribution of the pair to the
sum is
$$
                     2\sqrt{(\sqrt{u^2+v^2}+u)/2}>0.               \tag{3}
$$
This prescribes a particular positive sum without matching any
unknown signs. Square the total, then use (10) and (4) of the cited
paper for the original generator and interpolant. The remaining
operations in (3) are field operations and positive square roots
[Lean] in [Pptc/Basic.lean](../../Pptc/Basic.lean).
The quadratic endpoint is $X^2-sX+|\alpha|^2$, with support
$\{2,1,0\}$. Formula (2) has no assumed sparsity.

### 1.2 The exceptional degree 15 input

For $d=8$, conjugation acts by four transpositions, an even
permutation, so the group on rows over $F$ is $A_8$. In particular
the discriminant has a square root in $F$. Give the eight labels the
structure of the affine space $\mathbb F_2^3$. Each of the seven
nonzero translation directions partitions them into four unordered
pairs, a matching. Retain the unordered family of seven matchings.
Its stabilizer is precisely the affine group. Indeed preserving
the family means normalizing the translation group, and a normalizer
fixing zero is additive. Conversely every affine map preserves it.
The order is $8\cdot7\cdot6\cdot4=1344$. Translations and elementary
binary shears are even (four and two transpositions respectively),
and generate, so the 30 structures are two $A_8$-orbits of size 15.

There are seven fixed structures in **each** orbit. To count, write
an affine involution as $x\mapsto (1+N)x+b$. Then $N^2=0$, $Nb=0$
and fixed-point-freeness means $b\notin\operatorname{im}N$.
For $N=0$ there are seven choices. Otherwise $N$ has rank one,
with seven image lines and three kernel planes through a given line.
There are two choices of $b$ each. Thus 49 elements of the affine
group have the required type. There are 105 such permutations in
$A_8$, all conjugate there since the centralizer includes an odd
permutation in $S_8$. Counting incidences gives $15\cdot49/105=7$.

Here are arithmetic instructions to use the structures without the
roots. Encode a matching $M$ by
$z_M=\prod_{\{i,j\}\in M}(u-\alpha_i-\alpha_j)$ and a structure $S$
by $l_S=\prod_{M\in S}(v-z_M)$. Avoid finitely many collisions by
choosing integers $u,v$ using discriminants, possible by distinctness
in §1.1 and unique factorization. One can equally try a simpler
matching invariant first if its separating test passes.

* Use the monic polynomial on one orbit of the $l_S$. Its coefficients
  are alternating-group invariants. Split each into symmetric and
  alternating parts using one odd permutation. The latter is Vandermonde
  times a symmetric polynomial. Use the coefficients of $f_0$ and
  either discriminant square root, consistently throughout.
* At one real $l_S$, form the monic polynomial on its seven $z_M$
  by interpolating each coefficient in $l_S$ on the chosen orbit.
  These interpolation coefficients are $A_8$-invariant rational
  expressions computable as above (clear denominators by the orbit
  discriminant). Conjugation fixes the structure, so there is a
  real root, in fact three or seven by the kernel count.
* Read one real $z_M$ by the degree-seven theorem. Interpolating
  on all matchings gives the quartic on the four pair sums in $M$.
  Its coefficients are real because $M$ is conjugation-stable even
  if some of its pairs are exchanged. Split the quartic in $P(i)$
  by radicals. Apply the gcd from §1.1 at its four roots, now
  allowing complex sums, then the quadratic formula and (3).

The last two polynomial inputs have arbitrary support within
$\{0,\ldots,7\}$ and $\{0,\ldots,4\}$. The real-root rule through
degree eight is [Lean] in [Pptc/Octic/Main.lean](../../Pptc/Octic/Main.lean).
Complex radicals use moduli and real angles as in
[Wall-Offset-Sweeps](Wall-Offset-Sweeps.md) §1. No extraction of
an arbitrary nonreal octic root is assumed. This finishes the
upper bound in (1), conditional for drawability only on the initial
degree-15 readout. The index was already identified in
[Wall-BaseChange](Wall-BaseChange.md) §2 and [X1](X1.md) §2.4.

## 2. What any first successful step has to do [proof-review]

Put $G=A_{2m}\langle c\rangle$ on the rows, where $c$ swaps the two
roots in each conjugate pair. This is $A_{2m}$ for even $m$ and
$S_{2m}$ for odd $m$. Write $C=C_G(c)$ for the stabilizer of the
pairing, $V$ for the group of all within-pair flips in $S_{2m}$, and
$V_e$ for its even part. Thus $C$ maps onto $S_m$ and contains $V_e$.
We need two bounds for a subgroup $c\in K<G$:
$$
                   [G:K]\ge D(2m),\qquad
                   |\operatorname{Fix}_c(G/K)|\ge m.             \tag{4}
$$
The second bound sharpens the four-real bound in
[Wall-BaseChange](Wall-BaseChange.md) §2 by the same centralizer
method. It is attained on pairs even for $m=4$.

**Index.** For $m=4$ both bounds are the existing [exact] computation
[WALL_basechange_fpf.g](scripts/WALL_basechange_fpf.g) and
[output](scripts/WALL_basechange_fpf.out). For $m\ge5$, intransitive
$K$ has a smallest orbit of size between two and $m$ since $c$ fixes
no row. The set stabilizer gives the required bound, with equality
only at a full pair stabilizer. For a transitive imprimitive group
the index is at least the number of partitions into $b$ blocks of
size $a$, $ab=2m$, $a,b\ge2$. Both $A_{2m}$ and $S_{2m}$ are
transitive on these partitions. For $a=2$ this is $(2m-1)!!$.
For $a=3$ choose the block of the first letter, then that of the
first remaining letter, giving at least
$\binom{2m-1}2\binom{2m-4}2$ choices. For $a\ge4$ the first block
alone gives at least $\binom{2m-1}3$. All are strictly larger than
$\binom{2m}2$. For primitive $K$ use
[Bochert's bound, recalled by Halasi, Liebeck and Maróti, p. 1](https://arxiv.org/pdf/1802.06972#page=1).
Such a $K$ cannot contain $A_{2m}$ since in the symmetric case it
also contains the odd $c$. A base of at most $m$ letters gives
$[G:K]\ge m!/2>\binom{2m}2$ for $m\ge5$.

**Pairing lemma.** For $m\ge5$, a subgroup of $G$ containing $V_e$
and acting through its pairing-preserving elements at least as
$A_m$ on the pairs either preserves the pairing or contains $A_{2m}$.
Indeed this much symmetry gives transitivity. Any block meeting two
pairs contains the partner of each of its letters by flipping that
pair and a third while fixing a letter in a different pair. Thus the
only possible nontrivial block system is the pairing, by primitivity
on the pairs. If some element breaks the pairing, the group is
primitive. It contains a conjugate $(a\,b)(x\,y)$ of a double flip
where $a,b$ are from different pairs and the partner $a'$ of $a$
is absent (choose the second flipped pair to avoid $a'$). Pick a pair
$\{z,z'\}$ missing $\{a,a',b,x,y\}$, which meets at most four pairs.
The square of the product with $(a\,a')(z\,z')$ is a 3-cycle. A
primitive group with a 3-cycle contains the alternating group as
used in [Wall-BaseChange](Wall-BaseChange.md) §2. Equivalently the
supports of conjugate triples form a connected hypergraph by
primitivity, and overlapping alternating groups on sets of size at
least three generate the alternating group on their union. In the
one-letter overlap case conjugate one triple by the other to obtain
a two-letter overlap first.

**Real count.** For $H=C\cap K$ the $C$-orbit of the identity
coset is fixed by $c$. If $[C:H]<m$, its image on the pairs contains
$A_m$ by simplicity (use the action on cosets). Also $H\cap V$
has index $<2m$ in $V$ and is invariant under $A_m$. A nonconstant
vector and a mixed 3-cycle give a pair flip difference, hence all of
$V_e$. Constants alone would have index at least $2^{m-1}\ge2m$.
The pairing lemma now forces $K\le C$.

In this situation every double transposition on the $m$ pairs lifts
in $K$ to an involution without fixed rows. Indeed if $K\cap V=V_e$
the parity of the flips in a lift is a homomorphism on the projected
group and is trivial on $A_m$. In this case $m$ must be even since
$c\in K$. Use a flip on every stationary pair and no flips on moved
pairs, adjusting any lift by $V_e$. If $K\cap V=V$ choose the same
lift freely. These involutions are $G$-conjugate to $c$ (the odd
centralizing flip precludes class splitting). Hence the number of
fixed cosets is
$[C:K]\,|c^G\cap K|\ge1+3\binom m4\ge m$, proving (4).

### 2.1 From the signed extension to a field in the step

The Galois group acting faithfully on the projective sign choices over
$F$ is
$$
             \Gamma=W\rtimes G,\qquad
 W=\{\epsilon\in\mathbb F_2^{2m}:\sum\epsilon_i=0\}/
                       \langle{\bf1}\rangle.                     \tag{5}
$$
Indeed over $B_1$ the full even signs and $A_{2m}$ act, and complex
conjugation fixes our reference pattern, acting by $c$. The row
action on $W$ is faithful by the pair vectors. The module is
irreducible by the same mixed 3-cycle calculation. Write $N/F$ for
this finite Galois extension, which also contains the rows. We have
passed to the faithful quotient, so no extra central complex
conjugation factor is being counted.

In any real tower reaching $\tau$, consider the first step $L/E$
at which the image on $N$ decreases. Such a step is necessary since
$\tau$ is moved by every nonidentity translation. Before this step
$\operatorname{Gal}(NE/E)=\Gamma$, and $L$ contains the fixed field
in $NE$ of a maximal proper subgroup $H$ containing the new image,
hence containing $c$. Indeed the fixed field of the new image in
$NE$ is $NE\cap L$. This argument also works with arbitrary prior
transcendental adjunctions. A single purely transcendental
adjunction cannot cause this first decrease.

* If $H$ contains $W$ it is the preimage of a proper row subgroup
  $K$. Apply (4).
* Otherwise $HW=\Gamma$ by maximality. Now $H\cap W$ is invariant
  under $G$, hence zero. The cosets identify with $W$ by translation,
  with $c$ acting linearly. Their number is $2^{2m-2}>D(2m)$.
  There are $2^{m-1}$ fixed pair-constant vectors modulo constants,
  plus as many pair-opposite patterns if $m$ is even. In particular
  the fixed count is at least $m$.

Thus **inside** that step sits a field of degree at least $D(d)$
over $E$ with at least $m$ real embeddings. This proves the lower
bound in Theorem 1. Equality for $d\ge10$ forces the pair field.
A primitive step (its field extension has no proper intermediate
field) has these bounds itself. If the raw field has fewer than $m$
real embeddings its relative degree over this subfield must be even,
since an odd degree would extend each embedding to a real one.
Its degree is then at least $2D(d)$.

For example when $d\ge14$, even arbitrary towers of primitive real
root adjunctions by $x^k=$ quartic, real degree at most eight and
solvable steps cannot reach a positive sum. The first has at most
six real roots for $k>4$ by its fifth derivative, and a solvable
normal closure cannot cause the first decrease since the perfect
subgroup $W\rtimes A_{2m}$ together with $c$ generates $\Gamma$.
Perfection follows from $[A_{2m},W]=W$. This argument imposes no
bound on the number of prior steps. For imprimitive readouts it is
the subfield and even-degree statement above that applies.

## 3. One first decrease with all its real embeddings suffices [proof-review]

**Theorem 2.** Take $H$ as in §2.1. Suppose $E$ consists of drawable
real numbers and every real embedding over $E$ of $(NE)^H$ has
drawable image. Then all the rows split over the complexification
of the drawable numbers, so (3) yields a positive sum for every
form. If $m\ge5$, the field generated by the real images already
contains each pair's quadratic coefficients.

In particular this applies to a **primitive** first decrease coming
from Engine S in the half-angle coordinate, or from a signed-offset
slope with all forms positive definite as in
[Wall-Offset-Generators](Wall-Offset-Generators.md) §3. For Engine S
one can select every real root by rational crops. For the signed
slope step, transport all the radicals to an embedding above the new
real slope. They remain real, so use the transported signs and the
circle recovery of [Wall-Offset-Ampleness](Wall-Offset-Ampleness.md)
§1. More generally a step exposing all its real embeddings suffices
if it has **odd** relative degree over the indicated subfield.
The theorem applies even if this first decrease was sought for
some purpose other than constructing a sum. A single unseen
conjugate cannot just be presumed drawable.

*Proof.* In $\Gamma/H$ take the pointwise stabilizer of the entire
$c$-fixed set. This is the group fixing the compositum of the real
images. If $H$ is a complement, the fixed points include the origin
and every vector of $W$ represented by a single conjugate pair.
Fixing the origin puts us in $H$. Conjugation by elements of $H$
on translations is the row action, so fixing those vectors preserves
every pair individually.

Otherwise the question on the rows is to bound
$$
               J=\bigcap_{g:\ g^{-1}cg\in K}gKg^{-1}
                        \qquad(c\in K<G).                        \tag{6}
$$
It is normalized by $C$. For $m\ge5$ we first have $J\le C$.
Otherwise $CJ=G$ by the pairing lemma and $c\in C$.
Then $J$ is normal in $G$ and nontrivial, hence contains $A_{2m}$,
impossible since $J\le K$ and $c\in K$.

If the image of $J$ on pairs is nontrivial, normality under $C$
forces it to contain $A_m$. Commuting with $V_e$ gives all of $V_e$
inside $J$, since differences of overlapping weight-two vectors
span it. Thus $K\le C$ by the pairing lemma. As in the proof of (4),
there is $g$ with $g^{-1}cg\in K$ different from $c$. Then $J$ also
centralizes $gcg^{-1}\ne c$ by (6). This is impossible. A permutation
centralizing $V_e$ preserves every pair (the two letters of a pair
have identical stabilizers there and letters from different pairs
do not). A flip vector invariant under a transitive action on pairs
is constant, so only $1,c$ can centralize $J$. We conclude that
$J\le V$, as required.

**The eight-row case.** Here $C$ itself is solvable, with quotient
$S_4$ by $V_e$. We show $J\le C$. As before $CJ$ must be proper.
Since $[A_8:C]=105$ and (4) applies to $CJ$, its orbit on the
matching $c$ has length at most seven. The $C$-orbits on matchings
have sizes $1,6,6,12,24,24,32$. Each orbit of length six together
with $c$ is one of the two affine structures having $c$ as a
translation. These finite assertions are verified by enumerating
the 192 elements of $C$ in the companion script [exact].

If $J\not\le C$, the $CJ$-orbit must thus be one such structure.
It follows that $CJ$ is its affine group by the order
$7\cdot192=1344$. Its normal subgroup $J$ has order divisible by
seven. The image in $\mathrm{GL}_3(2)$ contains a Sylow 7-subgroup,
hence all of them by normality. They generate the linear group
(the script checks the 48 elements of order seven [exact]).
Commutation with translations now puts all translations in $J$,
so $J=CJ$. Minimality of index 15 forces $K=J$. But $K$ is maximal
and self-normalizing in the simple $A_8$, and its coset action has
seven $c$-fixed points by §1.2. Their distinct stabilizers cannot
all equal their intersection. This proves $J\le C$ also in this case.

Thus in the eight-row case the remaining row group is solvable,
and complex radicals finish. For larger $m$ the paired coefficients
are fixed outright. The proof uses the field generated by real
images only. It never applies an arbitrary Galois automorphism to
a PowerPoint construction. $\square$

**Consequence for the search.** In a tower where each first decrease
is primitive and exposes its real embeddings, obtaining just one
positive sum and splitting $f_0$ have the same drawing consequence
even if the step that first interacts with (5) does **not** contain
the projective field. It now suffices to find a primitive accessible
real field meeting the signed extension nontrivially over the
preceding coefficients. Theorem 1 identifies the cheapest possibilities.
This does not show that every imprimitive PowerPoint construction
has this property.

## 4. Trying to draw a pair inside the Chebyshev interval [proof-review]

Choose any nonconstant row value $x_i=h(\alpha_i)$ with $h\in F(X)$
defined and nonzero on the rows. For a conjugate pair put
$$
              y=x_i/x_j,\qquad t=(y+y^{-1})/2.                  \tag{7}
$$
Here $|y|=1$. No ratio of two different rows can be a root of unity.
Otherwise the ratio is fixed by $A_d$ since $B_1$ contains all
roots of unity, so two-transitivity forces all ratios to be the
same and then one. Thus $-1<t<1$. The unordered labels are distinct.
Indeed a multiplicative relation $\prod x_i^{n_i}=1$ with nonconstant
integer vector gives a contradiction by cycling three entries and
dividing. For the relations needed here one can simply cycle a row
with nonzero exponent and two unused rows. This rules out both
possible orientations of any repeated label. (For general vectors
use the difference with a mixed 3-cycle, now supported on at most
three letters, and repeat.) The conjugate pairs are exactly the
real labels. Hence (7) gives another generator of the optimal pair
field when $d\ge10$. One could use interpolation on the pairs, or
recover the corresponding sum by linear algebra in $F[t]$.

The planned endpoint was an Engine S equation at $y=e^{i\theta}$.
It has Laurent support contained in
$$
                     \{-p,-q,0,q,p\},\qquad p>q>0,               \tag{8}
$$
with conjugate coefficients on opposite frequencies. This follows
from the two affine sinusoid graphs in
[Pptc/Defs.lean](../../Pptc/Defs.lean) and the
[engine inventory](ledger/FRONTS/engines-and-ppt-primitives.md) §1.
The cosine-only case would give $t$ directly, now inside its allowed
interval. The following test excludes the planned drawing.

**Theorem 3.** Take any two functions with nonconstant, nonzero row values
$u_i,v_i$ over $B_1$, with no real condition. No nonzero Laurent
equation with symmetric support as in (8) over $B_1$ vanishes at
$u_i v_j$ for $i\ne j$. One may multiply the readout by a constant
and take any nonzero integer power. The coefficients may even be
enlarged if the simultaneous $A_d$-action persists. This includes
the direct quotient phase in (7), arbitrary changes of the row
function, and the product phases from Cayley transforms of the rows.

*Proof.* Absorb scaling and powers. If $P$ is such a polynomial
with $r\le5$ terms, two-transitivity gives $P(u_i v_j)=0$ for all
$i\ne j$. The $d$ by $d$ matrix with these entries including the
diagonal has rank at most $r$, being
$$
                    U\,\operatorname{diag}(a_e)\,V^t,\qquad
                  U_{ie}=u_i^e,\quad V_{je}=v_j^e .
$$
All diagonal entries vanish or none do by transitivity. Since
$d>r$, they must all vanish. But both $U,V$ have rank strictly
larger than $r/2$, impossible for a zero product by the dimension
of the kernel of $U$.

Indeed if the zero frequency occurs together with a pair, the
three columns $1,x^p,x^{-p}$ for a present frequency are independent
by Vandermonde, enough even for five terms. A single pair has rank
two. In the remaining four-term case, rank two would give
$x^p=a x^q+b x^{-q}$ and $x^{-p}=a' x^q+b' x^{-q}$ on every row.
Multiplying and using the distinct $x^{2q}$ gives
$aa'=bb'=0$, $ab'+ba'=1$. The resulting monomial equality would
make $x^{p+q}$ or $x^{p-q}$ constant. This contradicts the ratio
test. A lone constant is immediate. $\square$

The theorem concerns the variable in (8). A Möbius transformation
**after** forming a row quotient need not be a separated product.
It also does not exclude arbitrary elements of the pair field.

## 5. A different generator of the same projective field [proof-review]

In the residual algebra choose any nonzero $b\in F[X]/f_0$, for
example $1$, and put $b_i=b(\alpha_i)$. Define
$$
     h_i=\frac{b_i+i r_i}{b_i-i r_i},\qquad
     Z=\prod_i h_i,\qquad W_0=Z+Z^{-1}.                          \tag{9}
$$
Here $i$ in a scalar factor denotes the imaginary unit. None of
$b_i^2+q(\alpha_i)$ vanish since each $r_i$ is moved over the row
splitting field. Reversing one sign inverts its $h_i$, and
$h_{\bar j}=1/\overline{h_j}$ for compatible choices. In particular
$|Z|=1$.

**Theorem 4.** $F(W_0)=F(\tau)$, and $-2<W_0<2$. Conversely every
root in this open interval of the polynomial below gives a positive
sum. There is an inverse by a single derivative. No $Z$ of (9)
or its nonzero integer powers can satisfy a nonzero Laurent equation
over $B_1$ with at most $2^{m-(m\bmod 2)}$ terms, of **any** exponents.

*Field and sign.* The $h_i$ are multiplicatively independent even
modulo roots of unity. Indeed a torsion $h_i$ would be in $B_1$
and the inverse fractional linear formula would put $r_i$ in the
row splitting field. From any torsion product with exponent vector
$e$, divide by its translate flipping $j,k$. This gives
$h_j^{2e_j}h_k^{2e_k}=1$. Divide by the translate of this equality
flipping $j$ and a fresh row to get $h_j^{4e_j}=1$, as required.

Consequently all the even-sign products are distinct. Passing to
$Z+1/Z$ identifies exactly opposite patterns. The $A_d$ permutations
of the reference signed rows preserve both expressions, so the
stabilizer of $W_0$ is exactly that of $\tau$ over $B_1$. Since both
are real generators the same equality holds over $F$. No product
is $\pm1$. The unit circle condition for a pattern is precisely
that it be constant on each conjugate pair, by multiplicative
independence and $h_{\bar j}=1/\overline{h_j}$. Thus $(-2,2)$
selects exactly the desired projective signs.

*Decoder.* Vary $b$ to $b+u(b^2+q)$ in the algebra. Let $D(T,u)$
be monic on $W_0$ over the even patterns modulo simultaneous
negation. The coefficients are computed by base arithmetic below.
At zero the logarithmic derivative of each $h_j$ is $-2i r_j$.
Thus $\dot W_0=-2i(\sum_j r_j)(Z-Z^{-1})$. At any root
$w\in(-2,2)$ of $D(T,0)$ one obtains
$$
           \boxed{\displaystyle
          \tau=\frac{D_u(w,0)^2}{4(4-w^2)D_T(w,0)^2}.}             \tag{10}
$$
The signed values on the right are those of the corresponding
pattern. No choices of complex logarithms are made here.

To compute $D$ modulo $u^2$, work in the root algebra and adjoin
a formal $r^2=q$. Write $h^k=A_k+i r B_k$. At zero use
$A_1=(b^2-q)/(b^2+q)$, $B_1^{\rm row}=2b/(b^2+q)$, then multiply
in this quadratic algebra. The first variations are
$\dot A_k=2kqB_k$, $\dot B_k=-2k A_k$. The sum of the $k$th powers
of the products on the **full** even-sign set is
$$
     L_k=2^{d-1}\big(\operatorname{Norm} A_k+
                  (-1)^m\rho\operatorname{Norm} B_k\big),\quad
         \rho=\sqrt{\operatorname{Norm}q}>0 .
$$
Expand the product using the even sign projector. In particular
$L_{-k}=L_k$. The power sums for $D$ are
$\frac12\sum_{j=0}^l\binom lj L_{l-2j}$ in degree $l$. Use Newton's
identities. The subscript on the row coefficient $B_k$ here does
not denote the field $B_1$.

*Obstruction.* Choose opposite signs on both rows of each of
$m-(m\bmod 2)$ pairs, leaving the last pair fixed if $m$ is odd.
These choices have even parity. For a varied pair the product is
$|h_j|^2$ or $|h_j|^{-2}$. Hence there are
$2^{m-(m\bmod 2)}$ distinct conjugates of $Z$ on a single ray,
still distinct after any nonzero integer power. A nonzero Laurent
polynomial with $r$ terms has at most $r-1$ roots on any one ray.
Scale to the positive axis, clear negative exponents and take a
nonzero real or imaginary part, then apply Descartes' rule.
This proves Theorem 4. The proof survives enlargement preserving
the full product orbit. For an equation in $W_0$ through
$W_0=Y+1/Y$ both possible orientations are covered. $\square$

In particular the product for **one** offset form cannot be a direct
Engine S phase. The root count already gives 16 distinct points
on a ray at $d=8,10$. In contrast to the local test of the previous
paper, this works on every input with the stated signed group.

## 6. Power curves and offsets with arbitrary generators [proof-review]

In this section the step field is generated by **both coordinates**
of the crossing over the preceding real field. The conclusions
concern these fields when primitive. The real embeddings are counted
whether or not the conjugate points are actually on the chosen
drawable arcs. Use the power, affine and offset rules in
[Pptc/Defs.lean](../../Pptc/Defs.lean) and the normal displacement
calculation of [Wall-Offset-Ampleness](Wall-Offset-Ampleness.md) §1.

**Two powers.** At a proper intersection of two invertible affine
images of power laws the field of a nontrivial point has at most
18 real embeddings, irrespective of either exponent. Work away
from the origins, which give base points. Parametrize the first by
$(t^a,t^b)$ with $a>0$ and $b$ a possibly negative integer prime
to $a$. The parameter belongs to the point field by Bézout and
generates it. The other curve in its own frame has coordinates
$$
    U=A+B t^a+C t^b,\qquad V=D+E t^a+F' t^b,\qquad V^h=U^k
$$
for integers $h>0,k$. Zero coefficients and straight lines that
degenerate to a constant coordinate on a whole curve can be handled
as lines, with at most four nonzero real parameters for a proper
line cut by Descartes. Otherwise the relevant $U,V$ are nonzero at
all conjugates. On each half-axis their zeros cut out at most five
intervals. On those intervals use $h\log|V|-k\log|U|$. The numerator
of its derivative after multiplying by $tUV$ has support contained in
$\{a,b,2a,a+b,2b\}$, giving at most four critical points per
half-axis. An identically zero derivative would make the original
equation hold along an arc at the crossing, contrary to properness.
Rolle gives at most nine zeros per half-axis.

Thus a primitive two-power crossing cannot first decrease (5) for
$m>18$. Even for $m\ge6$ it cannot directly give **any generator**
of the projective field while (5) persists, since that field has
at least $2^{m-1}>18$ real embeddings. For $m=5$ the latter count
is only 16. These bounds allow arbitrary choices of both affine maps.

**Offsets of a power curve.** Start with the nonlinear power
parametrization above ($b\ne0,a$). Take $r$ affine ellipse
displacements of the common normal, with nonsingular affine changes
between offsets. Use a proper cut by a polynomial of total degree
$e\ge1$ over the preceding field. At a smooth point of the resulting
algebraic power-offset curve arising from a finite nonzero parameter
on a regular branch, the point field has at most
$$
    R(e,r)=2\left((L+1)(rL+1+L/2)-1\right),\qquad L=e\,2^r        \tag{11}
$$
real embeddings. Proper here means that the cut does not contain
any of the sign branches used below. The estimate permits any
algebraic partner of that degree, without assuming it is drawable.

To prove (11) retain the first frame and set $s=t^{b-a}$,
$X=t^a$. On regular arcs the tangent has direction $(a,bs)$.
Each affine offset adds a vector orthogonal to the tangent in the
offset frame and preserves that tangent direction after transport
back, since the derivative of a unit normal is parallel to the
tangent in the plane. Absorb later affine changes in the matrices
of the earlier offsets or in the final cut. The endpoint therefore
has the form
$$
           (X,sX)+\sum_{j=1}^r L_j(s)/w_j,\qquad w_j^2=Q_j(s),
$$
with affine-linear vector numerators and positive definite
quadratics. The tangent formula is also valid for the image branch
at regular parameters by differentiation. Smoothness of the
algebraic image is used so its tangent is defined over the point
field. More explicitly the irreducible image component over the
algebraic closure can be replaced by the union of its conjugates
over the preceding field, and smoothness is required on that
reduced union. Thus $s$ is in the point field. At every real
embedding it is real, all transported $w_j$ are real by positivity,
and subtracting the displacement gives both real $t^a,t^b$.
Consequently $t$ is real by coprimality. Merely knowing that the
original parameter was real would not justify this step.

Substitute the endpoint into the cut and multiply by
$\prod w_j^e$. In the coefficient of $X^l$ the degree in $s,w_j$
together is at most $re+l$, and $0\le l\le e$. Multiply over
all $2^r$ formal sign choices and reduce $w_j^2=Q_j$. Even
if the quadratics repeat, this gives a polynomial in $X,s$ of
$X$-degree at most $L$ and coefficient degrees at most $rL+l$.
Substitution of $X=t^a,s=t^{b-a}$ gives a nonzero Laurent polynomial
with at most $(L+1)(rL+1+L/2)$ terms. At any nonzero real $t$ all
the radicals are locally analytic with nonzero values. Each different
point at that parameter requires a separate vanishing sign factor,
so multiplicity covers all such points. Descartes on both half-axes
proves (11).

As a result, in **any** tower of primitive crossings of this kind
with fixed bounds on $e,r$ and unrestricted exponents, the first
decrease is impossible once $m$ exceeds the largest (11). The
same applies mixed with the preceding two-power steps for
$m>\max(18,R(e,r))$ and with the elementary steps in §2.1.
For a direct projective field replace the required count $m$ by
the exact fixed count in §2.1. This covers changes of generator of
unrestricted complexity. It leaves open singular image points,
imprimitive coordinate fields, unbounded offsets, other partners
and analytic operations.

## 7. Why the weighted additive test stopped [proof-review]

For a real polynomial weight $w$ over $F$ nonzero in the residual
algebra, $(\sum w(\alpha_j)r_j)^2$ still generates $F(\tau)$ by
independence of sign characters. Modulo two, signs disappear before
normalization. That does **not** force relative clustering. In fact
at any prescribed finite list of distinct rational primes, with one
embedding into $\mathbb C_p$ specified at each, there is a single
weight over $L=\mathbb Q^{\rm solv}\cap\mathbb R$ whose squared sums
have distinct nonzero reductions on the whole projective orbit
after dividing them by four at two.

Indeed $L$ is dense in each $\mathbb C_p$ in the specified embedding.
The closure contains $i$ by taking positive rationals tending
$p$-adically to $-1$ and choosing signs of their real square roots.
Hence it contains $\mathbb Q^{\rm solv}=L(i)$. Its closure is closed
under radicals by approximating the radicand and factoring the
difference of powers, choosing the nearest root. It contains
$\mathbb Q_p$, so contains $\overline{\mathbb Q}_p$ because finite
Galois extensions of local number fields are solvable
([Kedlaya, Remark 4.2.3](https://kskedlaya.org/cft/sec_localcomp.html)).
For distinct rational primes combine individual approximations with
rational coefficients close to one at one prime and zero at the
others by the Chinese remainder theorem.

At odd $p$ prescribe $w(\alpha_j)r_j$ with residues linearly
independent over $\mathbb F_p$. At two choose units
$t_0,t_1,\ldots,t_{d-1}$ with residues independent over
$\mathbb F_2$. Prescribe the first $d-1$ values as $t_j$ and
the last as $2t_0-\sum_{j=1}^{d-1}t_j$. Interpolate over each local
field, then approximate the coefficients by the same $L$-polynomial
closely enough that all value errors at two have valuation greater
than one. Dividing a signed sum by two gives residue
$\bar t_0+\sum_{j\in J}\bar t_j'$ where $J$ is the set of flipped
rows and the last primed residue is the sum of the first $d-1$.
The only collision is simultaneous reversal. Squaring preserves
distinctness. At odd primes equality of squares requires equality
up to a common sign, with the same conclusion. This defeats a
preselected list of collision tests on arbitrary weights. It does
not give a sparse equation for those weights.

## 8. Verification and remaining drawing

[WALL_offset_pair_readout.py](scripts/WALL_offset_pair_readout.py)
[exact], Python 3.12 and SymPy 1.12. Run from the repository root
with Python and the script path. The ten printed checks passed.

* The two builders take exact polynomial data. The algebraic test
  uses $X^4+\sqrt2 X+3$ with pair polynomial $T^6-12T^2-2$ and
  separately $X^4+X+3$ whose form $X^2+1$ has norm 17.
* The two-power derivative test gives support
  $\{-6,-3,4,7,14\}$. The two-offset quadratic cut checks the
  coefficient bound in (11) after both norm eliminations.
* For the pair and phase decoder checks only, use conjugate test
  rows $\alpha=(t-1/t)/2$, $r=(t+1/t)/2$ generated by
  $t=2+j+i(1+j^2)$ and their conjugates for $0\le j<m$.
  For $m=5$, (2) has full support $0,\ldots,45$ and the five
  real labels return the correct five quadratics.
* At $m=4$ all $8!$ labellings give the two orbits of 15. The test
  uses the separating matching code $\sum_{\{i,j\}\in M}\alpha_i\alpha_j$
  and $v=2$ in §1.2. Every real direction of every real structure
  decodes. The exceptional centralizer and linear-group calculations
  of §3 are checked independently of the row values.
* The phase products are distinct and the ray has 16 points for both
  $m=4,5$. For $m=4,b=1$ and $m=3,b=X+2$ the phase polynomials have
  full supports $0,\ldots,64$ and $0,\ldots,16$. The polynomial and
  (10) hold on **every** projective pattern in both tests.
  The off-diagonal rank check uses exact Gaussian elimination over
  $\mathbb Q(i)$ for products and ratios, two frequency pairs and
  all the displayed nonconstant support types.

The split test inputs verify identities only. The alternating-group
hypothesis comes from the previous paper. The ten previous checks in
[WALL_offset_generators.py](scripts/WALL_offset_generators.py) also
passed. The older subgroup enumeration cited in (4) is used from
its recorded output. The new general proofs await independent audit.

**Precise break.** For $d\ge10$ it would suffice to draw a primitive
generator of one conjugate-pair field by an operation exposing all
its real embeddings. The explicit input (2) has degree $\binom d2$
and exactly $d/2$ real roots. In degree eight it suffices to draw
one real affine label instead. Neither polynomial has been matched
to an available engine in general. A nonseparated pair function
such as a change of variable *after* taking (7) escapes the rank
test. The full degree of the original projective field is still
$2^{d-2}$ and no proper intermediate subfield of it was used to
lower (1). The smaller fields start a tower outside it. There is
no conclusion of nonmembership in $P$, or change to the status of
real closedness for $P$, $M_8$ or $M$.
