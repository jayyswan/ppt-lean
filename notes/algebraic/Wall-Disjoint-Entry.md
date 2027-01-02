# When a crossing must already contain the prescribed root

2027-01-02 UTC · Codex (GPT-6) · Fronts 4 and 5 · Full $P$

## 1. A global test for the paired route

The missing operation is to acquire a root of a prescribed
totally real symmetric polynomial over $\mathbb Q$. A
degree-$2n$ paired crossing would do it if the action on
the pairs were the action on that input. The high-degree
identification is missing in [Paired Auxiliaries](Wall-Paired-Auxiliaries.md).
Try a weaker global specification. Can several different
crossings supply the input **only through their combined
normal closure**, even if no pairing can be found on any
one of them? Can the first step supplying the input's
splitting field to the normal closure still leave the
actual field disjoint from it?

This is [Entry Steps §3, Question (DE)](Wall-Entry-Steps.md)
in a tower. The question includes imprimitive permutation
groups. If the disjoint case exists at linear degree, it
would give a way around the paired problem. If it costs
exponential degree, examine all the remaining possible
intersections, including ones with no individual root.
Test the predicted bounds on both sides by constructing
fields that attain them. The examples test field theory,
without assuming that the extremal fields can be drawn.

**Results [proof-review].** For $n\ge9$ the sharp minimum
degree for a disjoint entry is
$$
                 D_n=\begin{cases}
                 2^{n-2}& n\text{ even},\\
                 2^{n-1}& n\text{ odd}.
                 \end{cases}                              \tag{1}
$$
For an entry containing **no root** the sharp minimum is
$\binom n2$. In particular at degree $2n$ a successful first
entry already gives a root, and a genuine quadratic lift
can be recovered by factorization. No readout degree or
split-prime condition is required. At degrees below
$\binom n{11}$ and $n\ge128$, an entry for a totally real
input gives a root by the available degree-ten operation.

The bounds hold for first entries in arbitrary finite
algebraic towers. They concern the first occurrence of
this **particular** splitting field. They do not say that
an engine can be made to produce that occurrence.

**Checks planned.** Allow one hour for exact checks of
the compressed block argument, the inequalities used for
small index, and the parity and stabilizers of the extremal
examples. In particular try a quotient carried entirely
by the action inside blocks and one carried by the top.
A counterexample to descent through a block, or an extra
kernel on the extremal signs, would invalidate the
corresponding bound or sharpness claim.

## 2. Which degree counts?

Let $f$ have group $S_n$ or $A_n$ over a characteristic
zero field $F$, with splitting field $N$ and roots $s_i$.
Suppose $B\to B(\beta)$ is the first step in a finite
tower over $F$ at which the normal closure over $F$
contains $N$. Put
$$
 B_* = B^{\rm nor}(\sqrt{\operatorname{disc} f}),\qquad
 m=[B_*(\beta):B_*].
$$
This is the degree of the particular irreducible factor
over $B_*$, possibly smaller than the actual step degree.
The entry is **disjoint** if
$B_*(\beta)\cap B_*N=B_*$. It is **root-free** if
$B(\beta)$ contains none of the $s_i$.

We recall the argument in [Entry Steps, Theorem C](Wall-Entry-Steps.md)
[proof-audited in [Audit §1](Audit-Entry-Steps-Odd-Towers.md)].
Over $B_*$ the input group is $A_n$ by normality, simplicity
and the first-entry assumption. The splitting field of
the minimal polynomial of $\beta$ over $B_*$ contains
$B_*N$. Indeed the compositum of the splitting fields of
all its conjugates over $F$ contains $N$. A surjection
from a subdirect product onto a nonabelian simple group
factors through one coordinate. For two coordinates the
two projection kernels commute, so at least one has trivial
image. Induct by grouping coordinates. Thus one conjugate
splitting field contains $B_*N$, hence each does by normality.

This gives a transitive group $H$ of degree $m$ with a
specified surjection $\pi:H\to A_n$. Let $R=\ker\pi$.
The subgroup
$$
                         U=\pi(H_\beta)
$$
is the action on the input roots over $B_*(\beta)$. Its
index is the number of $R$-orbits on the $m$ points and
divides $m$. Disjointness means $U=A_n$, equivalently
that $R$ is transitive. The action over the **actual**
field $B(\beta)$ normalizes $U$ since $B_*/B$ is Galois.
Thus any subset of the input labels intrinsically determined
by the $U$-orbits descends to $B(\beta)$.

## 3. The imprimitive case reduces to a primitive one [proof-review]

**Block lemma.** Let a transitive finite permutation group
$H$ surject onto a nonabelian simple group $S$ with transitive
kernel $R$. There is a primitive permutation group of degree
at most that of $H$ surjecting onto $S$ with transitive
kernel. If $H$ is imprimitive the degree can be made strictly
smaller.

*Proof.* Choose a nontrivial block system. Let $L$ be
the kernel of the action on blocks. If $\pi(L)=1$, descend
to that action. The new kernel is transitive on blocks and
we can repeat.

Otherwise $\pi(L)=S$. On the individual blocks $L$ acts
as a subdirect product of its restrictions. By the
subdirect argument in §2 the map on $L$ factors through
its action on one block $C$. Let $H_C$ be the setwise
stabilizer and $J$ the pointwise stabilizer of $C$.
The key is to pass from $L$ to **all of $H_C$**. We
have
$$
               [J,L]\ \subseteq\ J\cap L\ \subseteq\ker\pi .
$$
The first inclusion follows from normality of both groups
in $H_C$, the second from the choice of $C$. Thus $\pi(J)$
centralizes $S$, so is trivial. The action $H_C/J$ on $C$
still surjects onto $S$. Its kernel is transitive since
an element of $R$ sending one point of $C$ to another
necessarily stabilizes $C$ setwise. Repeat in this smaller
degree. This proves the lemma.

## 4. Primitive disjoint entries [proof-review]

Let $H$ now be primitive and $R$ transitive, with quotient
$A_n$, $n\ge9$. Take a minimal nontrivial normal subgroup
of $H$ inside $R$, say $M=T^k$ for a simple group $T$.
It is transitive.

### 4.1. The affine case and the extension issue

If $T=C_p$ then $M$ is regular, as a faithful transitive
abelian group. We have $m=p^k$ and $H/M$ embeds in
$\mathrm{GL}_k(p)$ and surjects onto $A_n$. A lower bound
for representations of $A_n$ alone needs a justification
here. The linear group may contain only an **extension**
of $A_n$.

Choose a subgroup minimal among those mapping onto $A_n$.
Its given linear representation induces a nontrivial
projective representation since scalar matrices cannot
surject onto $A_n$. Apply [Feit–Tits, Theorem 1 as stated
in *Representations of extensions of simple groups*](https://link.springer.com/article/10.1007/s00013-025-02105-1)
to a nontrivial projective representation of **least**
dimension of this minimal extension, over the algebraic
closure. In characteristic two its dimension is at least
$R_2(A_n)$, where $R_p$ denotes the smallest nontrivial
projective degree in characteristic $p$. In odd characteristic
the lower bound is $\min(R_p(A_n),2^a)$ where $2a$ is the
least dimension of an irreducible embedding of $A_n$ in
a symplectic group over $\mathbb F_2$ (ignore the second
bound if none exists).

By [Wagner's bounds, Parker et al., Lemma C.4](https://pure-oai.bham.ac.uk/ws/portalfiles/portal/120260813/Almost_Lie_Type_revised.pdf#page=157),
$R_p(A_n)\ge n-2$, with $R_2(A_n)=n-1$ for odd $n$
and $n-2$ for even $n$. In particular $2a\ge n-2$
and $2^a\ge n-2$ for $n\ge9$. Hence for odd $p$ we get
$m\ge3^{n-2}>2^{n-1}$, and for $p=2$ exactly the lower
bound in (1).

### 4.2. Nonabelian minimal normal subgroup

Let $T$ be nonabelian. If $C=C_H(M)$ has nontrivial
image in $A_n$, that image is all of $A_n$. The centralizer
of a transitive group is semiregular, so
$m\ge|C|\ge n!/2>D_n$. Otherwise the quotient is carried
by $H/(MC)\le\operatorname{Out}(T)^k\rtimes S_k$.
By the Schreier theorem the outer part is solvable, so
the map to $A_n$ factors through a subgroup of $S_k$.
Thus $k\ge n$.

For completeness, a faithful transitive action of $T^k$
has degree at least $2^k$. Its point stabilizer $V$ contains
no coordinate factor. Separate the coordinates with proper
projection from those with full projection. Say there are
$b$ proper ones. On the full coordinates the projection
is a product of diagonal copies of $T$ on blocks. This
follows inductively by adjoining one coordinate. The kernel
in the new coordinate is either $T$ or trivial, and in
the latter case the new map from a product onto $T$ factors
through a single copy. No diagonal block can be a singleton.
Indeed the projection of $V$ to the proper coordinates
has no quotient or section $T$, by successively taking
kernels of projections to groups smaller than $T$.
Consequently the kernel of this projection maps onto
the whole product of diagonal copies. Otherwise the
remaining nontrivial quotient of that product would have
a quotient $T$. A singleton would therefore put a whole
coordinate factor in $V$. The index of $V$ is at least
$2^b |T|^{(k-b)/2}\ge2^k$, as claimed.

Combining with §3 proves (1) as a lower bound, including
all imprimitive disjoint entries. Neither the group nor
the field argument assumes a degree bound on earlier
steps.

## 5. What the actual field must contain [proof-review]

### 5.1. The quadratic threshold

Suppose $m<\binom n2$, $n\ge9$. The bound just proved
makes $U<A_n$ proper. We recall the small-index argument
for this range, extending the one in [Audit §2](Audit-Entry-Steps-Odd-Towers.md).
A primitive proper subgroup has index in $A_n$ at least
$\lfloor(n+1)/2\rfloor!/2$ by [Bochert's theorem](https://www.renyi.hu/~maroti/primitive.pdf#page=1).
This exceeds $\binom n2$ from $n=9$ on, checking the
two parities separately.

A transitive imprimitive subgroup preserving $b$ blocks
of size $a$ has index at least the number of such block
systems, since their stabilizer in $S_n$ contains an odd
permutation. For $a=2$ the number is $(n-1)!!$ and for
$b=2$ it is $\binom{n-1}{n/2-1}$. Both are at least
$\binom n2$ from even $n=10$ on. For $a,b\ge3$ choosing
the block containing 1 and then the next block containing
the least remaining letter gives at least
$2\binom{n-1}2\ge\binom n2$.

So $U$ is intransitive. Preserving any subset of size
$2$ through $n-2$ costs index at least $\binom n2$.
It follows that $U$ fixes one letter and is transitive
on the remaining letters. In fact $U=A_{n-1}$ there,
since a proper subgroup has index at least $n-1$ in
$A_{n-1}$ by simplicity and the order bound. The unique
fixed letter descends by §2. Thus
$$
          s_i\in B(\beta),\qquad n\mid m,\qquad
       [B_*(\beta):B_*(s_i)]=m/n .                        \tag{2}
$$
In particular an input root is already present in the
actual field. The equality for the relative degree uses
$B_*$, so if the step splits over $B_*$ one must use
$[B(\beta):B]/n$ for the relative degree before that
extension.

This is sharp for root-free entries. Take $\beta=s_1+s_2$.
The sums for different unordered pairs are distinct.
An equality for pairs sharing a letter would identify
two roots. An equality on disjoint pairs can be moved
by a three-cycle changing just one of the four letters.
Thus the stabilizer is the pair stabilizer, of index
$\binom n2$ both before and after passing to the alternating
group. It fixes no letter and the action on pairs is
faithful, so the normal closure contains $N$. After this
step a quadratic suffices to obtain the two roots.

### 5.2. A wider range in full PowerPoint

Suppose $n\ge128$ and $m<\binom n{11}$. Again $U$ must
be proper and intransitive. Here are the larger index
estimates needed in the same proof. The number of block
systems is
$$
        \prod_{j=2}^b\binom{aj-1}{a-1}
           \ \ge\ 2^{(a-1)(b-1)}\ \ge\ 2^{n/2-1}.
$$
For the first inequality each factor is at least
$\binom{2a-1}{a-1}\ge 2^{a-1}$. The last bound is
at most both $D_n$ and the Bochert lower bound, and
exceeds $\binom n{11}$ at 128 and thereafter since
$(n+1)/(n-10)<\sqrt2$.

No union of $U$-orbits has size in $[11,n-11]$.
Thus a unique orbit has size at least $n-10$. Otherwise
all have size at most ten, and successively adding them
until first reaching eleven would give a forbidden union
of size at most twenty. The complement of the big orbit
has size between one and ten. By §2 it is stable over
$B(\beta)$. Its monic root polynomial has coefficients
in that field.

For a **totally real** input and an actual step over
$B\subset P$ with $\beta\in P$, every root of this factor
lies in $P$ by [AllDecics, theorem
root_Pconstructible_deg10_coeffs](../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
[Lean]. It is nonzero, has degree at most ten and all
coefficients belong to $P$ by field arithmetic. This
gives one or more real roots. It need not select a given
label. No assertion about a complex factor with no real
root is needed.

### 5.3. Recognition of a genuine pair

For a real number field of settings $B$ in the first-entry
situation, take an irreducible equation $g$ for a real
crossing $\beta$, of degree $2n$ over $B$. Its normal
closure over the ground field brings in $N$ **if and
only if** $g$ has a quadratic factor over the formal
input algebra $B[Y]/(f)$. No bound on the degree of the
formula in $Y$ is required.

Indeed $f$ is irreducible over $B$ since $A_n$ acts. For
the forward direction use (2) to place some $s_i$ inside
$B(\beta)$. Then $\beta$ has degree two over $B(s_i)$.
Conversely, a root of such a quadratic has degree $2n$
over $B$, so adjoining it to $B(s_i)$ gives exactly its
own field over $B$. This field contains $s_i$. Conjugate
to the chosen crossing over $B$ and its field contains
an input root. This proves the normal closure assertion
and works even when $m=n$ over $B_*$.

The factor and readout are unique at the chosen crossing.
In $B(\beta)$ exactly one input label is fixed, by §5.1.
In $B[Y]/(f)$ one may therefore identify the two argument
values over each label. Alternatively, factor $f$ over
$B[T]/(g)$, take the unique linear factor and evaluate
its constant term with sign reversed at $T=\beta$. These
are algorithms on presented number fields before the real
evaluation. The final evaluation is only arithmetic.
They allow dense changes of generator and do not ask for
the unknown real root as a setting.

In particular for a batch of independent crossings over
the same settings, combining normal closures cannot
supply a shortcut. If the joint normal closure first
contains $N$, §2's subdirect argument puts it in the
normal closure of at least one individual step. If all
degrees are below $\binom n2$, (2) applies to that step.
For degree $2n$ the factor test is exact. This says what
to recognize, not how to select a successful equation.

## 6. Sharp disjoint examples for each totally real input [proof-review]

Let $F=\mathbb Q$ and $f$ be any totally real $S_n$ or
$A_n$ input, $n\ge9$. Scale the roots by a positive
integer to make them integral. With no loss use $s_i$
for the scaled roots. One can choose an integer $t$
making every $x_i=t+s_i$ positive and their square
classes independent over $N$.

Indeed choose a prime outside the discriminant of the
monic integral polynomial of the scaled roots, at which
$\prod_i(T+s_i)$ has a simple root modulo the prime.
Such primes exist by the elementary prime-divisors
argument. If the finite list of all primes dividing
nonzero values had product $M$, translate the polynomial
to $G$ with $G(0)\ne0$. Then $G(G(0)M u)/G(0)$ would
be integral, equal to 1 modulo $M$ and arbitrarily large
in absolute value. At the chosen prime prescribe $t$
modulo its square so the product has valuation one and
take $t$ sufficiently large. The prime is unramified in
$N$ and at any chosen place above it exactly one $x_i$
has valuation one with the rest units. Conjugation gives
one such place for each label, proving independence.

Write $r_i=\sqrt{x_i}>0$. Prepare just
$B=\mathbb Q(\sqrt{\prod_i x_i})$, an available quadratic
field. The product is rational and nonsquare even over
$N$. Independence gives the full signed permutation
group over $\mathbb Q$, since each permutation from
the input group lifts by permuting the $r_i$ without
sign changes. Over $B$ the group is $V_0\rtimes G$,
$V_0$ the even sign vectors and $G=\operatorname{Gal}(N/\mathbb Q)$.
Take
$$
  \theta=\sum_i r_i,\qquad
  \beta=\begin{cases}\theta^2& n\text{ even},\\
                      \theta& n\text{ odd}.
        \end{cases}                                       \tag{3}
$$
Distinct signed sums are distinct by linear independence.
For odd $n$ no two even sign patterns differ by simultaneous
negation. For even $n$, squaring identifies exactly those
pairs. Thus $B(\beta)/B$ has degree (1), also over $B_*$
where $G$ is replaced by $A_n$. The stabilizer still
maps onto $A_n$, so the step is disjoint.

On the orbit of (3) the translation module is $V_0$ for
odd $n$, and $V_0/\langle\mathbf1\rangle$ for even $n$.
The alternating action is faithful on either module.
Indeed weight-two vectors distinguish unordered pairs
even modulo complementation for $n>4$. The kernel of
the orbit action therefore has trivial projection on
$A_n$. The splitting field over $B_*$ contains $NB_*$.
The same argument over $B$ uses $G$, so $N$ enters the
normal closure over $\mathbb Q$ precisely at this step.

The examples give actual totally real field extensions
of optimal degree, improving the size $2^n$ model in
[Entry Steps §2.3](Wall-Entry-Steps.md). The definition
(3) uses missing roots. It is not a PowerPoint operation.
