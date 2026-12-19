# Pair products in nonnormal auxiliary towers

2026-12-19 · Codex · Front 4, full $P$. New proofs **[proof-review]**.
The geometric input is [Wall-Offset-Ampleness](Wall-Offset-Ampleness.md) §§1–2.
The family comes from [Wall-Offset-Sweeps](Wall-Offset-Sweeps.md) §§6–8.

**Result.** For every $n\ge5$ there are infinitely many $S_n$ targets
with $4n$ available shifts for which **every proper nonempty subproduct
fails on every target pair** (§2). Over the solvable closure of the
shift splitting field, the positive quadratics used by the offsets
have rank $2n-1$. Passing to a nonnormal field can repair them.
With the target group still $A_n$, making $n-2$ of them square costs
exactly $2^{(n-2)d}$ in extension degree before taking solvable closure,
where $d=n-1$ in odd degree and $d=n-2$ in even degree (§§1, 3).
The required fields exist with real generators. Drawing them remains open.
The step obstruction in §1 also covers arbitrary old square classes
and allows partial factorization of the target.

## 0. Relevance gate and attempted construction

Try to repair the failed shifts by taking just **one branch** of each new
auxiliary polynomial. This allows a nonnormal extension. For a missing real
root $s$ of degree $n$, try to make the positive quadratics
$Q_z(s)=(s-z)(s-\bar z)$ squares, or even just make many of their
classes equal. The offset construction can then recover $s$ by a linear
dependence. It is enough to succeed in the field of the **one chosen root**.
A projective polynomial identity on all factors would be stronger.

* **Tower test.** Over a solvably closed base with alternating target group,
  can a tower with no nonsolvable primitive affine steps of characteristic
  two kill any old square class at $s$ before obtaining $s$ up to solvable
  extension? The proposed obstruction tracks the sign changes still possible
  over the splitting field. A loss in a different kind of step, or a loss
  invisible on the orbit of $s$, would defeat the argument. Success rules
  out this whole method of repair even when other target roots have been
  obtained and the remaining group is smaller.
* **Orbit test.** In the Chebyshev construction, is there any proper nonempty
  subproduct that is square on a pair of target roots over the enlarged
  splitting field? In particular the conjugate pairs used by the actual
  offsets must be tested. An extra relation could remove a required step.
  If the full product is the only relation, independence gives a separate
  obstruction for every independent class one wants to kill.
* **Sharpness test.** Can actual nonnormal fields attain the proposed bound,
  compatibly with complex conjugation and without lowering the target group?
  If so, it identifies exactly which auxiliary extensions would suffice as
  fields. If not, sign compatibility could impose a further obstruction.

The checks in the companion script test steps of these arguments. These
questions are uniform in the degree and in tower length. No degree-specific
front is reopened.

## 1. A tower obstruction for every square class [proof-review]

Work in characteristic zero. Write $K^{\rm solv}$ for the compositum of
finite solvable Galois extensions of $K$. This field has no nontrivial
finite solvable extensions in the Galois sense. Indeed a further finite
solvable Galois extension descends to some finite solvable stage by
descending its defining data and automorphisms, and adjoining every conjugate
there still gives a solvable group. In particular it is quadratically closed.

Let $B=B^{\rm solv}$, and let $s=\alpha_1$ be a root of $f$ with splitting
field $N/B$ acting as $A_n$ on $\alpha_1,\ldots,\alpha_n$, $n\ge5$.
Consider **any** finite tower
$$
 B=E_0\subset E_1\subset\cdots\subset E_l,\qquad F=E_l^{\rm solv}.
$$
Refine it into steps without proper intermediate fields, called primitive
steps. Their groups are those of their normal closures, in the action on
embeddings over the preceding field. An **affine step in characteristic
two** means this permutation group has a regular normal elementary abelian
$2$-subgroup. Equivalently, in suitable coordinates the group consists of
the translations of $\mathbb F_2^e$ and an irreducible linear stabilizer.
The coefficient fields remain of characteristic zero.

**Theorem 1.** Suppose $s\notin F$. If $r$ independent classes in
$B(s)^\times/B(s)^{\times2}$ become squares in $F(s)$, **every** primitive
refinement has at least $r$ nonsolvable affine steps in characteristic two.
Each of the $r$ required steps has degree $2^e$, $3\le e\le n-1$.

If the target group over $F$ is still $A_n$, all $r$ required steps have
the following exact group and degree. Put
$$
 V=\{x\in\mathbb F_2^n:\textstyle\sum x_i=0\},\quad
 C=V\cap\langle{\bf1}\rangle,\quad W=V/C,\quad
 d=\dim W=\begin{cases}n-1& n\text{ odd},\\ n-2& n\text{ even}.\end{cases}
$$
The group is $W\rtimes A_n$ acting on $W$, the degree is $2^d$, and
$2^{dr}\mid [E_l:B]$. The degree and step count can be attained together.

In particular, if a primitive refinement has **no** such nonsolvable
affine steps, the map on old square classes is injective until $s\in F$.
This applies for example to towers of solvable steps and primitive
steps with full symmetric or alternating group in their natural action.
In high degree the latter groups have no nontrivial abelian normal
subgroup. This excludes a class of nonnormal towers of arbitrary length
and arbitrarily large step degrees. The assertion concerns groups **over
the actual preceding field**, starting with $B$. Base change to $B$ can
change a polynomial's group and its primitive refinements.

### 1.1 Pair descent and simultaneous signs

We give details of a useful descent that does not need the auxiliary
field to be normal. Let $k$ be any field of characteristic zero with
target group containing $A_n$, and $q_i=q(\alpha_i)\ne0$ for
$q\in k[X]$. Suppose the square roots of **all** $q_iq_j$ belong to the
splitting field over $k$. Then
$$
                 v^2=bq\bmod f,\qquad b\in k^\times,
                 \quad v\in k[X],\quad \deg v<n.                 \tag{1}
$$
Here and below projective equality of witnesses means up to one nonzero
scalar. For the $A_n$ subgroup, the stabilizer of an ordered pair is
$A_{n-2}$ and has no quotient of order two. Transport one square root
to equivariant choices $c_{ij}$ on ordered pairs. Reversal has constant
sign $\epsilon$. By transitivity on ordered triples,
$c_{ij}c_{jk}c_{ki}/(q_iq_jq_k)$ is a constant sign as well. Reversal
therefore gives $\epsilon^3=1$. Negating all choices if needed gives
triangle sign $+1$. Now $r_1^2=q_1$ and $r_j=c_{1j}/r_1$ give
$r_ir_j=c_{ij}$ and $r_i^2=q_i$. This vector is projectively fixed by
the inverse image of $A_n$ in the absolute group. It is the **unique**
such projective root vector. The ratio of two choices is a sign vector
fixed up to a common sign, and $A_n$ has no sign character and is
transitive. Hence normality of $A_n$ in the target group makes the
projective vector invariant over $k$ as well. Interpolate and normalize
one nonzero coefficient to one to get (1). This expands the pair argument
of [Wall-Offset-Ampleness](Wall-Offset-Ampleness.md) §5.

Now take independent representatives $q_1(s),\ldots,q_r(s)$ over $B$,
writing $q_j\in B[X]$. Put
$$
 R=N\big(\sqrt{q_j(\alpha_i)}:1\le i\le n,\ 1\le j\le r\big).
$$

**Lemma 2.** $\operatorname{Gal}(R/B)=V^r\rtimes A_n$ in the simultaneous
signed permutation action. In particular, the products
$q_j(\alpha_1)q_j(\alpha_2)$ are independent modulo squares in $N$.

*Proof.* The product of the chosen roots in each column is in $B$ since
its square is in $B$. Thus even signs in each column and a common
permutation of the rows give an upper bound. The kernel $U$ over $N$
is an $A_n$-stable subspace of $V^r$. Every nonzero linear combination
of columns has some nonconstant sign in $U$. Otherwise all pair products
for the corresponding product of the $q_j$ are squares in $N$, so (1)
and $B^\times=B^{\times2}$ contradict independence.

Regard $U$ as matrices with rows in $\mathbb F_2^r$. The differences of
rows, taken over all its matrices, span $\mathbb F_2^r$ by the preceding
paragraph. For each such difference $w$, subtract a translate by a
3-cycle to obtain a matrix supported on at most three specified rows,
one equal to $w$. Subtract the translate by a 3-cycle on that row and
two outside those three. The result has exactly two copies of $w$ if
$w\ne0$, and all other rows zero. Moving the pair and adding gives
$U=V^r$. Since projection to $A_n$ is onto, this proves the group
assertion. Flipping row 1 and a row outside the tested pair in an
arbitrary column proves the last claim. $\square$

The same 3-cycle argument for one column shows that any $A_n$-submodule
of $V$ containing a nonconstant vector is $V$. In particular $W$ is
irreducible and faithful (the action is nontrivial and $A_n$ simple).

### 1.2 How a primitive step can remove signs

Use the images $G_i=\operatorname{Gal}(RE_i/E_i)$ inside
$\operatorname{Gal}(R/B)$, and $U_i=G_i\cap V^r$. The $G_i$ decrease.
Let $H$ be the permutation image on the target over $F$. It is perfect
since $F=F^{\rm solv}$. It is contained in every row permutation image.
Consequently the $U_i$ are $H$-modules even though $G_{i+1}$ need not
be normal in $G_i$. Conjugation on signs only sees the row permutation.

If $U_{i+1}\ne U_i$, then $E_{i+1}\subset RE_i$. Indeed a drop in
$G_i$ requires $E_{i+1}\cap RE_i\ne E_i$ by the Galois correspondence,
and the step is primitive. Thus the step group is the image of $G_i$ on
$G_i/G_{i+1}$. The normal abelian subgroup $U_i$ acts nontrivially,
hence transitively since its orbits are blocks. Its point stabilizer
$U_{i+1}$ is the kernel of this action because it is abelian. Its
image is regular, and
$$
        U_i/U_{i+1}\quad\text{is irreducible for }G_i,\qquad
        [E_{i+1}:E_i]=|U_i/U_{i+1}|.                         \tag{2}
$$
Indeed an invariant proper nonzero subgroup would give a block system.
The linear part of the affine group is exactly the action by conjugation
on this quotient, since a permutation commuting with all translations is
a translation. If the final $H$ acts nontrivially on it, the linear part
contains a nontrivial perfect subgroup, so this step is nonsolvable and
its dimension is at least three ($\mathrm{GL}_2(2)$ is solvable).

**Why at least one different step per column?** Filter the ambient signs
by $D_j=\{x:x_1=\cdots=x_{j-1}=0\}$, where $x_j$ denotes column $j$.
Put $L_{ij}=\operatorname{pr}_j(U_i\cap D_j)\subset V$.
For any strict step (2), exactly one of the inclusions
$L_{i+1,j}\subset L_{ij}$ is strict. In fact the filtration on
$U_i/U_{i+1}$ induced by $D_j$ has successive quotients
$L_{ij}/L_{i+1,j}$, by projection and its kernel. All terms are
$G_i$-stable, so irreducibility proves the assertion and the bound
$e\le\dim V=n-1$.

For the last field $F$, use $G_*=\operatorname{Gal}(RF/F)$ and
define $U_*,L_{*j}$ likewise. This terminal change contributes only
trivial $H$-factors. In detail, $G_*$ is normal in $G_l$ because
$F/E_l$ is Galois. Thus $[G_*,U_l]\subset U_*$ and the action on
$U_l/U_*$ is trivial for $H$. The same holds on its filtered pieces.
This argument also works for a terminal solvable closure of infinite
degree.

Let $O$ be the $H$-orbit of row 1. Since $s\notin F$, $|O|>1$.
All columns of $U_*$ vanish on $O$ since each $\sqrt{q_j(s)}$ belongs
to $F(s)$, and this transports to every row of $O$. For each $j$ the
chain starts at $L_{0j}=V$ and ends in the kernel of restriction to
$O$. That restriction has nontrivial $H$-action. Its image is the full
permutation space if $O$ is proper, and $V$ otherwise. If $H$ were
trivial on every successive quotient of this chain, it would act through
a group of upper unitriangular matrices on $V/L_{*j}$, a finite 2-group.
A perfect group has trivial image there. This contradicts the action
on the restriction. So each $j$ uses a different nonsolvable step (2).
For $H=A_n$, the only nontrivial simple factor of $V$ is $W$, with
multiplicity one, and the row image throughout is exactly $A_n$.
This gives the precise group and divisibility in Theorem 1. $\square$

**Pair version.** Even without a square in $F(s)$, suppose that for
each $j$ the single product $q_j(\alpha_1)q_j(\alpha_2)$ is square in
$FN$. The same lower bound holds if $s\notin F$. Now $L_{*j}$ is
annihilated by the functional $x_1+x_2$ on $V$, and by its $H$-orbit.
This functional is moved by $H$. Different unordered pairs give distinct
functionals for $n\ge5$, and a perfect group stabilizing a pair must
fix its two letters. Thus $H$ acts nontrivially on $V/L_{*j}$ as before.
In the absence of the specified steps, even a single such pair square
for a nonsquare old class requires **both** roots in $F$, by symmetry.
A projective witness (1) at the end supplies all pair squares. Therefore
without these steps it requires the **whole** splitting field in $F$.
This extends the normal-field obstruction of
[Wall-Offset-Sweeps](Wall-Offset-Sweeps.md) §8 to nonnormal towers of the
stated type.

### 1.3 Sharpness as field theory

Take the actual interpolants $v_j(\alpha_i)=\sqrt{q_j(\alpha_i)}$ in
$R[X]$, of degree $<n$. Adjoin their projective coefficient vectors one
at a time, meaning ratios to a nonzero coefficient. In Lemma 2, a pure
permutation sends the listed values and evaluation points together.
A sign in column $j$ fixes its projective vector exactly when constant.
Thus after $t$ columns the fixing group inside $R/B$ is
$$
                 (C^t\times V^{r-t})\rtimes A_n .
$$
Each successive field has degree $2^d$ over its predecessor and primitive
group $W\rtimes A_n$ by the irreducibility of $W$. The target group stays
$A_n$ even after taking the solvable closure, since $A_n$ is perfect.
There the scalar in (1) can be absorbed for each column. These are
nonnormal extensions attaining the full-group bound.

If $B$ is stable under complex conjugation, $f,q_j$ have real coefficients
and every $q_j$ is positive at every real target root, take real square
roots on real rows and conjugate choices on pairs of nonreal rows.
Interpolation then has real coefficients. The projective data can be
adjoined by **real** generators over $B$, and both the resulting field
and its solvable closure are stable under conjugation. This is an
existence proof of fields. No operation for adjoining those generators
to $P$ has been assumed.

### 1.4 Real primitive steps [proof-review]

**Test.** Could a primitive root step of a real trinomial provide the
necessary affine extension? A conjugation action with at most three fixed
points would leave this possible. A larger lower bound excludes it.

Let $B$ and $f$ be as in §1 with $B$ stable under complex conjugation,
$B^+=B\cap\mathbb R$, $s$ real and $f,q_j$ defined over $B^+$. Start
instead from a tower of real fields
$B^+=K_0\subset\cdots\subset K_l$ with $F=K_l(i)^{\rm solv}$. Keep
independence over $B(s)$ and $s\notin F$ as before. In **any real
primitive refinement**, at least $r$ steps have nonsolvable affine
groups in characteristic two and degrees $2^e$ as in Theorem 1. Each
of those steps has at least $2^{\lceil e/2\rceil}$ real embeddings
over its preceding real field.

To see this, $R/B^+$ is Galois because the full set of radicals and
the target roots are stable under conjugation. Use $G_i$ over $K_i$
inside $\operatorname{Gal}(R/B^+)$ and $U_i=G_i\cap V^r$ as before.
Here $V^r$ is still the group over $N$, which contains $B=B^+(i)$.
Conjugation acts on these signs by the target row permutation and fixes
the column labels. Thus every argument of §1.2, including the terminal
normality since $F/K_l$ is Galois, goes through over the real fields.
This does not assume that a primitive extension remains primitive on
adjoining $i$. On the embeddings of each required step, conjugation
fixes the chosen real embedding. With that as origin it acts linearly
on the translations by an involution $J$ (possibly the identity).
Since $(J-1)^2=0$, at least half the dimension is fixed. Fixed embeddings
are exactly the real ones.

If the group over $F$ stays $A_n$, the relevant quotient of $V$ is
$W$ with the same row action, now allowing odd permutations from the
real base. In particular $e=d$. For $t>0$ real target roots and
$k=(n-t)/2$ nonreal pairs, the fixed dimension on $W$ is
$$
                 k+t-1-\dim C .
$$
Indeed a sign vector fixed modulo constants has difference from its
conjugate zero on a real row, so is already fixed. Count one bit per
pair and real row, impose even parity, then quotient by $C$. For a
totally real target every embedding of each required step is real.

Consequently a tower of **primitive** adjunctions by real trinomials
$x^D+ax+b$, even interleaved with solvable steps, cannot repair a single
old real class before obtaining $s$ up to solvable extension. There are
at most three distinct real roots by the derivative, whereas the required
steps have at least four. With unchanged $A_n$ and $n\ge7$, even primitive
adjunctions by $x^D=$ quartic and degree-$\le8$ steps cannot do it.
Here $d\ge6$, and $x^D$ minus a quartic has at most six distinct real
roots by its fifth derivative and Rolle's theorem for $D>4$. The required
degree is at least 64. These statements are about actual primitive root
fields over their preceding fields, irrespective of other factors of
the polynomial. For an **imprimitive** adjunction a large number of real
embeddings of a substep need not extend to real embeddings of the entire
adjunction. The next bound accounts for that possibility.

### 1.5 A field forced inside an imprimitive step [proof-review]

Assume now that the group over $F$ stays $A_n$. Keep the real setup of
§1.4. There is a stronger conclusion than a divisibility from primitive
refinement. The last real field $K_l$ itself contains the field of a
choice of **all $r$ projective interpolants** from §1.3. Indeed each
square in $F(s)$ gives (1) over $F$ because $f$ stays irreducible there.
The projective point is unique over $F$ and $F/K_l$ is Galois, so every
normalized coefficient lies in $K_l$. Each vector arises from sign
choices as in §1.3 by removing its scalar in the algebraic closure.

Let $D$ be the subfield of $K_l$ generated over $B^+$ by those ratios.
Then
$$
 [D:B^+]=2^{dr},\qquad
 \#\{\text{real embeddings over }B^+\}=2^{br},\qquad
 b=k+t-1-\dim C\ \ge d/2 .
$$
Indeed complexification preserves the degree of this real extension.
By §1.3 the orbit over $B$ is $W^r$, realized by translating the chosen
projective vectors. Their starting point is real and conjugation acts
on each translation by its row permutation. Section 1.4 counts the fixed
points. This identifies an actual subfield, including its signature,
even when the entire real tower is compressed into one adjunction.

**Test on an unrefined tower.** Fix the span of the $r$ original real
classes. For one raw step $K_{j+1}=K_j(\beta)$ let $u>0$ be the increase
in dimension of the kernel on this span upon passing from
$K_j(i)^{\rm solv}(s)$ to $K_{j+1}(i)^{\rm solv}(s)$. Use $u$
representatives of a basis of the increase, products of the original
representatives. With $B'=K_j(i)^{\rm solv}$ they are independent in
$B'(s)$ modulo squares. Apply the preceding result over the real part
of $B'$ to the single adjunction of $\beta$. The terminal solvable
closure is unchanged by this base change, since $B'$ is already inside
$K_{j+1}(i)^{\rm solv}$ and both solvable closures are idempotent.
The degree
$$
 \delta=[(B'\cap\mathbb R)(\beta):B'\cap\mathbb R]=[B'(\beta):B']
$$
divides $[K_{j+1}:K_j]$ by normality of $B'/K_j$. If $\beta$ satisfies
a nonzero polynomial over $K_j$ with **fewer than $2^{bu}$ distinct
real roots**, then
$$
                   2^{du+1}\mid [K_{j+1}:K_j].                 \tag{8}
$$
In fact $\delta/2^{du}$ must be even. Otherwise each of the $2^{bu}$
real embeddings of the forced subfield would extend to a real embedding
of the field generated by $\beta$, by odd degree. These embeddings give
distinct real roots of the polynomial, a contradiction.

In particular, at unchanged $A_n$ **no tower of real trinomial steps of
degrees below $2^{d+1}$** can repair a nonsquare old real class, even
allowing imprimitive steps and interspersed solvable extensions. A solvable
step gives no increase because the preceding solvable closure already
contains it. Trinomials have at most three real roots and $b\ge2$.
For $n\ge7$ the same conclusion allows $x^D=$ quartic below that
threshold since $b\ge3$. Bound (8) concerns the actual extension degree,
which is at most the engine degree. It does not assert divisibility of
the degree of a reducible input polynomial. For one step repairing all
$n-2$ independent offset classes of §3 by a trinomial, the required
degree is at least $2^{d(n-2)+1}$.

## 2. The full product is the only relation [proof-review]

**Theorem 3.** For **every $n\ge5$** there are infinitely many rational
pairs of parameters in the families below with these properties.

* $f$ has degree $n$, group $S_n$ and a real root $s$. All $4n$ roots
  $z$ of the irreducible $g$ are purely imaginary and available in $P(i)$.
  For $B$ the solvable closure of the splitting field of $g$ we have
  $B\subset P(i)$, and the target group over $B$ is $A_n$.
* In $B(s)^\times/B(s)^{\times2}$ the $4n$ classes $[s-z]$ have rank
  **$4n-1$**, with just the full-product relation.
* More strongly, for **every** $i\ne k$ and every nonempty proper subset
  $J$ of shifts,
  $$
           \prod_{z\in J}(\alpha_i-z)(\alpha_k-z)
                    \notin N^{\times2},\qquad N=B(\alpha_1,\ldots,\alpha_n).
                                                              \tag{3}
  $$
  This includes one shift, its product with its complex conjugate, and
  comparisons of any two distinct conjugate pairs.

The last assertion follows from the rank by Lemma 2, using any $4n-1$
shifts as basis. The proof below replaces both local tests of
[Wall-Offset-Sweeps](Wall-Offset-Sweeps.md) §§6–7 by a single calculation
on a double cover. Thus neither of the earlier congruence conditions on
$n$ is needed for this theorem.

### 2.1 The polynomials and generic groups

Write $T_j$ for the Chebyshev polynomial of the first kind. Start with
indeterminates $a,c$ over $\mathbb Q$, $k=\mathbb Q(a,c)$, and put
$$
\begin{array}{c|c|c|c|c}
 & f(X)& h(X)&m&w(X)/2^{2-2n}\\ \hline
 n\ \mathrm{even}& T_n(iX)-aX & T_2(iX)&2n&a^2 X^2-c\\
 n\ \mathrm{odd}& T_n(iX)/i-a(1+2X^2)&T_4(iX)&n&a^2(1+2X^2)^2+c .
\end{array}
$$
All coefficients are rational functions over $\mathbb Q$. Define
$$
 H(Y)=T_m(Y)-4(1-2c)a^2(Y+1)+8c^2-1,\qquad g(X)=H(h(X)).
$$
The leading coefficient of $g$ is $2^{4n-1}$. Substitution in
$T_4(t)=8t^4-8t^2+1$ gives
$$
                     g(X)/2^{4n-1}\equiv w(X)^2\bmod f.          \tag{4}
$$
We use monic normalization only for the auxiliary product.

Here are the generic group details, including the small endpoints.
For $f$, after a constant change of variable and rescaling of $a$ use
the rational function $T_n(y)/D_0(y)$, with $D_0=T_b$ and $b=1,2$
in the even and odd cases respectively. Numerator and denominator are
coprime. The pole cycle type is $(n-b,1^b)$. For $b=1$ it gives double
transitivity. For $b=2$ a proper block containing one fixed letter is
invariant under the long cycle and cannot contain that whole cycle by
size. So a nonsingleton such block would have size two, impossible for
odd $n$. The action is primitive in either case.

Finite critical points avoid $\pm1$ by the endpoint derivatives and
avoid all zeros and poles by simplicity. They are simple by
$$
 (1-y^2)(T_n'D_0-T_nD_0')'=(b^2-n^2)T_nD_0
$$
at the critical points. There the critical value $v$ satisfies
$v^2=n^2/(b^2+(n^2-b^2)D_0^2)$ by the Chebyshev derivative identities.
Opposite arguments have opposite nonzero values. For $b=2$ there is
one more possibility for equal values at different points, namely
$y'^2=1-y^2$. Then $T_n(y')^2=1-T_n(y)^2$ by odd parity and the
addition formulas. Equality forces $T_n(y)^2=1/2$, hence
$(2D_0)^2=16/(n^2+4)$. But $y=(u+u^{-1})/2$ then gives $u^{4n}=-1$,
so $2D_0=u^2+u^{-2}$ is an algebraic integer, impossible. Thus a finite
branch gives a transposition. Its conjugate edges form a connected graph
by primitivity, proving the generic $S_n$ claim.

For $H$, the generic $T_m(Y)+pY+q$ has group $S_m$. For generic $p$
its derivative has simple zeros giving distinct critical values. For
example set $p=t^{m-1}$, substitute $Y=tu$ and divide by $t^m$. At
$t=\infty$ the limit $2^{m-1}u^m+u$ has that property. Thus in the
$q$-line the finite branch cycles are transpositions and generate the
transitive geometric group (the loop at infinity is their inverse product).
Here $q-p=8c^2-1$ and $p=-4(1-2c)a^2$, so $p,q$ are algebraically
independent and passage to $k$ costs a tower of quadratics. Hence the
group over $k$ contains $A_m$.

### 2.2 One whole block fails by a double-cover calculation

Take $\Omega=\overline{\mathbb Q(a)}$, so the target roots are constants.
Completing the square in $c$ gives
$$
 \tfrac12 H(Y)=(2c+a^2(Y+1))^2-D(Y),\qquad
 D(Y)=(1+a^2(Y+1))^2-(1+T_m(Y))/2.                             \tag{5}
$$
The polynomial $D$ is squarefree in $\Omega[Y]$. Indeed with $A=a^2$
it is a quadratic in $A$ of nonzero discriminant over $\mathbb Q(Y)$.
Thus a repeated irreducible factor in $\mathbb Q[A,Y]$ would depend
only on $Y$ and divide the leading coefficient $(Y+1)^2$. At $Y=-1$
there is no zero for odd $m$, and for even $m$ the derivative there
is $2A+m^2/2$. Gauss's lemma and separability in characteristic zero
give the assertion after extending constants. Consequently the marked
root field of $H$ is
$$
             \Omega(c,Y)=\Omega(Y)(\sqrt{D(Y)}).
$$
In particular $H$ is irreducible over $\Omega(c)$ by (5) and Gauss's
lemma. Its group over $\Omega(c)$ is a nontrivial normal subgroup of
the group over $k$, so contains $A_m$. Since this action fixes every
root of $f$, the intersection of the two generic splitting fields has
degree at most two over $k$. The passage from the splitting field of
$H$ to that of $g$ uses only quadratic towers, by inversion of $T_2$
or $T_4$. Over $B$, now denoting the solvable closure of the generic
splitting field of $g$, the target group is therefore $A_n$. Indeed
the perfect subgroup survives the solvable extensions and the sign
quotient is removed. Also $B/k$ is normal by its definition.

For a marked root $Y$ of $H$, a block consists of all $z$ with $h(z)=Y$.
Its product at $s$ is $(h(s)-Y)/\operatorname{lc}(h)$. Suppose this
were square in $B(s)$. We would have (1) for $q(X)=h(X)-Y$ over $B$.
The projective witness is unique there since $B[X]/f$ is a field
and $B$ is quadratically closed. Normality over $k(Y)$ therefore
descends it to $k(Y)$, by normalizing one coefficient. Evaluating at
$\alpha_1,\alpha_2$ forces
$$
               (Y-h(\alpha_1))(Y-h(\alpha_2))
                      \in\Omega(c,Y)^{\times2}.                \tag{6}
$$
The $h(\alpha_i)$ are distinct. Equality defines an invariant partition
of a primitive action and $\deg h<n$ excludes a constant value on all
roots. The left side of (6) has two simple zeros in the rational
function field $\Omega(Y)$. It is neither square nor $D$ times a square,
since $D$ has $m\ge5$ distinct zeros. Those are the only two classes
that can become square in the quadratic extension (5), by squaring
$u+v\sqrt D$. This contradiction proves that **one full block** has
nonzero class. The same reasoning works for each block.

### 2.3 From one block to every subset

Let $\mathcal K$ be the kernel of the map from binary vectors on the
$4n$ shifts sending the unit at $z$ to $[s-z]$ in $B(s)^\times/B(s)^{\times2}$.
This kernel is invariant under the entire group of $g$ over $k$. To see
this, lift a permutation to the algebraic closure. It preserves $B$, and
we can return the moved target root to $s$ by an automorphism over $B$.
By (4) the all-ones vector lies in $\mathcal K$. On the block-constant
vectors, the kernel consists **only** of that line. Otherwise the
$A_m$ action and a 3-cycle on mixed entries give a difference of two
blocks in the kernel, and hence every such difference.

There is a parity issue here. For even $m$, equality of all block
classes alone would allow a common nonzero class. We exclude that as
follows. In the even case $h(X)=-1-2X^2$. The product of the **two**
blocks at distinct $Y_1,Y_2$ would give, by the same projective descent
to $k(Y_1,Y_2)$ as above, a square
$$
    \prod_{\nu=1}^2 (Y_\nu-h(\alpha_1))(Y_\nu-h(\alpha_2))
                           \quad\text{in }\Omega(c,Y_1,Y_2).   \tag{7}
$$

For odd $m$, equality of the block classes already contradicts §2.2
because their product is square. For even $m=2n$, write
$$
 A(Y)=1+a^2(Y+1),\quad T=T_n(Y),\quad D=A^2-T^2,\quad
 L(Y)=(Y-h(\alpha_1))(Y-h(\alpha_2)).
$$
If all block classes coincide then (7) holds for every pair of roots
of $H$. Apply §1.1 to **$H$** over $\Omega(c)$ with $q=L$.
It follows that $L(Y)$ is a square times a scalar $b(c)$ in the
marked root field (5).

Here $L$ has even divisor on (5). Its finite zeros are ramification
points since $D(h(\alpha_i))=0$ by (4)–(5), or directly by
$T_n(T_2(i\alpha_i))=2a^2\alpha_i^2-1=-A(h(\alpha_i))$.
At both points at infinity $Y$ has a simple pole and $L$ a double pole.
Consequently any odd order of $b$ on the finite $c$-line requires a
fibre **all** of whose multiplicities are even. The affine model (5)
is smooth and monic up to a constant in $Y$, so those multiplicities
are exactly the root multiplicities of $H(c_0,Y)$. The only such finite
value is $c_0=1/2$. Indeed
$$
 H=2T^2-4(1-2c)a^2(Y+1)+8c^2-2 .
$$
A square differing from $2T^2$ in degree at most one must equal it,
by factoring the difference with leading terms matched ($n>1$).
Thus $b$ represents either $1$ or $c-1/2$ modulo squares in $\Omega(c)$.

The first possibility was excluded in (6). For the second, use
$\sqrt D=2c+a^2(Y+1)$ and
$$
             (\sqrt D-A+T)^2=2(A-T)(A-\sqrt D).
$$
Thus $[c-1/2]=[A-T]$ in (5), constants in $\Omega^\times$ being squares.
Each of $A-T,A+T$ has $n$ distinct zeros and the sets are disjoint by
squarefreeness of $D$. The class of $L$ in $\Omega(Y)$ cannot equal
either of theirs, by counting odd finite orders ($2$ versus $n$).
These are exactly the two rational-function classes mapping to $[A-T]$
in (5). This excludes (7) for all pairs simultaneously and proves the
block-constant assertion in both parities.

It remains to exclude relations **inside** the blocks. The following
actions occur already over $\Omega(c)$.

* **Two shifts per block.** The shifts are square roots of $-(Y+1)/2$
  and their negatives. Over the splitting field of $H$ the sign group
  contains all even flips of the blocks. Otherwise its $A_m$-stable
  subspace of $\mathbb F_2^m$ consists of constant vectors by the mixed
  3-cycle argument. All pair products $(Y_i+1)(Y_j+1)$ would then be
  squares in that splitting field. By §1.1, $Y+1$ would be a scalar
  in $\Omega(c)$ times a square in (5). At either infinity of (5),
  $\sqrt D$ has pole order $n$ and so does $c$. Since $n$ is even,
  scalar orders are even there, whereas $Y+1$ has a simple pole.
  This is impossible. A relation nonconstant on a block, added to its
  translate flipping that block and one other, would give one or two
  whole blocks in $\mathcal K$, excluded above.
* **Four shifts per block.** In the coordinate $u=iX$, $T_4(u)$ has
  one simple ramification over $1$ (at zero) and two over $-1$.
  At a root $c_0$ of $c^2=(1-2c)a^2$ the specialization of $H$ is
  $T_n(Y)-1-4c_0^2(Y-1)$. This has simple roots and only $1$ of the
  two critical values of $T_4$. Indeed $c_0$ is transcendental over
  $\mathbb Q$ and the residual polynomial after dividing by $Y-1$
  is a nonconstant polynomial minus a transcendental constant. At
  $c_0=-1/2$ the same reasoning applies to
  $T_n(Y)+1-8a^2(Y+1)$, now with $-1$ as the sole critical value
  in the roots. At those respective marked roots $\partial H/\partial c$
  is $16(c_0+a^2)$ and $-8$, both nonzero. Thus a local loop, or
  adjoining a square root of a local uniformizer, gives a transposition
  within one block in the first case, and a double transposition
  interchanging the two $T_2(u)$ fibres within one block in the second.
  All other blocks are fixed pointwise. By transitivity on blocks
  transport both actions to the same block. The first swaps the two
  members of one $T_2(u)$ fibre, so together these generate a transitive
  2-group there, supported on that block (they preserve the two-pair
  partition). If a relation is nonconstant there, adding a translate
  yields a nonzero relation supported on that block. Such relations
  form an invariant binary subspace. Its nonzero vectors number an
  odd integer, so the 2-group fixes one, necessarily the whole block.
  This has already been excluded.

Thus $\mathcal K=\langle{\bf1}\rangle$. These same actions, together
with transitivity on blocks, show that $g$ is irreducible.

### 2.4 Rational specialization and the drawing

Specialize one **finite** Galois extension, the splitting field of $f,g$
together with all the $\sqrt{\alpha_i-z}$. Preserve its whole group on
these labelled roots. To justify passage through the infinite solvable
closure, let $D_0'$ be the subgroup of this finite group fixing all
shifts. The image over $B$ is precisely the last term of the derived
series of $D_0'$. Indeed the intersection with the solvable closure of
the shift splitting field is its maximal solvable Galois subextension.
The images over $B$ and then over $N$ (also fixing the target roots)
are therefore recovered entirely from the finite group with its actions.
In particular, the independent sign changes of Lemma 2 for any $4n-1$
columns survive group-preserving specialization. Together with (4)
this proves the rank and (3) after specialization.

For the specialization use [Serre, *Topics in Galois Theory*, Prop. 3.3.1
and Thm. 3.5.3](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf).
On a suitable open subset of the parameter plane the finite Galois cover
is étale and the labelled elements and their relations specialize.
Group drops lie in a thin subset. Its image misses an open set at some
finite list of places away from infinity. Weak approximation then leaves
infinitely many rational choices also meeting the following open conditions.
One can keep imposing the conditions modulo seven in the two progressions
of the prior paper if desired.

For even $n$ take $3n<(-1)^{n/2}a<4n$. The signs of $f$ at zero and
$1/n$ are opposite since
$T_n(i/n)=(-1)^{n/2}\cosh(n\operatorname{arsinh}(1/n))$
has absolute value less than two. For odd $n$ take $0<a<1$, with a
real root automatic. Take $0<c<1/2$ sufficiently close to $1/2$ so
$$
                  8c^2-1-8(1-2c)a^2>-1 .
$$
Then the linear perturbation of $T_m$ has absolute value strictly less
than one on $[-1,1]$. Alternating at the extrema gives $m$ distinct roots
in $(-1,1)$. The exact endpoint is
$$
  \cos(m\theta)=4(1-2c)a^2(\cos\theta+1)+1-8c^2,\qquad Y=\cos\theta .
$$
Its frequencies are $m,1,0$. Use the two sine graphs with phase shifts
and rescaling, isolate each intersection on $0<\theta<\pi$, then invert
$T_2$ once or twice by real square roots. This draws every imaginary
coordinate of the shifts. The hyperbolic identity was just a sign check.
There is no sparse characteristic-polynomial endpoint. The relevant rules
are the sine, affine, restriction and intersection constructors in
[Pptc/Defs.lean](../../Pptc/Defs.lean) and
[the engine inventory](ledger/FRONTS/engines-and-ppt-primitives.md) §1.
The solvable closure stays in $P(i)$ by complex radicals as in
[Wall-Offset-Sweeps](Wall-Offset-Sweeps.md) §1. This proves Theorem 3.
$\square$

## 3. What is needed for the offsets [proof-review]

In Theorem 3 the conjugate pairs are $\{z,-z\}$, giving $2n$ distinct
positive quadratics $Q_z(X)=X^2-z^2$. Their products have only the one
full-set relation by Theorem 3, so **any $2n-1$ are independent** in
$B(s)^\times/B(s)^{\times2}$. In particular these actual offset forms
cannot be used even in pairs of equal class via the towers excluded
in Theorem 1 while $s\notin F$.

* Making $n-2$ of them square in $F(s)$ before obtaining $s$ requires
  at least $n-2$ nonsolvable affine steps in every primitive refinement.
  The alternative of $n+1$ in one class requires at least $n$ such steps,
  by taking ratios to the first form. Both bounds allow the group to
  drop and other target roots to enter.
* Keeping $A_n$, the minimum extension degree before solvable closure
  for the first task is exactly $2^{(n-2)d}$. Section 1.3 attains it
  with real generators. If their real coordinates could be drawn, so
  could the real part of the resulting solvable closure $F$. Indeed
  $F\subseteq P(i)$ would be stable under conjugation. The square roots
  of $Q_z(s)>0$ in $F(s)$ are real, hence in $(F\cap\mathbb R)(s)$.
  The dimension argument on $1,s^2,s^3$ and the $n-2$ offset ordinates,
  followed by the circle recovery of
  [Wall-Offset-Ampleness](Wall-Offset-Ampleness.md) §§1–2, would then
  draw $s$. This is the intended acquisition step. No claim is made
  that this degree measures the cost of drawing $s$ by other methods.
* In fact each required real primitive step with unchanged $A_n$ has
  exactly $2^{d/2}$ real embeddings in these families. For even $n$ the
  signed target is $\cosh(n\operatorname{arsinh} X)-|a|X$. Its first
  term is an even polynomial with nonnegative coefficients and a positive
  quadratic coefficient by binomial expansion, so strict convexity and
  the signs in §2.4 give exactly two real roots. For odd $n$, writing
  $X=\sinh u$, the equation becomes
  $\sinh(nu)/\cosh(2u)=(-1)^{(n-1)/2}a$. The derivative is positive
  since $n-2\tanh(nu)\tanh(2u)>0$, so there is just one real root.
  Substitution in §1.4 gives the count. A primitive extension of degree
  $2^d$ in which every embedding over the preceding field is real would
  have the wrong signature for this step. At the opposite extreme,
  §1.5 gives the extra factor of two for imprimitive adjunctions with
  too few real roots.

**Scope and next test.** For **any** alternating target over such a base,
a fixed class cannot be repaired by an arbitrary number of primitive
full-symmetric root adjunctions interleaved with solvable extensions.
The sharp field construction isolates a specific unresolved question.
Can a legal intersection supply a primitive affine extension with the
action on $W$ in §1, for the projective interpolation data in §1.3?
For a single class and unchanged target group, a single primitive step
that supplies the witness up to solvable closure must already have this
action. Alternatively one can change the starting shifts or the target
generator. Neither theorem excludes them. There is no assumption that
all toolkit steps avoid affine groups, that all constructions are
algebraic towers, or that any of these particular targets is missing.
The real-closedness questions for $P,M_8,M$ remain open.

## 4. Verification [exact] and limits

The seven checks in
[WALL_offset_pairs.py](scripts/WALL_offset_pairs.py) passed with Python
3.12 and SymPy 1.12. They test coupled binary sign modules and filtration
dimensions, projective orbit sizes and moving pairs, the monic product
and double cover, the exceptional even fibre, both odd branch loops,
block actions and ranks, and the conjugation count. The finite tests
include both parity endpoints $n=5,6$. The two earlier scripts
[WALL_offset_ampleness.py](scripts/WALL_offset_ampleness.py) and
[WALL_offset_sweeps.py](scripts/WALL_offset_sweeps.py) also passed their
twelve checks. These are checks of identities and finite examples of
proof steps. The general module, descent, odd-degree extension and
specialization arguments remain paper proofs pending independent review.
No new Lean work was done.
