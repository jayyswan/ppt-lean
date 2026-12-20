# A square root before the sine crossing

2026-12-19 · Codex (GPT-6) · Front 4, full $P$.
New proofs [proof-review]. Independent audit pending.

## 0. The question and the result

Can a preceding number change which **primitive** equations a sine
crossing solves? Consider the following experiment. Start with a rational
parameter, allow arbitrary rational functions of it as coefficients,
and try any fixed finite list of independent Chebyshev and two-frequency
equations. Also allow their splitting fields, taken together. Compare with
taking just one square root first and using it in the crossing.

The test is whether the first list can give a root on infinitely many
rational inputs of the construction below. A coincidence of splitting
covers, a quotient hidden in a higher-degree equation or a low-genus
exceptional specialization could all defeat the separation. For iteration
the second test is whether parallel inputs can consume two levels of the
tree at once. The tests concern whole classes of constructions as in
[the wall plan](PLAN-wall.md) §§0–0.2. The numerical and symbolic checks
are checks of the argument.

**Theorem A [proof-review].** For every $n\ge9$ there is a polynomial
over $\mathbb Q(t)$ of degree $n$ and a real interval of rational inputs
with the following properties.

* Every root is real and obtainable in $P$ by one square root followed
  by a Chebyshev crossing with that output in a coefficient.
* Outside a finite set the group is $S_n$. For **each fixed finite
  menu** below, outside a finite set depending on the menu, even after
  adjoining **all complex roots** of all menu equations the action on
  these $n$ roots still contains $A_n$. Further radicals and arbitrary
  root steps of degree $<n$ still cannot give one root.
* In particular the preparatory square root itself can be in the menu.
  The saving comes from using its value **as a coefficient**.

The following are allowed together in the first round. Coefficients
are rational functions in $t$ over a fixed real number field. Constant
field extensions of finite degree are harmless. An equation is nonzero,
with constant components and repeated factors handled only once.

1. Arbitrary polynomial equations of degree $<n$.
2. Chebyshev equations $T_p(Y)+aT_q(Y)+b=0$, $1\le q<p\le 2n-3$.
3. The full two-frequency sine equation of [C1 §1](C1.md) in its
   algebraic phase coordinate, with frequencies $p>q\ge1$ and
   **cleared Laurent width** at most $2n-3$ (remove monomial factors).
4. Polynomial equations of degree $\le 2n-3$ with at most $n-1$
   **distinct real roots** on the input interval. This includes real
   power equations with a cubic or quartic tail within that degree
   bound by Rolle's theorem as detailed below.
5. Any fixed covers over the input line of normalized ramification
   $R$ below the bound in §5, including inverse rational and elliptic
   pencils in $t$ of **unbounded** degree.

The real-root condition in item 4 applies away from finitely many
exceptional parameters. An arbitrary polynomial whose coefficients use
an earlier answer belongs to a later round. Rational arithmetic is
free. The group test even allows complex arithmetic after the menu.

**Theorem B [proof-review].** For each $h\ge1$ there is a family
of degree $n^h$ admitting **$h+1$ rounds** for one root or for
all roots in parallel. Every fixed first menu needs at least that
many rounds outside its finite exceptional set. The upper bound
chooses a menu containing the specified quadratic.
After the first menu allow any number of root adjunctions **each of
degree $<n^2$ over the field at the start of that round**, even granting
their full normal closures. Between rounds allow arbitrary towers of
degree $<n$ and solvable extensions. This free allowance begins **after**
the first simultaneous menu. All the upper-bound crossings are legal
PowerPoint operations.

For $h>1$ the target is imprimitive with full iterated symmetric wreath
group outside a finite set. Its first layer is Theorem A. The first
round restriction matters. With arbitrary first-round polynomials of
degree $n$ the input itself solves that layer, and $h$ rounds suffice.
There is also an unrestricted **$h$-round** lower bound for degree
$<n^2$ adjunctions with the free steps, even when the recipes change
with every input. This last bound holds for the same families outside
a finite set independent of the recipes.

## 1. The polynomial and the actual drawing [proof-review]

Use an intermediate rational parameter $u$. A fixed rational substitution
$u=t^M$ in §5 makes the arithmetic assertions cofinite. The drawing works
already in $u$. Put $z=\sqrt{D(u)}>0$, and write $Y=zX$. Use
$$
  T_n(Y)+aY+b=0,\qquad
  (a,b)=
  \begin{cases}
     (zA,B)& n\text{ even},\\
     (A,zB)& n\text{ odd}.
  \end{cases}                                                   \tag{1}
$$
Here $D,A,B$ are rational functions over $\mathbb Q$. The rational
target is
$$
 F(u,X)=
 \begin{cases}
   T_n(zX)+DAX+B & n\text{ even},\\
   T_n(zX)/z+AX+B & n\text{ odd}.
 \end{cases}                                                   \tag{2}
$$
Parity eliminates $z$. The coefficients used in the crossing do
depend on its choice. Taking the opposite sign just negates $Y$.

Here is one prescription. Put $d(u)=u-1$ for even $n$. For odd $n$ put
$$
          d(u)=\frac{uT'_n(u)-T_n(u)}{u^3}.
$$
This is a polynomial with distinct nonzero roots in $(-1,1)$.
Indeed $T_n(u)/u$ has $n-1$ distinct real roots, so its derivative
$u d(u)$ has $n-2$ distinct interlacing roots, one of them zero.
For either parity choose polynomials by Chinese remainders as follows,
using $A=N_A/(u-3)$ and $B=N_B/(u-2)$.

| location | $D$ | $A$ | $B$ |
|---|---|---|---|
| $0$ | $1$ | $0$ | $0$ |
| $2$ | $1$ | $0$ | simple pole of residue $1$ |
| $3$ | $1$ | simple pole of residue $1$ | $0$ |
| mod $(u-4)^2$ | $1$ | $-n^2$ | $n^2-1+(u-4)$ |
| mod $d^2$, even | $d$ | $1$ | $-T_n(0)$ |
| mod $d^2$, odd | $d$ | $-T'_n(u)$ | $1$ |

Apply the last row of the correct parity only. Entries at regular
points specify values unless a modulus is given. Denominators are
units for every congruence involving the corresponding regular
function. These prescriptions use only rational arithmetic.

On a sufficiently small interval about $0$, $D>0$ and $|a|+|b|<1$.
The signs at $\cos(j\pi/n)$ alternate, so (1) has $n$ distinct roots
in $(-1,1)$. Compute $z$, then cross the two sine graphs giving
$\cos(n\theta)=-a\cos\theta-b$, and read $Y=\cos\theta$ and $X=Y/z$.
If $a=0$ use a line. Rational crops isolate any required solution.
These are the sine, affine, restriction and intersection rules of
[Pptc/Defs.lean](../../Pptc/Defs.lean) and the interval form of
[the engine inventory](ledger/FRONTS/engines-and-ppt-primitives.md) §1.
The first quadratic is $Z^2-D$ with support $\{2,0\}$.
The ordinary monomial support of (1) is all even powers through $n$
and power one for even $n$, all odd powers through $n$ and power zero
for odd $n$, away from coefficient cancellations. Its **Chebyshev**
support is contained in $\{n,1,0\}$. No graph of (2) is drawn.

A useful input test follows directly. For a monic polynomial
$X^n+c_{n-1}X^{n-1}+\cdots$ first translate to kill $c_{n-1}$.
In the translated coefficients try $D=-n/(4c_{n-2})$ using the
ratio of the two leading terms of $T_n$. For $D>0$ compare all
coefficients through degree two with the monic normalization of
$T_n(\sqrt D X)$. If they match, the two remaining coefficients
give $a,b$ by rescaling. The sign inequality suffices for all
roots. This test works over any already constructed real coefficients,
including those obtained by previous crossings. The interpolation
table is for proving separation, not a restriction on this algorithm.

## 2. Four local tests [proof-review]

Work geometrically in characteristic zero. List the cycle lengths on
the $n$ roots around the indicated parameter values. We use the local
parameter of the **normalized cover**, so a zero of the leading
coefficient in (2) does not discard roots.

* At $2$, a simple pole of $b$ gives an $n$-cycle. At $3$, a simple
  pole of $a$ gives an $(n-1)$-cycle and one fixed sheet. To see both
  statements, balance the leading term with the pole term. The large
  roots have pole orders $1/n$ or $1/(n-1)$ with distinct leading
  constants. In the second case multiplication by $u-3$ gives the
  remaining simple root near zero. The scaling $z$ is a local unit.
* At $4$ take $z=1$ on the local branch. The double root at $Y=1$
  of $T_n(Y)-n^2Y+n^2-1$ has $T''_n(1)=n^2(n^2-1)/3\ne0$.
  At any multiple root use
  $$
        (1-Y^2) T'_n(Y)^2+n^2 T_n(Y)^2=n^2 .
  $$
  Substitution gives $n^2(n^2-1)(Y-1)^2=0$ after dividing by $n^2$.
  Thus this is the only collision. The first variation in $u$ at
  the collision is $1$, giving a single transposition.

These three elements give $S_n$. The long cycles imply transitivity
and double transitivity. Conjugating the transposition gives them all.

**The fourth test matters.** At a root $c$ of $d$, $z$ is a local
parameter on the double cover. A turn in $u$ replaces $z$ by $-z$.
A simple nonzero pair $\pm r$ of the limiting $Y$-polynomial is
exchanged on the $X$-sheets, by $X=Y/z$. At a nonzero double root
$r$ with nonzero first variation in $z$ the two local branches split
in $\sqrt z$. When $-r$ is also such a double root, one turn
exchanges the two clusters and two turns swap the branches inside
each. The four sheets form one 4-cycle.

For odd $n$ the limiting polynomial is $T_n(Y)-T'_n(c)Y$.
Its only multiple roots are $\pm c$. Indeed the same differential
identity gives
$$
        (1+(n^2-1)Y^2)T'_n(c)^2=n^2
$$
there, and these doubles are exact since $d$ has simple roots.
The first variation is $1$. The zero root is simple and gives one
fixed sheet. The profile is
$$
                       (4,\,2^{(n-5)/2},\,1).                   \tag{3}
$$
For even $n$ the limiting polynomial is $T_n(Y)-T_n(0)$.
Its interior extrema of this value are double and its endpoints
of this value are simple. Every nonzero double has first variation
$r$. At zero put $Y=zX$ and divide by $z^2$. The limiting equation
is $T_n''(0)X^2/2+X=0$ with two simple roots, hence two fixed sheets.
The profile is
$$
      (4^{(n-2)/4},1^2)\quad(n\equiv2\bmod4),\qquad
      (4^{(n-4)/4},2,1^2)\quad(n\equiv0\bmod4).                 \tag{4}
$$
The extra two-cycle comes from the endpoints. In every case a
4-cycle occurs and the moved cycles are neither a uniform partition
of $n$ nor a uniform partition of $n-1$ with one fixed sheet.

## 3. Why the direct engines fail [proof-review]

First test a geometric orbit of $n$ sheets isomorphic over the
parameter line to the root cover of (2). It must exhibit all four
tests. They persist after $u=t^M$ since the indicated locations
are finite and nonzero. The two long cycles can be tested at
**real** points above $2$ and $3$.

### 3.1 Chebyshev equations

For $T_p(Y)+a(t)T_q(Y)+b(t)$ remove $\gcd(p,q)=s$ by using
$T_s(Y)$ as variable. This changes the splitting field by a
solvable extension only. Indeed $T_s(Y)=v$ is solved over complex
numbers by a quadratic, an $s$-th root and the reciprocal formula.
For the orbit test assume $\gcd(p,q)=1$. The group argument in
§4 applies to the reduced equation.

Here is the local reason for the frequency bound. A finite limiting
root, after clearing the poles of the coefficients and reducing,
has multiplicity at most four. Substitute $Y=(v+v^{-1})/2$.
The five exponents $0,\pm p,\pm q$ give a Vandermonde matrix for
the first five Euler derivatives, so the multiplicity at $v\ne0$
is at most four. Either inverse over finite $Y$ is nonzero and
a ramified substitution can only increase the multiplicity.
If clearing a pole kills $T_p$ the limit is a constant or a
multiple of $T_q$ plus a constant, with multiplicities at most two.

For a root going to infinity with pole order $\lambda>0$ in the local
parameter, the dominant terms come from the exponents $p,q,0$ alone.
Within each Chebyshev polynomial its leading monomial strictly dominates.
Write $\lambda$ in lowest terms with denominator $e$. For a two-term
balance the nonzero leading constants are simple and the local cycles
all have length $e$ dividing the difference of the two exponents.
For a three-term balance $e$ divides both $p$ and $q$, so $e=1$.
The leading trinomial has nonzero roots of multiplicity at most two,
again by the Euler derivatives. These assertions follow by scaling
after the substitution of an $e$-th root of the local parameter.
Each simple leading constant lifts uniquely, and the denominator
forces its stated orbit length. At an integral slope a cluster of
multiplicity two can at most exchange its two sheets.

Thus a cycle of length $n$ or $n-1$ requires that length to divide
one of $p,q,p-q$. For $p\le 2n-3$ it must equal that difference.
To get both lengths one needs $p=n$ and $\{q,p-q\}=\{1,n-1\}$.
There is a subtlety if $q=n-1$. A balance of $q$ with zero can
then give the $(n-1)$-cycle, leaving one larger root. At the
fourth test, for either $q$, a 4-cycle at infinity requires a
two-term balance of width $n$ or $n-1$. It accounts for that entire
width in 4-cycles and leaves at most one sheet. A finite 4-cycle
at a pole is impossible by the preceding multiplicity bound.

At a regular parameter a finite multiplicity four would require
$T_p+aT_q+b$ to have its first three derivatives zero. In angle
coordinates away from the endpoints, the first and third force
both $\sin(p\theta)$ and $\sin(q\theta)$ to vanish (if $a=0$,
the multiplicity is at most two). Coprimality forces an endpoint.
There the map from the phase coordinate has local degree two,
so the five-term bound gives multiplicity at most two. This
excludes (3) and (4) in every case.

### 3.2 Full sine phases and equations with few real roots

After multiplication by a phase monomial the sine equation has
exponents among $0,p-q,p,p+q,2p$. The variable $v=\exp(i\theta)$
has real structure $v\mapsto1/\bar v$. At a real point of the
parameter line the unique $n$-cycle on a real copy of the target
cover must be stable under this structure. Indeed conjugation
inverts a local loop and preserves that orbit. All sheets in the
cycle have the same limiting point of the phase line. That point
is therefore on the unit circle, where the reduced Laurent
polynomial has multiplicity at most four by the same five Euler
derivatives. This contradicts $n\ge9$. This test uses the phase
coordinate, not the generally transcendental angle. It also
applies after a rational half-angle parametrization.

For item 4 a real copy would have $n$ real sheets above all regular
inputs in the small interval. In particular $Y^p$ minus a quartic
cannot do this for $p>4$. Its fifth derivative has only zero as
a possible real zero, so six distinct roots are the most possible
by Rolle. For $p\le4$ the degree suffices. The reality and uniqueness
needed in these two tests are proved next.

## 4. Small permutation actions and parallel steps [proof-review]

Two finite group facts keep the tests valid for arbitrary auxiliary
fields. Details are included because looking only at a single chosen
root could miss a quotient in its normal closure.

**Lemma 1.** For $n\ge9$ the following hold.

1. If $D_0\le S_m$ surjects onto $S_n$ and $m<2n$, at least one
   orbit is the natural $n$-letter action through this surjection.
2. If $D_0\le S_m$ surjects onto $A_n^r$, then $m\ge nr$.

*Proof.* In (1) one orbit action still has the quotient. Otherwise
the kernels on all orbits map onto at least $A_n$, and so does
their intersection, by taking commutators and using perfection.
For a transitive action with kernel $K$ of the surjection, if $K$
is intransitive, its orbits give a transitive $S_n$-set of size
less than $2n$. By the small-index theorem
([Dixon–Mortimer 5.2B](https://doi.org/10.1007/978-1-4612-0731-3),
$r=2$, also [the small-index statement](https://laxarchive.org/lax-461425/Lax461425.DixonMortimer.html))
it has size $n$ with a point stabilizer, or size two. In the
first case each orbit of $K$ is a singleton. In the second the
kernel on two blocks would map onto $A_n$ while embedding in
a product of two symmetric groups of degree less than $n$.
This is impossible by the same intersection argument and orders.
If $K$ is transitive but the action imprimitive, the kernel on
any proper block system likewise has trivial image, because the
blocks each have size less than $n$. Pass to the smaller action
on blocks, still with transitive kernel.

For (2) induct on $m$. Normal subgroups of $A_n^r$ are products
of factors, as is seen by commuting with each factor separately.
For an intransitive action each factor survives through at least
one orbit action by the commutator argument. Assign each to one
such orbit and use induction there. For a transitive imprimitive
action on $b$ blocks of size $e$ let $B$ be the block kernel,
mapping onto $s$ factors. The block action has the other $r-s$
as quotient. Inside $B$ the kernels on individual blocks have
images normal in those $s$ factors. The images are conjugate under
$A_n^r$, hence identical. They must be trivial by commutators.
Thus if $s>0$ a single block action of $B$ carries all $s$ factors.
Induction gives $b\ge n(r-s)$ and $e\ge ns$ for the nonzero
terms. This suffices since $be\ge b+e$ for $b,e\ge2$.
If the surjection is an isomorphism in a primitive action,
$r=1$ or there are two commuting transitive simple factors,
each regular, with no third (the centralizer of a transitive
group is semiregular). The order bound gives the claim in both
cases.

It remains in both proofs to exclude a primitive counterexample
with nontrivial kernel. Choose a minimal normal subgroup $N$ of
$D_0$ inside that kernel. It is transitive. If abelian it is regular
elementary abelian of order $m=p^a$. The point stabilizer embeds
in $\mathrm{GL}_a(p)$ and maps onto the quotient. Its order is
less than $2^{(\log_2 m)^2}$, too small. For (1) use
$(\log_2(2n))^2 < \log_2(n!)$ at $n=9$ and thereafter
(the increment on the left is decreasing and less than two).
For (2) use $(\log_2(nr))^2\le r(\log_2 n)^2<r\log_2(n!/2)$,
since $(\log x)^2/x$ decreases for $x\ge9$.

Otherwise $N=T^j$ with $T$ nonabelian simple. Its centralizer
is trivial or regular. If regular, $N$ is regular too and the
centralizer is isomorphic to $N$. This centralizer is minimal
normal since every nontrivial normal subgroup must be transitive.
If its image is nontrivial then in (1) its order is already
at least $|A_n|>m$. In (2) it supplies just one factor, so
$j=1$ and $T=A_n$. The quotient modulo the two regular groups
embeds in $\operatorname{Out}(T)$ and is solvable by
[Schreier's theorem](https://seis.bristol.ac.uk/~tb13602/docs/permgroups_14.pdf#page=8).
Thus $r=1$ and $m=|A_n|$ suffices.

With centralizer killed, the quotient comes from a subgroup of
$\operatorname{Out}(T)^j\rtimes S_j$. The base is solvable and
has trivial image. For (2) this leaves a smaller permutation
action with the same quotient, since $j<m$ by taking the valuation
at any odd prime dividing $|T|$ in $|T|^j\mid m!$. For (1) one
gets $j\ge n$ by orders, impossible since that valuation is at
most $m/2<n$. This completes both inductions. $\square$

**Consequence for the first menu.** In a common geometric Galois
closure let $\pi$ denote projection onto the target $S_n$.
If the kernel of the action on one menu equation has trivial
image, its permutation group surjects onto this very $S_n$.
By Lemma 1(1) the target occurs as an actual orbit. It is unique
by degree. For real equations the orbit is preserved by conjugation
and its equivariant identification with the target is unique
(the centralizer of $S_n$ is trivial). Hence this identification
descends to the real base. The phase argument uses its indicated
real structure. For item 4 the isomorphism gives $n$ real points
wherever both covers are étale with distinct specialized coordinates
in the interval, excluding finitely many parameter values. This
justifies §3.2. The reduction by $T_s$ in §3.1 is legitimate because
a solvable normal subgroup has trivial image in $S_n$.

Therefore every such kernel maps onto at least $A_n$. This remains
true upon intersecting all of them by the commutator argument.
It is essential here that the number of equations can be large
while the sheet bound applies **separately** to each.

## 5. Specialization and independent high-degree pencils [proof-review]

Take $M\ge2n+1$ and use $u=t^M$. Write
$$
                 R(X)=\frac{\sum_{x\in X}(e_x-1)}{\deg(X/\mathbb P^1_t)}
                    =2+\frac{2g(X)-2}{\deg(X/\mathbb P^1_t)}
$$
for a smooth connected geometric cover. Test each normalized
component separately. The bound in item 5 is $R(X)<M/n$.
There are $M$ distinct branch points with a transposition above
$u=4$. The three other profiles survive too.

**Lemma 2.** For any common geometric Galois cover with group $G$
and target projection $\pi:G\to S_n$, a subgroup $J$ whose coset
cover has $R<M/n$ contains a subgroup normal in $G$ mapping onto
at least $A_n$.

*Proof.* If $H=\pi J$ is proper then the graph of transpositions
in $H$ is disconnected. At least $n-1$ edges are absent, so a
transposition moves at least $2/n$ of the cosets of $H$. Each
lift moves at least that fraction on $G/J$, and contributes
at least $1/n$ to $R$. This exceeds the budget in total.
If $H=S_n$ and the core of $J$ maps trivially, the faithful
action modulo the core has quotient $S_n$ with point stabilizer
surjecting onto $S_n$. By
[Wall-Pair-Ramification, Lemma 2](Wall-Pair-Ramification.md#2-a-group-lemma-for-hidden-quotients-proof-review)
each lift moves at least half the sheets. This gives $R\ge M/4$.
The cited lemma uses [Burness–Guralnick, Theorem 4 and §6](https://seis.bristol.ac.uk/~tb13602/docs/BG_fpr_revised.pdf)
for the primitive case. Thus the core has nontrivial normal
image, as required. $\square$

At a rational specialization include all the first menu covers,
the target and any fixed constants in a common arithmetic Galois
closure. Remove the finitely many branch and bad reduction values
of these function field presentations in characteristic zero.
Let $D_*$ be the image of the absolute Galois group of the number
field of inputs in this finite group, identified by a choice of a
point on the geometric fibre. The quotient by $D_*$ has a rational
point over this input, since the identity coset is fixed. The
geometric component through it has action on $G/J$ for
$J=D_*\cap G$, where $G$ is the geometric normal subgroup.
There are finitely many subgroups and components. By
[Faltings' theorem](https://math.mit.edu/~roed/courses/18.782/LectureNotes33.pdf#page=1)
outside a finite set of inputs this component has genus at most
one, even allowing a fixed finite field enlargement defining all
components. Hence $R\le2<M/n$.

Apply Lemma 2 to $J$ and to each component in item 5. Intersect
the resulting cores and the action kernels from §4, using all
conjugate components for the high-degree items. The intersection
is normal in $G$, lies in $D_*$, fixes all menu sheets and all
constants and maps onto at least $A_n$. The specialized group
itself maps onto $S_n$ by the proper-image part of Lemma 2.
This is the simultaneous assertion, including possible exceptional
factorizations of auxiliary equations. A subgroup of $A_n$
of index $<n$ is all of it by simplicity and orders. Solvable
extensions leave perfect images untouched. This proves Theorem A.

In particular item 5 includes any inverse $R_0(y)=t$ for a
rational function of any degree, and the analogous genus-one
covers. It also includes covers whose equations have coefficients
with a common pole divisor of degree $\le e$ if $2e<M/n$,
by [the bidegree estimate](Wall-Pair-Ramification.md) §6.
One can choose $M$ to cover any prescribed such bound, uniformly
in the degrees of those equations. Items 2 and 3 have **no**
bound on pole divisors. A rational substitution of arbitrary
degree on the right of an arbitrary high-degree pencil need
not satisfy item 5.

## 6. Dependent crossings at every later level [proof-review]

Fix the first cover in $t$ and the small real interval of §1,
shrinking it so that all $|X|<2$. To each parent value $x$ attach
the $n$ solutions $y$ of
$$
       x=g_j(y)=b_j+a_j(T_n(y)+\epsilon_j y),\qquad 2\le j\le h.
                                                               \tag{5}
$$
At each level use the same rational constants for every parent.
Choose $0<\epsilon_j<1/4$ sufficiently small, $a_j>5$ and
$|b_j|\le1$. Then $|\epsilon_j|+|(b_j-x)/a_j|<1$.
Each of these drawings is (1) with the new dials
$\epsilon_j,(b_j-x)/a_j$ and no normalization. The support is
again contained in $\{n,1,0\}$ in the Chebyshev basis. Iterated
substitution gives the rational target
$$
           F(t^M,g_2(g_3(\cdots g_h(Y)\cdots))).
$$
It has degree $n^h$ and $n^h$ distinct real roots. The parent of
a computed leaf is recovered by (5), recursively up to the top.

**Choosing the constants.** The $n-1$ extrema of $T_n$ are simple.
Adding $\epsilon_j y$ separates their critical values for all
sufficiently small nonzero $\epsilon_j$. The derivatives of the
critical values at zero are the distinct critical points themselves,
by differentiation at an extremum. Write $v_i$ for the resulting
distinct critical values. The polynomial $g_j$ over the line of
its values has geometric group $S_n$. The finite branch cycles
are transpositions and generate the transitive group since the
loop at infinity is their inverse product.

On the smooth geometric splitting curve $B$ of the preceding
levels let $x_v$ be the parent functions. They are distinct and
nonconstant by transitivity and the nonconstant top equation
(a constant top row would contradict its group). Choose the new
$b_j,a_j$ so that the inverse images on $B$ of
$b_j+a_jv_i$ under $x_v$ are unramified for $x_v$ and for
$B\to\mathbb P^1_t$, avoid **all** parent poles, and are pairwise
disjoint as $(v,i)$ varies.

These are effective finite algebraic avoidances. For fixed
critical value avoid the images of finite bad sets, including
all coincidences $x_v=x_w$ for distinct parents. For distinct
$i,k$ the ordered pair $(b_j+a_jv_i,b_j+a_jv_k)$ varies in a
plane, whereas $(x_v,x_w)$ lies on a curve. Each prohibition
therefore cuts out a proper closed set of choices, after taking
closures if needed. Rational choices exist in the required open
box. Equivalently one can enumerate rational choices and test
the discriminant of the preceding leaf polynomial and the finite
resultants for the prescribed values. The proof requires no choice
depending on an unknown leaf.

**Monodromy.** For each parent the splitting field of (5) after
base change to $B$ still has group $S_n$. Over the $x_v$-line
every finite critical value is unramified throughout $B$. Thus
the intersection of the splitting field of $g_j(y)-x_v$ with
the function field of $B$ is unramified there. Elsewhere it can
ramify only at infinity. There is no nontrivial cover of the
projective line branched at only one point, by Riemann–Hurwitz.
The intersection is trivial, which suffices since the splitting
extension is Galois.

The new kernel is a subgroup of the product of parent symmetric
groups projecting onto each. At a chosen finite branch point on
$B$ one factor has a transposition and all others are unramified.
Conjugating within the kernel supplies every transposition in
that factor alone. Doing this for each parent gives the full
product. Therefore at level $j$ the group is the full height-$j$
tree group $W_j$, with $W_1=S_n$ and kernel
$S_n^{\,n^{j-1}}$ over $W_{j-1}$. The arithmetic group lies in
the same tree group, so equals it too.

**Cofinite full group.** At every level $j$ there are more than
$2n$ parameter values giving a transposition in just one sibling
set and identity elsewhere through level $j$. At the top these
are the $M$ values of §5. For later levels it suffices to choose
$a_j,b_j$ so as to obtain enough such values. Here are details
to ensure this count without a genericity assumption on heights.

The degree of $x_v:B\to\mathbb P^1$ is at least
$|W_{j-1}|/n^{j-1}$ times the degree of the top row as a function
on its own root curve. Indeed on the level-$(j-1)$ root curve
one has $x_{\rm top}=g_2\circ\cdots\circ g_{j-1}(x_v)$.
The degree to the top root curve is $n^{j-2}$, equal to the
polynomial degree in that formula, so the two functions on their
respective root curves have the same degree. The top function
has at least $M$ distinct poles, one above each preimage of $2$,
by §2. Project the $n^{j-1}(n-1)$ disjoint inverse images on $B$
to $t$. Each base value has at most $|W_{j-1}|$ preimages.
This gives at least $M(n-1)$ values. At each such value $B$ is
unramified and all other parent equations are regular and
unbranched, so the stated cycle is indeed present.

In a proper subgroup of $W_h$ take the first level $j$ where
its projection is proper. Above the full projection to $W_{j-1}$
the subgroup meets the pure sibling transpositions in equal counts
at every parent, by transitivity. At each parent at least $n-1$
are missing, or the graph is connected and all factors are present.
Thus a pure transposition at that level moves at least $2/n$ of
the cosets, just as in Lemma 2. The quotient has $R>2$. Applying
the same specialization argument to the full tree shows that
outside a finite set the specialized group is $W_h$. This argument
also applies to the projection of $D_*\cap G$ when the common
cover includes the first menu.

**Keeping the tree after round one.** Let $U_j$ be the subgroup
using $A_n$ independently at every vertex of the height-$j$ tree.
It is perfect by induction. A normal subgroup of $W_h$ projecting
onto at least $A_n$ at the top contains $U_h$. Indeed at each
deeper level commute lifts moving a parent with a pure bottom
permutation at that parent. This gives two supported entries.
Commuting again at that one parent gives the whole alternating
factor there. This alone describes the bottom kernel. To see
that pure alternating permutations at the higher levels also
belong, quotient first by the bottom alternating factors.
The remaining bottom group is an elementary abelian sign group.
In this quotient commutation with the moving lifts gives all
even-weight sign vectors by transitivity of the projected $U_{h-1}$
on parents. Modulo those vectors the extension is the direct
product of $W_{h-1}$ with the total sign. Commutators of lifts of
$U_{h-1}$ now give $U_{h-1}$ with trivial total sign by perfection.
This proves the assertion, starting from $h=1$. The intersection
in §5 is normal in the geometric group, which maps onto $W_h$,
so this argument applies to its image.

## 7. Counting rounds, including unlimited parallelism [proof-review]

Suppose the image on the target contains $U_j$ on a subtree, acting
trivially elsewhere. Restrict to its full preimage in the absolute
Galois group of the current field. A solvable extension preserves this
image by perfection. So does an extension of degree less than $n$,
since every nontrivial quotient of $U_j$ has order at least $|A_n|$
(all its composition factors are $A_n$), too large for the coset
action on fewer than $n$ letters.

For $j\ge2$, project first onto $U_2$. Any nontrivial normal subgroup
of $U_2$ contains its bottom $A_n^n$. A nontrivial bottom entry gives
one factor by commutation and then all by transitivity. An element
moving a parent first gives such an entry by commutation.

For a polynomial of degree $m<n^2$ the kernel fixing all its roots
cannot have trivial image on $U_2$. Otherwise a subgroup of $S_m$
surjects onto $U_2$, and taking the preimage of its bottom yields a
subgroup surjecting onto $A_n^n$, contrary to Lemma 1(2).
Consequently that kernel projects onto at least the bottom of $U_2$.
The intersection of any finite number of these kernels still does,
by commutators. Infinite lists give the same conclusion by compactness
or finite dependence of algebraic expressions.

The resulting normal image in $U_j$ contains the product of the
$U_{j-1}$ below the first level. To check this, project successively
to greater heights. If the preceding projection contains the claimed
product through that height, every parent at the next height can
be moved. Double commutation as in §6 supplies each full bottom
alternating factor. There are no signs left in $U_j$. This proves
the induction. Thus a whole parallel round leaves the indicated
subgroups available independently, whatever the new coefficients
will be.

After fewer than $h$ such rounds every leaf still has a moving
ancestor. This proves the unrestricted lower bound starting with
$W_h$. Starting instead just **after** the menu, §6 still supplies
$U_h$, proving $h+1$ including that first round. The drawing in
§§1 and 6 attains it. The argument also gives the sharp extension
to a round of degree $<n^k$: it cannot lose $k$ levels at once.
Use $U_k$ in place of $U_2$ and its unique minimal normal group
$A_n^{\,n^{k-1}}$, with Lemma 1(2). The latter is contained in
every nontrivial normal subgroup by the same commutator argument,
since any nonidentity action above it moves a bottom parent.
At degree $n^k$ one can take all $k$ levels at once as an abstract
algebraic adjunction per leaf. Such an adjunction is not an
additional PowerPoint primitive.

## 8. Recovering the construction from coefficients [proof-review]

**Relevance gate.** Can the coefficients themselves reveal the dials
when the change of variable and the chain are withheld? For a single
crossing the potential failure is a second pole over the algebraic
closure. If two poles survive, the gcd below need not supply one by
arithmetic. For composition the potential failure is an unaccounted
change of variable between layers. These are tests of acquisition
from an input polynomial. They use no root of that polynomial.

### 8.1 A unique pole

**Theorem C.** Let $q\ge1$ and $n\ge2q+15$. Suppose a binary form of
degree $n$ in characteristic zero is projectively equivalent, up to
scalar, to the homogenization of $T_n(x)+R(x)$ with $\deg R\le q$.
Then the pole of such a coordinate is unique over the algebraic
closure. Arithmetic in the coefficient field suffices to recover
the pole, the center and the squared scale. When the scale is real,
one positive square root gives the normalized residual polynomial.
In particular one can test for $R=aT_q+b$ and draw all roots when
$|a|+|b|<1$. For this last assertion use a real coefficient field
inside $P$ and a polynomial of full affine degree.

*Proof.* In one such coordinate write $f(x)=T_n(x)+R(x)$.
A different pole $s$ would be finite with $f(s)\ne0$.
Set $h=x-s$ and $Y=1/h$. The polynomial $Y^n f(s+1/Y)$
would become a scalar times $T_n$ plus a degree-$q$ tail after
an affine change. Thus an operator
$$
 ((Y-w)^2-\rho)\partial_Y^2+(Y-w)\partial_Y-n^2,\qquad \rho\ne0
$$
would take it to degree $\le q$, by the Chebyshev differential
equation. Multiplying by $h^n$ and dividing by $h$ gives
$$
 Lf=hQ f''-\big(2(n-1)Q+1-wh\big) f'
       +\big(n(n-1)(Q-1)/h-nw\big) f ,
 \qquad Q=(1-wh)^2-\rho h^2 .
$$
In particular $\operatorname{ord}_s Lf\ge n-q-1$.

Put $x=(v+v^{-1})/2$ and $V=v-v^{-1}$. Consider
$H=V(1-x^2)Lf$. Eliminating $T_n''$ gives the coefficient of
$T_n'$ in $(1-x^2)LT_n$ as
$$
       hQx-\big(2(n-1)Q+1-wh\big)(1-x^2).
$$
It is nonzero at $s$ if $s\ne\pm1$, and at $s=\pm1$ its linear
coefficient in $h$ is $(4n-1)s\ne0$. Its degree is at most four,
and the coefficient of $T_n$ has degree at most three.
Using $VT_n'=n(v^n-v^{-n})$ gives
$$
        H=v^n A(v)+v^{-n}B(v)+C(v),
$$
with Laurent supports of $A,B$ in $[-4,4]$, of $C$ in
$[-q-4,q+4]$. Both outside terms are nonzero. They are
interchanged up to sign by inversion, and the displayed nonzero
coefficient of $T_n'$ prevents both from vanishing. The three
shifted support intervals are disjoint.

Take the Wronskian of the nonzero summands using $v\partial_v$.
It is nonzero since the top Laurent exponents are distinct and
their leading determinant is Vandermonde. If $C\ne0$ its support
is in $[-q-12,q+12]$. At a point above $s$ replace one column by
$H$. For $s\ne\pm1$ this forces order at least $n-q-3$ at **each**
of two distinct points. At $s=\pm1$ the single point has order
at least $2(n-q-1)+3-2$ because of the prefactor and ramification.
In both cases the Wronskian also has order at least one at each
endpoint not already counted, since $C=V(1-x^2)LR$ vanishes
there to order at least three. This exceeds the available
$2(q+12)$ zeros in $\mathbb G_m$ for $n\ge2q+15$. If $C=0$
use the two-column determinant instead. Its width is at most
16 and only one derivative is lost. This also contradicts the
orders just obtained.

**Algorithm.** Test the original pole at infinity by centering
as in §1. For a finite pole work symbolically with
$G_s(Y)=Y^n F(s+1/Y)$. Divide by $F(s)$, center and compute
$D=-n/(4c_{n-2})$. Compare all coefficients above degree $q$
with the monic scaled $T_n$. Take the gcd of the numerators of
the discrepancies, discarding all factors supported on $F(s)=0$
or on zero or undefined scale. This uses repeated gcd and exact
division. Every surviving root is a true pole over the algebraic
closure, since there one may take $\sqrt D$. By uniqueness the
squarefree part is linear if a pole exists. All discrepancies
cannot vanish identically on a nonempty open set. If the scale
formula is identically undefined there are no finite candidates.
The normalized tail is obtained by substituting back. The inverse
change maps the $n$ normalized roots to the required roots,
with no lost point at infinity for an input of full degree.
This proves the theorem. $\square$

For the first layer of §1 take $q=1$. This recovers even an
unknown fractional-linear change for $n\ge17$. In smaller degrees
the calculation remains a sufficient test whenever its gcd gives
a pole by an available operation. The direct formulas of §1 work
throughout. The shape assumption is essential. A successful
normalization does not follow just from total reality.

### 8.2 Recovering the successive inputs

An expanded composition as in §6 need not come with its factors.
For a monic polynomial $H$ of degree $kd$ try a monic right
factor $g$ of degree $d$ with zero constant term. These two
normalizations cost only an affine change of the intermediate
value. If $H=f\circ g$, then at infinity
$$
           H^{1/k}=g+\text{constant}+O(1/g)
$$
on the formal branch with leading coefficient one. Thus the
positive powers of the formal expansion give the **only**
candidate. Compute them successively by matching coefficients
of $g^k$, dividing by $k$. Subtract successive multiples of
$g^j$ from $H$ in decreasing $j$ and reject if any remainder
is left. This recovers $f$ and verifies the identity. Iterate
with $d=n$ for the indicated families or try divisors for
unknown degrees.

Solve the last remaining outer equation first. For each recovered
value $r$ feed the coefficients of $g(X)-r$ into §1, repeating
toward the leaves. In (5) the affine renormalizations at the joins
give exactly affine input or output changes of the same crossing,
so the tests succeed. A negative input scale only changes the
sign convention by $T_n(-x)=(-1)^nT_n(x)$. The construction can
also accommodate different degrees at different levels when the
tests pass. The group and depth assertions above use a common $n$.
A hidden affine change on the leaf coordinate is harmless here.
The single-crossing pole theorem does not assert that an arbitrary
Möbius change of the **whole composite** is recovered this way.

### 8.3 A hidden change of coordinate on the whole tree

**Theorem D [proof-review].** Suppose $H$ has degree $N=n^h$,
$n\ge9$, $h\ge2$, with the full tree group on its roots. Suppose
the construction in §6 has been disguised by an arbitrary
fractional-linear change of the **final** coordinate over the
coefficient field, with all roots finite. Then one can recover the
pole and the factor chain by arithmetic alone. There is no need to
factor the input in a number field or draw any leaf first.

**Test.** A new pole might permit a different grouping of the leaves.
We bound the number of such poles by the differential equation of a
fractional power and compare this with the minimum number of conjugate
groupings. The test fails if the differential polynomial vanishes
identically or if the second grouping can be Galois invariant.

Set $k=N/n$. Test infinity directly by §8.2. At a finite candidate
$s$ with $H(s)\ne0$ the polynomial $Y^N H(s+1/Y)$ must have a
degree-$n$ polynomial right factor. In the expansion of its formal
$k$-th root, the powers $Y^{-1},\ldots,Y^{-(n-1)}$ must all be
absent by §8.2. Equivalently derivatives of $H^{1/k}$ of orders
$n+1,\ldots,2n-1$ vanish at $s$. This is an arithmetic test. Set
$$
 B_0=1,\qquad B_{j+1}=H B_j'+(1/k-j)H'B_j .
$$
Then $(H^{1/k})^{(j)}=H^{1/k-j}B_j$. No choice of a branch enters
the test. $B_{n+1}$ is nonzero even at every root of $H$ by the
recurrence and squarefreeness. Its degree is at most $(n+1)(N-1)$,
and every finite candidate has multiplicity at least $n-1$.
Thus there are at most $1+(n+1)(N-1)/(n-1)$ candidates including
infinity.

Here is why those passing **actual decomposition** are unique.
Each gives a partition into $k$ blocks of $n$ leaves. For any fixed
partition, take the pencil spanned by the two binary forms vanishing
on two distinct blocks, each the product of the corresponding
linear factors. In the true polynomial coordinate for this partition
these are proportional to $g-c_1,g-c_2$ where $g$ is the right factor.
Their pencil contains the pure $n$-th power of the linear form of
the pole. Two distinct such powers imply that $g$ in this coordinate
is a constant plus a scalar times an $n$-th power of a linear
polynomial. This observation already proves uniqueness for the
original partition, since (5) has a nonzero coefficient of degree
$n-2$ after centering. For any other partition we need only that
each pole gives at most one partition, by §8.2.

Suppose a different partition occurs. Let $b$ be the number of
original sibling sets split among different new blocks. Then $b\ge2$
and the set of those sibling sets has at least $k/b$ translates
by transitivity. For a fixed such set consider the independent
$S_n$ actions inside its members. Call a split discrete if it consists of singletons. If a member splits into singletons,
permuting that member alone gives $n!$ different partitions. Every
singleton is distinguished by the unchanged other leaves in its
new block.

Each nondiscrete split member has a nontrivial partition into parts,
neither discrete nor indiscrete. Its stabilizer in $S_n$ has index
at least $n$ since even $A_n$ is doubly transitive and has no
nontrivial action of degree below $n$. Thus the independent actions
give at least $n^{b-a}$ choices if there are $a$ discrete members. In the
singleton case the bound $n!$ alone would not suffice for arbitrarily
large $b$. Use the graph on discrete members,
joining those sharing a new block. Its maximum degree is at most
$n(n-1)$. If there are $a$ discrete members, greedily choose at least
$a/(n(n-1)+1)$ pairwise nonadjacent ones. Permuting only these
gives $(n!)^{\lceil a/(n(n-1)+1)\rceil}$ choices, since the other
leaves distinguish all their attachments. For $a\ge b/2$ this
gives at least $b\,n!/(2(n(n-1)+1))$ choices, using $c^r\ge cr$
for integers $c\ge2,r\ge1$. For $a<b/2$ the nondiscrete members
give $n^{b-a}$ choices, which for $b=2$ is $n^2$, and for $b\ge3$
is at least $bn^2/3$ (increase $b$ by two at a time). Thus in all
cases the orbit exceeds $1+(n+1)(N-1)/(n-1)$ since $N=kn$ and
$n\ge9$. Every Galois conjugate of a successful decomposition
still succeeds. This contradicts the candidate count.

For the algorithm discard low multiplicities from $B_{n+1}$ by
gcds with derivatives, then take the squarefree part. Work modulo
this candidate polynomial. Carry out §8.2 on the monic reciprocal
polynomial there, taking the gcd of the candidate polynomial with
each coefficient of the final remainder. The only denominator
besides constants is a power of $H(s)$, already a unit. This
keeps precisely the finite decompositions over the algebraic
closure. Uniqueness makes the surviving polynomial linear when
the true pole is finite. In the restored variable the remaining
coordinate change is affine. Use §§8.2 and 1, undoing the
reciprocal change at the end. $\square$

## 9. Verification and use

* [WALL_dependent_crossings.py](scripts/WALL_dependent_crossings.py)
  [exact] uses only Python's standard library. With no arguments
  it checks the interpolation data, local identities, supports,
  scale recovery and composition. It also tests the pole-width
  arithmetic, small group orders and sign vectors. Use
  `python WALL_dependent_crossings.py --degree 17 --t 1/4`
  from the scripts directory to print the rational polynomial
  and the dials. The default exponent is $2n+1$.
* [WALL_dependent_crossings.gp](scripts/WALL_dependent_crossings.gp)
  [exact] independently builds the equations by CRT idempotents.
  At $t=1/4$ it checks $D$ nonsquare, irreducibility at the top
  and Sturm counts for both the parent and the composite with
  $g=8T_n+X+1$. The cases exercise the three different profiles
  (3) and (4). These are checks of the construction and group
  argument, not new degree frontiers.

| $n$ | nonzero powers in (2) | real leaves | primes for top $n,n-1,2$ | local $n,n-1$ | pure bottom swap |
|---|---|---:|---|---|---|
| 9 | 0, 1, 3, 5, 7, 9 | 81 | 13, 149, 29 | 109, 83 | 1223 |
| 10 | 0, 1, 2, 4, 6, 8, 10 | 100 | 47, 41, 37 | 17, 73 | 2789 |
| 12 | 0, 1, 2, 4, 6, 8, 10, 12 | 144 | 131, 13, 59 | 59, 3 | 2593 |

The prime tests retain degree and squarefreeness. By the Frobenius
factorization rule the top witnesses give the three generators
used in §2, up to conjugation and taking an odd power for the
transposition. For a fixed parent modulo a good prime, the
factor degrees of $g(X)$ minus that parent give the action of
a parent stabilizer on the children. The two primes need not
mark the same parent since they can be transported by top
transitivity. The local action is doubly transitive. The last
prime has exactly one degree-two factor of the composite and
all other degrees odd. Raising Frobenius to their least common
multiple gives a single transposition, which must be within one
sibling set. Local double transitivity and parent transitivity
give every bottom transposition. This certifies $W_2$ at these
inputs [proof-review] without using a numerical Galois heuristic.
It does not certify that these inputs avoid any particular
menu's exceptional set.

* [WALL_recover_crossing.gp](scripts/WALL_recover_crossing.gp)
  [exact] implements `crossing(f,q)` and `splitright(H,d)`
  in PARI/GP on rational polynomials in $x$. The comments specify
  the return values, with `[]` for an unsuccessful test. It
  checks pole recovery for $(n,q)=(17,1),(19,2),(22,3)$,
  two-stage recovery after expansion and rejection after
  perturbation. The function `untwist(H,d)` takes a polynomial and
  the expected right degree. On a degree-81 example in the coordinate
  $2+1/(x-3)$ it recovers the pole 3, verifies both factors by
  recomposition and recovers the outer dials. Adding one to the
  disguised polynomial fails the test. This checks recovery and
  does not require a group assertion for the example. Run the GP
  files with `gp -f -q -s 128M filename.gp`.
  The tests are finite and the proofs have no independent sign-off.

## 10. Scope and the remaining construction problem

The input to (1) is the original polynomial in its normalized
coordinates. It has degree $n$ over the ground field even though
the crossing uses a quadratic extension. The independent equations
in the theorem can have coefficients of arbitrarily high rational
complexity in the input. The conclusion is about a fixed menu on
a family, with a finite exceptional set for **that menu**. At a
single rational input one can name its specialized coefficients as
constants. The theorem gives no absolute lower bound of two for
an individual algebraic number with arbitrary constants.

The old [inverse trees](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/inverse-trees.md)
gave fixed explicit towers and counted successive individual
adjunctions. The present bounds count whole simultaneous batches,
include a primitive first layer, and use cofinite families with
a prescribed finite height. They do not produce one rational input
working simultaneously at every height.

The scaled-Chebyshev test in §1 does not cover arbitrary polynomials.
For instance even after centering, the coefficient of $X^{n-3}$
must vanish. A general change of generator over a previously
reached field could satisfy the test without this restriction on
the original input. The first menu proof does not exclude higher
frequencies beyond its bounds, unrestricted offsets, general
algebraic covers with high ramification, or constructions adjusted
separately at each input. It also does not assert anything about
the adequacy of $M$ or $M_8$. The full real-closedness question
remains open.
