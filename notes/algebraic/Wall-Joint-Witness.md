# Joint variation of a generator and a square witness

2026-12-21 · Codex (GPT-6) · Front 4 · Full $P$ route · [proof-review]

**Decision.** A general rational formula for the generator in
[Reciprocal Lift §4](Wall-Reciprocal-Lift.md) cannot give (8) with
the proposed smaller helper over the generic coefficients for $n\ge15$.
This holds at *arbitrary* substitution degree and with an arbitrary
algebraic choice of the helper and projective witness of joint degree
$<n$. Even a fixed finite list of algebraic rules giving finitely
many candidate preparations over the input field succeeds only on
a thin set. The missed inputs include totally real $S_n$
polynomials in every real open box of distinct roots. See §4.

This does **not** decide existence for each number field. A search
of unbounded length for exceptional rational choices of the generator
and helper together escapes the argument. No missing root is acquired.

## 0. Mechanism and relevance gate

Try to choose $u$ in the presented algebra by rational operations on
the input, allowing arbitrary dependence on every coefficient. Put
$s=(u-u^{-1})/2$ and $y=s^2$, with $y$ primitive. In addition to
$y$ and $y+1$, try to make $y+t$ a square up to a scalar over a
single smaller helper field. With the positive conjugates, orbit
and degree conditions of [Reciprocal Lift](Wall-Reciprocal-Lift.md),
this gives all the forms for [Nearby Poles 1](Wall-Nearby-Poles.md).
Allow the helper and the generator to vary together, as requested by
[the prior audit §4](Audit-Reciprocal-Lift-4.md). Do not impose
the special norm matching (10).

The test is whether the conjugate witnesses can cancel in traces
of regular differentials. If some necessary differentials have
poles, or their evaluations fail to separate the helper sheets, the
joint construction survives this test. If they are regular and
separate, the degree required grows exponentially in the number
of independent generator values. That would exclude a whole class
of constructions for PLAN §0.3, including generators too complicated
for the bounded-substitution argument in
[Offset Gonality §§5–6](Wall-Offset-Gonality.md).
The test and the boundary check below are proofs. No field census
or numerical experiment enters them.

## 1. The degree bound [proof-review]

Work over $B=\mathbb C(x_1,\ldots,x_m)$. Let $y_1,\ldots,y_n$ be
distinct elements of $B$, different from $0,-1$. Suppose
$y_i(y_i+1)=b_i^2$ with $b_i\in B$. This holds with
$b_i=s_i(u_i+u_i^{-1})/2$ in the proposed construction. Put
$$
 r=\operatorname{trdeg}_{\mathbb C}\mathbb C(y_1,\ldots,y_n).
$$
Let $E/B$ be a finite extension with $t\in E$, $t\ne0,1$,
every $y_i+t\ne0$, and
$$
              v_i^2=c(y_i+t),\qquad c,v_i\in E^\times .       \tag{1}
$$
Only a projective witness is required. One can normalize $v_1=1$.

**Theorem 1.** For $r\ge5$ one has
$$
                        [E:B]\ \ge\ 2^{r-4}.                 \tag{2}
$$
For constant $t$ the bound is $2^{r-1}$. For nonconstant $t$
one has the more precise bound $2^{l-3}$ whenever
$dt,dy_{i_1},\ldots,dy_{i_l}$ are independent and $l\ge4$.
Thus, for a fixed number field input, a rationally parametrized
family of successful joint choices with helper degree $\le k$
can move the generator values in at most $4+\lfloor\log_2 k\rfloor$
independent parameters. Here the generator is rational in the
parameters and the joint witness is algebraic over their function field.
One splits the fixed input among the constants before applying (2).
The bound concerns the dimension of the generator image. It does
not preclude a one-parameter family.

## 2. Which traces must vanish [proof-review]

Choose $w_i^2=y_i+t$ in a common extension by setting
$w_i=v_i/\sqrt c$. For an even subset $S$ of size $2a$, the
product $w_S=\prod_{i\in S}w_i$ belongs to $E$, with no choice of
common sign. For $a\ge2$ and $0\le h\le a-2$ use
$$
  \omega_{S,h}= t^h\,dt\ \wedge
              \bigwedge_{i\in S}\frac{dy_i}{b_iw_i},          \tag{3}
$$
in increasing index order. The whole expression is defined over $E$.
We claim
$$
                       \operatorname{Tr}_{E/B}\omega_{S,h}=0. \tag{4}
$$

Here are valuation details, including collisions of branch values.
Work in a finite normal extension containing all the radicals
(including $\sqrt t$) and conjugates needed for the trace.
Use the normalization of $\mathbb P^m$ in this field, smooth at
every codimension-one point. Above any prime divisor of
$\mathbb P^m$ use a uniformizer $\pi$ and lifts of a separating
transcendence basis of the residue field. Use $d\pi/\pi$ and the
other ordinary differentials as a basis. In this basis $dg$ has
order at least $\operatorname{ord}(g)$ for nonzero $g$, by writing it
as a power of $\pi$ times a unit. A wedge of positive order in
this basis is regular in the ordinary basis, since $d\pi/\pi$
can occur only once.

For $t$ finite, modulo $dt$ each factor in the wedge can be
estimated as
$$
              \frac{dy}{\sqrt{y(y+1)(y+t)}}.
$$
At a pole of $y$ the lower bound on its order is
$-\operatorname{ord}(y)/2>0$. For integral $y$ at most two of
$y,y+1,y+t$ can have positive order. Use the differential of the
one of greatest order as numerator, which is legitimate modulo
$dt$. Its order is at least half the sum of the three orders.
Thus each factor has nonnegative order. If $t$ specializes to
$0$ or $1$, $dt$ itself has positive order. Otherwise at most
one denominator factor vanishes for each $y$, giving strict
positivity whenever one vanishes. When all are units and no
$y$ has a pole, the expression is already ordinary regular.

At a pole of $t$ put $T=1/t$ and $Y=y/t$. Modulo $dt$ the same
factor is, up to a sign,
$$
            t^{-1/2}\frac{dY}{\sqrt{Y(Y+T)(Y+1)}} .
$$
The finite calculation applies at $T=0$. The $2a$ factors together
with $t^hdt$ therefore have order at least
$(a-h-1)\operatorname{ord}(T)>0$. This is the reason for the precise
range of $h$ in (3).

Every conjugate is regular upstairs, so their sum is regular there.
Regularity of a rational differential descends at a divisor in
characteristic zero. Indeed a base uniformizer pulls back to a unit
times $\pi^e$ and the residue extension is separable. The change of
logarithmic bases is invertible over the valuation ring, with normal
coefficient $e$ on the residue field. Ordinary regularity in that
basis means integral coefficients with zero logarithmic residue.
Both conditions descend, including for wedges. Thus the trace has
no pole on $\mathbb P^m$. Projective space has no global regular forms
of positive degree, proving (4).

**Constant helper.** If $t$ is constant and $S$ is any nonempty even
subset of independent $y_i$, $w_S$ cannot belong to $B$. Otherwise
$\bigwedge_{i\in S}dy_i/(b_iw_i)$, with the individual factors
interpreted as in (3), is a nonzero rational differential on
$\mathbb P^m$. The same finite estimate proves regularity without
$dt$, since $0,-1,-t$ are distinct constants. This is impossible.
Renumber the independent rows first. The $r-1$ ratios
$(y_i+t)/(y_1+t)$, $2\le i\le r$, therefore have independent square
classes over $B$. Their square roots are all in $E$ by (1), proving
the constant bound.

## 3. Separating the conjugates [proof-review]

Suppose $dt\ne0$. In characteristic zero the span of the $dy_i$
has dimension $r$. Choose a set $I$ of $l\ge r-1$ indices such
that $dt$ and the $dy_i$ for $i\in I$ are independent. The proof
works for any such set of size $l\ge4$. Choose a $\mathbb C$-derivation
$\partial$ of $B$, extended uniquely to the normal field, killing all
$y_i$ for $i\in I$ but with $\partial t\ne0$. To do so take the
basis of the annihilator over $B$. At least one basis element pairs
nontrivially with $dt$ after extension of scalars.

Use (4) for $S\subseteq I$. The wedge of $dy_i/b_i$ can be taken
outside the trace. Contract with $\partial$ and use independence of
these base differentials. With $\sigma$ ranging over the $B$-embeddings
of $E$, this gives
$$
       \sum_\sigma \sigma(\partial t)\,
                    \sigma(t^h/w_S)=0.                      \tag{5}
$$
Put $J=B(t,v_i/v_{i_0}: i\in I)$ for a fixed $i_0\in I$.
Each summand depends only on the restriction to $J$. Indeed $w_S$
is a product of ratios times $(y_{i_0}+t)^a$, and $\partial t$
belongs to $B(t)$ by implicit differentiation. We may sum over
embeddings of $J$ after dividing by $[E:J]$. This prevents artificial
cancellation on coincident projections. Every $\sigma(\partial t)$
is nonzero.

Over $\overline B$ consider the curve
$$
 C=\{[W_i]_{i\in I}:(W_i^2)\in\langle (1)_i,(y_i)_i\rangle\}
                                      \subset\mathbb P^{l-1}.
$$
It is a smooth connected complete intersection of $l-2$ quadrics.
At most one coordinate vanishes at any point, and the relations among the
squares have no nonzero row supported on that single coordinate,
giving the Jacobian rank. The generic ratios of the linear factors
on the parameter line are independent modulo squares by their
distinct zeros, giving connectedness. Its canonical bundle is
$\mathcal O_C(l-4)$ by adjunction.

Each embedding of $J$ gives a distinct point on $C$ represented by
$\sigma(w_i)$, extending $\sigma$ as necessary. The ratios determine
$t$ by any two distinct slots. At these representatives the columns
in (5), after multiplying the row for $\sigma$ by
$\prod_{i\in I}\sigma(w_i)$, are
$$
           \sigma\left(t^h\prod_{i\in I\setminus S} w_i\right),
          \qquad |S|=2a\ge4,\quad 0\le h\le a-2.             \tag{6}
$$
They span the evaluations of **all** canonical sections. Indeed
degree $l-4$ monomials restrict surjectively by the Koszul
resolution of the complete intersection. Removing all pairs of
equal factors from a monomial leaves some squarefree support $A$.
Then $S=I\setminus A$ has size $2a\ge4$ and the removed $a-2$
squares give a polynomial in $t$ of degree at most $a-2$. This is
exactly covered by (6). All row rescalings are nonzero.

The gonality is at least $2^{l-3}$. As in
[Offset Gonality §6.2](Wall-Offset-Gonality.md), flipping one sign
has $2^{l-2}$ fixed points. A map to the line of degree $d$ that
changes under this flip agrees with its translate on a divisor of
degree $2d$, containing the fixed points. A map invariant under
every flip factors through the quotient of degree $2^{l-1}$.

If $[J:B]<2^{l-3}$, the sum $D$ of the distinct points has
$h^0(D)=1$, since a second section would give a pencil of degree
at most $\deg D$. Riemann–Roch gives
$h^0(K_C)-h^0(K_C-D)=\deg D$. Hence the evaluation rows are
independent. This contradicts (5) after the nonzero row scalings.
Thus $[E:B]\ge[J:B]\ge2^{l-3}$, proving Theorem 1.

**Boundary check.** The exponent $r-4$ cannot be raised for the
split rank statement. Take exactly $r$ independent variables $u_i$,
with $s_i=(u_i-u_i^{-1})/2$, $y_i=s_i^2$. On the first four
slots intersect the degree-four curve with $\sum W_i=0$ as in
[Offset Gonality §6.2](Wall-Offset-Gonality.md). The three
balanced sign points over infinity are simple since
$\sum\epsilon_i y_i\ne0$. The residual rational point has finite
parameter. It cannot be over $0,1$ or any $-y_i$ among the first
four, since no signed sum of the remaining square roots vanishes
identically there, by varying a single independent slot. The other
slots are independent of the first four. Extend the projective
witness by at most $r-4$ square roots. This attains (2) over ordered
slots, without giving a recipe over the unknown input roots.

## 4. Consequences for the actual proposal [proof-review]

### Generic coefficients

Take independent ordered roots $x_1,\ldots,x_n$ and let
$B=\mathbb C(x_1,\ldots,x_n)$. Let $u$ be any element of the
presented algebra of the generic polynomial over the symmetric
field $B^{S_n}$. In particular its power-basis coefficients may be
arbitrary rational functions of **all** input coefficients.
Suppose $y=s^2$ generates. Its evaluations $y_i$ are distinct and
equivariant under the full permutation group. Then
$$
                         r\ge\lfloor n/2\rfloor.              \tag{7}
$$
Here is a direct verification of the disjoint transposition bound
(cf. [Buhler–Reichstein, §6.3](https://www.maths.ed.ac.uk/cheltsov/ed/pdf/BUHLER97.pdf#page=18)).
Write $z_j=x_{2j-1}-x_{2j}$, keeping pair sums and any unpaired
root in the coefficient field. Take the lexicographically least
exponent vector in the $z_j$ for a polynomial, extended by subtraction
to rational functions. For $d_j=y_{2j-1}-y_{2j}$ this vector is
the $j$th unit vector modulo two. In fact the leading coefficient
is unchanged by a sign flip of $z_i$ apart from the parity of its
$i$th exponent, and $d_j$ changes sign exactly for $i=j$. These
vectors are independent over $\mathbb Q$, so distinct monomials in
the $d_j$ have distinct values. No polynomial relation can cancel
its unique least term. This proves (7).

A known strengthening gives $r\ge\lceil n/2\rceil$ for $n\ge7$.
Indeed the map from the permutation representation to the closure
of the $y$-tuples is equivariant, dominant onto that closure and
generically free there by distinctness. Thus $r$ bounds the essential
dimension of $S_n$ from above. Apply the characteristic-zero lower
bound of Duncan and Buhler–Reichstein as stated in
[Edens–Reichstein, introduction and §2](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.5802/crmath.577/).
Equivalently, the coefficients of the polynomial of $y$ are a
Tschirnhaus reduction and have transcendence degree $r$.

**Corollary 2.** Over the generic coefficient field, for $n\ge15$
no such rational choice of $u$ admits even one further shift
$t\ne0,1$ with a nonvanishing projective witness in the presented
algebra over an extension of degree $<n$. Indeed after ordering
the input roots, take any component of the extension. Its degree
is at most the original degree. Theorem 1 requires
$$
                       2^{\lceil n/2\rceil-4}.
$$
This is $16$ at $n=15,16$ and doubles every two degrees.
Even the elementary (7) excludes the specific helper sizes
$n-4$ (odd) and $n-3$ (even) throughout $n\ge16$.

### Number field inputs

**Corollary 3.** Fix $n\ge15$ and a real number field $F$.
Allow a finite list of algebraic correspondences over $F$ from
monic input coefficients to candidates $(u,G)$ over $F$, each
generically finite over input space. Here $G$ is the monic polynomial
of the helper, with $1\le \deg G<n$. It is harmless to use $-t$
instead of $t$ as its variable. Only candidates defined over $F$
count. Each can be tested for a projective witness by unrestricted
factorization. The set of $F$-inputs for which any candidate gives
a primitive $y$ and satisfies (9) of Reciprocal Lift, with irreducible
helper, $t\ne0,1$ and $y+t$ a unit, is thin. In particular such
lists cannot force (8) for every totally real $S_n$ input with
the group hypotheses of Theorem 4. The same thinness holds on
**rational inputs** even allowing any fixed finite stock of algebraic
constants and candidate outputs in the number field they generate.

*Proof.* Use the open conditions of separability, units, primitivity
and distinctness, discarding exceptional input loci of lower dimension
where necessary. Over a candidate adjoin the data of a projective
witness over the helper algebra, by coefficient comparison modulo
the input and helper. More explicitly, on each of finitely many
charts normalize one chosen coefficient in the input power basis to
$1$, include the nonzero scalar and express all remaining coefficients
in the helper power basis over $F$. For an actual helper field such
a chart always exists. Require the scalar to be a unit in the helper
algebra. Over algebraically closed constants each of its factors
offers just finitely many projective sign choices, by the unit
condition. Hence adjoining these data preserves generic finiteness.

A dominant component of degree one would give the candidate and
normalized witness rationally over the generic coefficients. Even
if the helper algebra split after passing to complex ordered roots,
projection to one field factor gives (1) in degree $<n$. This
contradicts Corollary 2. Thus all remaining dominant components
have degree at least two. Their rational images, together with the
proper exceptional loci, form a thin set. One can discard components
with enlarged constant field on the normal open, since they have
no $F$-points there. By
[Hilbert irreducibility and approximation, Serre §§3.3, 3.5](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=45)
one can simultaneously avoid this set and retain $S_n$ in any
real open box of distinct real roots, using the generic splitting
cover. For (8) use the descent to (9) in
[Reciprocal Lift §4](Wall-Reciprocal-Lift.md).

For the last assertion keep the input coordinates rational and
expand every other unknown in a fixed $\mathbb Q$-basis of $F$.
Equate coefficients in this basis, writing any required inverses
as extra unknowns with their defining identities. This gives a
system over $\mathbb Q$. Over $\mathbb C$ it is the product of
the systems for the embeddings of $F$ **over the same input**,
so still generically finite. A degree-one component would yield
rational functions on the input for each factor, again impossible
by Corollary 2. Apply the same thin-set argument over $\mathbb Q$.
One may also retain the full input group over $F$ by adjoining
the normal closure of $F$ as constants in the generic splitting
cover before specialization. $\square$

This includes any fixed finite collection of rational choices of
$u,R(0),H$ for (10), as well as rules in which finitely many
candidate outputs are selected by algebraic equations and tested
for rationality. There is **no** bound on the degrees of those
equations. The rationality of the *output* $(u,G)$ over $F$ is
essential for this application of thinness. A thin set can be
Zariski dense. The proof does not cover an infinite list chosen
separately for each input, a positive-dimensional search for
rational points, or a generator prepared over a varying extension
of $F$ inside $P$. Even with a fixed rational rule for $u$,
finiteness of the successful helpers on each arithmetic fibre in
[the prior audit](Audit-Reciprocal-Lift-4.md) does not make the
family of candidates generically finite as an algebraic variety.

## 5. Where the existence attempt stops [proof-review]

For a fixed input the generator can vary over a rational parameter
space of dimension $n$. If the helper point over a degree-$k$
extension were supplied on an open set of that space by an algebraic
rule of joint degree $\le k$, the independent slots would give
$r=n$ and require $k\ge2^{n-4}$ by Theorem 1. For $n\ge9$ the
proposed $k$ is smaller. Restricting to special rational families
can defeat that first argument. The disjoint transpositions in §4
explain why even such restrictions cannot be selected by one
rational coefficient formula across general inputs in large degree.

An arithmetic existence proof would still suffice. The step that fails
in applying the trace proof directly to such a proof is the choice of
independent $dy_i$. At an isolated algebraic choice all of them vanish.
No assertion about real closedness of $P$, $M_8$ or $M$ follows.
