# Recovering offset curves when only square ratios are available

2026-12-28–29 UTC · Codex · Fronts 4–5 · full $P$

**Outcome [proof-review].** From coefficients alone one can
recover a homogeneous offset presentation of a general member
of the factor loci in §6. This supplies one nontrivial square
class in unbounded degrees with full symmetric group. §7 gives
a separate [exact] input-to-crossing replay. The general
real-closedness question stays open.

## 0. Uniform test

Start with a dense monic polynomial. Can the coefficients recover a
growing collection of positive definite quadratics in **one nontrivial
square class** at the unknown root, and a dependence using far fewer
than the $n+1$ terms of [Length bound §6](../generalization/ALGEBRAIC-LENGTH-BOUND.md)?
Try the signed vertical line cut of ellipses with no constant or
polynomial term. Simultaneous sign reversal gives just one condition.
Require all of the following for unbounded $k$.

* Recover the quadratics and the projective squared weights from the
  polynomial. Reconstruct their directions from rank-two quadratic
  relations among coefficient variations. More low-rank relations
  could leave unresolved choices.
* Produce an open set of totally real inputs by perturbing a common
  zero at the origin. Require the full symmetric group and check for
  a square in the splitting field. If the sign disappears there,
  the example might already have individual square witnesses after
  taking the ordinary normal closure.
* Acquire all real roots once the recovered centres are available.
  To get arbitrary depth without a large helper, require rational
  centres or use the construction recursively on the centre polynomial.
  Isolate the crossing and read back the slope even if the crossing
  point was known.

Time box one hour of compute to check the reconstruction, including
the small ranks below the range of the general proof, a failure
control and a full real crossing. No search over input fields.
The positive target is a polynomial-only construction on a class
of inputs, with the supply of settings accounted for.

## 1. The equations

Write $r_i=X-p_i$, $Q_i=r_i^2+b_i$, $w_i^2=Q_i$, $z_i=w_i^{-3}$,
$l_i=a_i r_i Q_i$ and
\[
       H=\sum_i a_i r_i/w_i=\sum_i l_i z_i .
\]
Use $k$ pairwise coprime quadratics and $a_i b_i\ne0$. The candidate
polynomial is the monic normalization of
\[
       \prod_{\epsilon_1=1,\ \epsilon_i=\pm1}
              \left(\sum_i \epsilon_i a_i r_i/w_i\right)
                   \prod_i Q_i^{2^{k-2}}.                     \tag{1}
\]
It has degree $N=k2^{k-1}$ if all signed sums of weights are nonzero.
Require simple roots away from the $r_i Q_i$. At a root choose the
signs killing $H$ up to simultaneous reversal.

**Rank tests.** For $k=6,\ldots,10$ test the two spans
\[
 \langle X^d z_i:0\le d\le6\rangle,\qquad
 \langle X^d z_i z_j:0\le d\le6,\ i\le j\rangle                 \tag{2}
\]
on the roots of (1). Expected ranks $7k-4$ and
$7\binom k2+2k+1$. For the second, the only expected relations
are the $k-1$ diagonal differences and $H$ times each $X^d z_i$
through $d=3$. Failure would restrict the small-$k$ statement.
For $k\ge11$ try dividing a relation by $H$ on the full radical
cover. At the poles the quotient should have sign characters on
at most five indices, so multiplication by $H$ should eliminate
all characters above singletons by incidence on subsets.

## 2. Result and crossing [proof-review]

**Theorem.** Let $k\ge6$, $N=k2^{k-1}$, and let $Y_k$ be the
Zariski closure of the monic coefficient vectors in (1). Then

1. $\dim Y_k=3k-1$. On a dense open of $Y_k$ the coefficients
   recover the unordered triples $(p_i,b_i,A_i)$ rationally,
   where $A_i=a_i^2/\sum_j a_j^2$. More precisely, they give
   the monic centre polynomial of degree $k$ and two polynomials
   of degree below $k$ evaluating to $b_i,A_i$ at its roots.
2. For coefficients in $F\subseteq P$, suppose the recovered
   centres are real and available in $P$, and $b_i,A_i>0$.
   Then every real root is in $P$. The centre step is automatic
   for $6\le k\le10$ by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
   [Lean] and for split centres in any size. One may also apply
   the test recursively to the centre polynomial. Off the open,
   any verified presentation with available positive settings
   still suffices for the crossing.
3. For each $k$ there are infinitely many totally real rational
   inputs on this open with rational settings, full $S_N$, and
   linearly disjoint splitting fields. At any root $s$, the
   ratios $Q_i(s)/Q_j(s)$ are squares in $\mathbb Q(s)$ while
   **none of the $Q_i(s)$ are squares even in the splitting
   field**. This remains true of the nonsquares after adjoining
   any finite Galois auxiliary field over $\mathbb Q$ having no
   $A_N$ section (§5).

Thus one growing sign class can work with only $k$ terms in
degree $k2^{k-1}$. The $N+1$ argument of
[Length bound §6](../generalization/ALGEBRAIC-LENGTH-BOUND.md)
forces a dependence by dimension for arbitrary data. Here the
dependence is recovered along with the class. Nothing says that
an arbitrary list of $k$ matching classes suffices. The use of
the homogeneous equation is material. Adding a free nonzero
constant as in [Reciprocal Sections §6](Wall-Reciprocal-Sections.md)
distinguishes the two simultaneous signs. Setting it to zero in
the full sign product gives a square, with zero gradient at its
roots. We use the half product instead.

**Polynomial and ratios.** For $k\ge3$ the half product is even
in each term. Flipping the first term permutes the factors up to
an even number of minus signs. Its expansion therefore uses only
the squares of the terms. Clearing denominators as in (1) gives
a polynomial of degree at most $N$ with leading coefficient
$\prod_{\epsilon_1=1}\sum_i\epsilon_i a_i$. The monic version
is invariant under rescaling, independent sign changes and
simultaneous permutation of triples. Generically its support is
**every degree $0,\ldots,N$** since translating all centres
translates the polynomial. In §§3–4 assume also that the cubics
$r_i Q_i$ have disjoint zero sets.

Write $f$ for the monic polynomial, $R=F[X]/(f)$. With labelled
settings in $F$, at each root choose a killing tuple of $w_i$.
Exactly one pair of opposite tuples works by simplicity. Modulo $f$
we have
\[
   \frac{\partial_{a_i}f}{\partial_{a_j}f}
      =\frac{r_i w_j}{r_j w_i}.
\]
Only one factor differentiates nontrivially there and a change of
normalization contributes zero. Denominators are units. Thus the
ratios of radicals are computed in $R$ without solving $f$.

**Drawing.** Use the vertical version of
[Offset Ampleness, Lemma 1](Wall-Offset-Ampleness.md) with
[the actual curve constructors](../../Pptc/Defs.lean). A signed
choice of $a_i=\pm\sqrt{A_i}$ kills the first coordinate at $s$.
For $u=(t,-1)^t$, put
\[
  n=u/\sqrt{1+t^2},\qquad
  B_i=\begin{pmatrix}1&0\\p_i&\sqrt{b_i}\end{pmatrix},
  \qquad h_i=B_i B_i^t u/\sqrt{Q_i(t)}
      =(r_i,p_i r_i-b_i)^t/\sqrt{Q_i(t)} .
\]
Then $h_i'=b_i(1,t)^t/Q_i^{3/2}$. Start with a lower circle
arc $G n$ for a positive integer $G$, cropped by the abscissae
$Gt/\sqrt{1+t^2}$ at the ends of a rational interval. Choose $G$
so large that $G/(1+t^2)^{3/2}>\sum_i |a_i|/\sqrt{b_i}$ there.
Every guarded partial sum has strictly increasing first coordinate
and tangent parallel to $(1,t)$. To add $a_i h_i$, pull the
whole arc back by $B_i^{-1}$, offset by the signed distance giving
$a_i B_i^t u/\sqrt{Q_i}$ in that frame, and restore $B_i$. The
normal orientation is fixed along the arc. With increasing $t$
and the counterclockwise normal of the Lean definition the signed
distance in that frame is $-a_i$, since the pulled-back tangent
is a positive multiple of $(1,(t-p_i)/\sqrt{b_i})$.
The invertible maps
preserve regularity and injectivity. This gives $W=G n+Z$ with
$Z=\sum a_i h_i$. One last offset of signed distance $+G$
removes the circle term.

Intersect $Z$ with the vertical axis on a window with a single
zero of the signed sum to read $D=Z(s)$. Intersect $W$ with the
circle of radius $G$ about $D$. This isolates $W(s)$ locally.
Indeed constant distance on an interval about $s$ would force
$W-D=G n$ by regularity and continuity, making $Z$ constant.
Both curves are analytic, and the first coordinate of $Z$ has a
simple zero. A sufficiently small rational window therefore gives
both singleton intersections. It can be chosen in advance by
algebraic isolation for algebraic data, redrawing from the original
circle crop if needed. The recovered value is
\[
       s=-\frac{W_x(s)-D_x}{W_y(s)-D_y}.
\]
The denominator is $-G/\sqrt{1+s^2}$. This also covers a known $D$.
The endpoint uses offsets and intersections, with no prescribed
arc length or sparse characteristic polynomial. This is about
full $P$ and hence $P_{\mathrm{Alg}}$ for algebraic outputs.
There is no assertion for $M$ or $M_8$.

## 3. Relations on the roots [proof-review]

Use complex coefficients for the rank calculation. The choices of
opposite lifts at the individual roots change only signs of columns
of evaluations in the first test. The complete lists of relations,
for polynomials of degree at most six multiplying the displayed
monomials in (2), are
\[
 \begin{array}{ll}
 \text{linear}& d(X)H,\qquad \deg d\le3,\\
 \text{quadratic}&H\sum_i h_i(X)z_i+\sum_i c_i Q_i^3 z_i^2,
        \qquad \deg h_i\le3,\quad c_i\in\mathbb C,\quad\sum_i c_i=0 .
 \end{array}                                                     \tag{3}
\]
The statement is generic for $6\le k\le10$. For $k\ge11$ the
assumptions on degree, disjoint zeros and simplicity above suffice.

**Large $k$.** On the smooth projective cover $C$ with function
field $\mathbb C(X)(w_1,\ldots,w_k)$ all independent flips exist
by the private simple zeros of the $Q_i$. At a branch of index $i$
use $u=w_i$ as uniformizer. There $H$ has a simple pole. There are
no other poles, and at infinity all values of $H$ are nonzero.
Its zeros are the two lifts of each root of $f$, all simple, by
(1). Thus for a relation $B$ of either type, $J=B/H$ is regular
away from the branch points and infinity. A relation vanishes on
both lifts by parity.

Average $J$ against the characters of the sign group. Write $J_S$
for the summand transforming like $w_S=\prod_{i\in S}w_i$.
For a linear relation $J$ is even under simultaneous reversal
and grows at most as $X^3$ at infinity. For a quadratic relation
it is odd and bounded there. These bounds pass to the projections.
At a branch of index $i$ expand
\[
  1/H=\frac u{a_i r_i}\sum_{d\ge0}
       \left(-\frac{u}{a_i r_i}\sum_{j\ne i} a_j r_j/w_j\right)^d.
\]
Each power adds at most $d$ other indices. To contribute to $S$
requires at least $|S|-1$ other indices, counting those already
present in $B$.

* In the linear test the $z_i$ term has order at least $|S|-3$
  after division and projection. Terms without $i$ are regular.
  Hence $|S|\ge4$ gives no finite pole.
* In the quadratic test $z_i^2$ gives order at least $|S|-6$.
  A mixed term $z_i z_j$ gives at least $|S|-4$, and all terms
  omitting $i$ are regular. Thus $|S|\ge7$ gives no finite pole.

A summand regular at finite points is a polynomial times $w_S$.
Indeed division by $w_S$ gives a rational function of $X$ and
oddness at each of the indicated branches cancels its possible
pole. Its growth, if nonzero, is at least $X^{|S|}$ in order.
The surviving sizes therefore belong to $\{0,2\}$ in the linear
test and $\{1,3,5\}$ in the quadratic test.

Work now over $\mathbb C(X)$ with basis the squarefree products of
$a_i r_i/w_i$. Multiplication by $H$ from size $m$ to size $m+1$
is the inclusion matrix $U$ adding one index. It is injective for
$2m<k$. Indeed the lowering operator $D$ is its transpose between
successive levels and $DU-UD=(k-2m)I$ on level $m$, by counting
ways to add and remove an index. Taking inner products proves
injectivity over $\mathbb R$ and hence over $\mathbb C(X)$.
Since $HJ=B$, the size-two part of $J$ vanishes in the linear
case. In the quadratic case first size five and then size three
vanish. This last step uses $k\ge11$.

In the linear case $J=d$ is rational and $d l_i$ are polynomials
of degree at most six. Coprimality gives the stated bound on $d$.
In the quadratic case write $J=\sum h_i z_i$ with rational $h_i$.
Comparison at mixed characters gives $P_{ij}=l_i h_j+l_j h_i$
for the mixed coefficients of $B$. At any finite point choose
three unit $l_i$. The three pair sums of $h_i/l_i$ are regular
and determine the three quotients. The other $h_j$ follow by
one mixed equation each. At infinity apply the same argument
to $P_{ij}/X^6,l_i/X^3,h_i/X^3$. Hence every $h_i$ is polynomial
of degree at most three. The remaining identity reads
\[
             \sum_i (P_{ii}-l_i h_i)/Q_i^3=0 .
\]
Private poles and boundedness at infinity make each fraction
constant. The pair-sum argument also proves independence of
the $4k$ relations from $H$ in the quadratic test, modulo the
$k-1$ diagonal differences. This proves (3).

**Small $k$ [exact mod p].** [Rank replay](scripts/WALL_projective_offsets.py)
uses integer parameters reduced at $786433$. It interpolates the
cleared sign product and its weight derivatives in a quadratic
extension, checks descent, degree, squarefreeness, avoided roots
and a common unit times the $z_i$ via the derivatives in §2.
Multiplication by that unit or its square preserves the ranks.
The computation in the quotient algebra does not need split roots.

| $k$ | $N$ | linear | quadratic |
| ---: | ---: | ---: | ---: |
| 6 | 192 | 38 | 118 |
| 7 | 448 | 45 | 162 |
| 8 | 1024 | 52 | 213 |
| 9 | 2304 | 59 | 271 |
| 10 | 5120 | 66 | 336 |

These attain the upper bounds from the independent relations
in (3). A nonzero minor at one good reduction lifts to a nonzero
minor in characteristic zero. This is a generic rank certificate,
with no inference about factorization from the rank prime.

## 4. Inverse from the coefficients [proof-review]

Use the smooth locus of $Y_k$ and a presentation satisfying (3)
and the open conditions of §§1–2. These hold for general parameters
by §§3 and 5. Identify variations of monic coefficients with
polynomials of degree below $N$, hence with $R$ after scalar
extension. At the roots the three derivatives with respect to
$p_i,b_i,a_i$ have a common invertible multiplier $U$ times
\[
       -a_i b_i z_i,\qquad -a_i r_i z_i/2,\qquad r_i Q_i z_i.
\]
Indeed each derivative hits only the killing factor as in §2.
The multiplier may vary from root to root. In particular no
choice of it is needed over the base field. By (3) the rank is
$3k-1$, the upper bound from projective scaling. This proves the
dimension assertion. The intrinsic tangent space $T$ of $Y_k$
at $f$ is exactly this span at a smooth point.

**What is given.** In principle implicit equations for $Y_k$
can be prepared once per $k$ over $\mathbb Q$. Fix $a_1=1$,
equate the coefficients of the cleared product to its leading
coefficient times the monic input, invert that leading coefficient
by an extra variable, and eliminate all parameters and the inverse.
This computes the ideal of the closure since the graph before
projection is an open subset of affine parameter space. The kernel
of the Jacobian of generators at the input supplies $T$ using
only the coefficients. This may be prohibitively expensive.
The small rank replay uses the unlabelled tangent space obtained
from derivatives. §7 supplies a different polynomial-only test.

**Find the individual directions as a space.** Calculate
\[
       W=\{v\in T:Xv\bmod f\in T\}.
\]
In the hidden coordinates it is exactly $\langle U z_i\rangle$.
Indeed a vector of $T$ has coefficient blocks
$s_i+t_i X+v_i l_i$ on those generators. If its product by $X$
equals another such vector, the difference of the blocks is
$d(X)l_i$ by (3), with $\deg d\le1$. The degree-four terms make
all $v_i$ equal. Subtract their common multiple of $H$ from the
original representation. Now the residual $d$ is constant and
can be absorbed into the second representation. Comparing cubics
and then quadratics forces every $t_i=0$. The converse is direct.

**Find the quadratics.** Choose any basis of $W$. Take the kernel
of multiplication into $R$ from $W\otimes F[X]_{\le3}$. It is a
line with generator $L(X)$, in the hidden basis proportional to
$(l_i)_i$. Next take the kernel from
$\operatorname{Sym}^2 W\otimes F[X]_{\le6}$. Encode its elements
as symmetric matrices with half the mixed coefficient in each
off-diagonal entry. In the hidden basis the matrices are precisely
\[
   M=L h^t+h L^t+\operatorname{diag}(c_i Q_i^3),\qquad
           \deg h_i\le3,\quad\sum c_i=0 .
\]
Both descriptions follow from (3). Compute the monic gcd of
\[
       \det\begin{pmatrix}M&L\\L^t&0\end{pmatrix}                 \tag{4}
\]
over all these matrices. Equivalently use the coefficients of
the determinant in independent variables parametrizing the kernel.
Basis change introduces just a nonzero constant by congruence.
The terms in $h$ disappear by row and column operations.
In the hidden basis the result for one matrix is
$-\sum_i L_i^2\prod_{j\ne i} c_j Q_j^3$.

The gcd is **exactly $\prod_i Q_i^2$**. At a zero of $Q_i$ take
$c_i=0$ and the others nonzero with sum zero. The order is two.
Away from all the $Q_i$ do the same for any $i$ with $L_i\ne0$.
The squarefree part $B$ now has degree $2k$.

**Pair the roots without constructing them.** At any $\alpha$
of $B$ find the covectors $u$ satisfying
\[
         u^t L(\alpha)=0,\qquad M(\alpha)u\in\langle L(\alpha)\rangle
                           \quad\text{for every }M.
\]
At a root of $Q_i$ this is precisely the line of the $i$th
coordinate covector. Indeed use a diagonal relation supported at
$i,j$. Only coordinate $j$ survives and $L(\alpha)$ has at least
two nonzero entries. Hence $u_j=0$ for all $j\ne i$, and the
indicated line works. Equal lines pair the two roots.

This computation descends by linear algebra. For example solve
over $F[\alpha]/B$ with one generic linear normalization on $u$
nonzero at every slot. A rational choice can be found by testing
invertibility. In the same algebra, the gcd of $B(Y)$ and the
coordinate differences $u_j(Y)-u_j(\alpha)$ gives the monic
quadratic at that slot. Alternatively compute the common kernel
of multiplication by those differences on the $Y$ algebra. The
characteristic polynomial of multiplication by $Y$ there is the
desired quadratic. All ranks are constant across the slots.
The trace and determinant of this two-dimensional operator
recover $p_i,b_i$. The functions constant on pairs form a
$k$-dimensional subalgebra generated by the distinct centre
values. Their monic minimal polynomial and interpolation give
the first two outputs over $F$.

**Weights.** For any choice of representatives of the paired
covectors take the dual basis $d_i$ of $W$. It has the form
$d_i=\lambda_i U z_i$. In this basis $L_i$ is a common constant
times $l_i/\lambda_i$. In the quotient algebra form
\[
        C_i=\big([X^3]L_i\big)^2 Q_i^3 d_i^2 .
\]
These are the same unit times $a_i^2$. Hence $C_i/\sum C_j=A_i$
is a scalar on all target roots. This computation commutes with
permutations, with all individual rescalings and with Galois.
Thus interpolation of $A_i$ at $p_i$ gives a polynomial over
$F$. It can also be done directly in the centre algebra above,
using the trace pairing to form the dual basis. For clarity,
if $u_j$ are the $k$ coordinates of the normalized covector as
functions in that algebra, their trace-dual elements $v_j$
satisfy $\sum_j u_j(p_i)v_j(p_h)=\delta_{ih}$. The $v_j(p_h)$
are precisely the coordinates of $d_h$ in the chosen basis.
The sum in the denominator is a trace over centres. Exclude
$\sum a_i^2=0$ in complex parameter space.

This proves a rational inverse to unordered projective squared
data on a dense open. Testing the returned settings by direct
equality in (1) remains sufficient wherever they are obtained.
In particular solving an auxiliary of degree $2k$ is unnecessary.

**Additional failure test.** Suppose the prescribed polynomial is
only a factor of (1) and the complementary factor is entirely
unknown. Try restricting both spans to a subset of the roots of
size at least $m_k=7\binom{k}{2}+2k+1$. If the ranks persist and
the tangent calculation commutes with the restriction, §4 should
still recover the settings from that factor alone. Otherwise the
inverse needs extra data. Test by deleting modular factors, passing
the unlabelled tangent space for the retained factor and checking
the full inverse, within the original compute box. The general
test is transitivity on subsets in §5.

## 5. Total reality, monodromy and the missing square [proof-review]

**A real open set.** Index from $0$ to $k-1$ just in this
paragraph. Set
\[
          p_i=i+1,\quad \sqrt{b_i}=R_i=B\,6^{2i},
          \quad B\ge 6k,\quad a_i=6^i .
\]
At $t=\pm R_i$ the magnitude of term $i$ divided by $a_i$ is at
least $5/\sqrt{61}$. Earlier terms contribute less than $1/5$
in total and later terms at most
$(7/6)\sum_{h\ge1}6^{-h}=7/30$. Each signed sum therefore
has the sign of $\epsilon_i t$ at these two knots. At the middle
gap all $2^{k-1}$ rows change sign. For each adjacent pair of
radii half the rows change on each side. This accounts for $N$
real zeros counted by signed row. The inequalities persist on an
open neighbourhood. Distinctness follows on removing the proper
algebraic collision locus proved below. In particular the open
rank and recovery conditions can be imposed there as well.

**Generic group.** Fix general $p_i,b_i$ over an algebraically
closed field of characteristic zero. Put $D=C/\langle-1\rangle$
for simultaneous reversal on the full cover. Use the projective
map
\[
              D\longrightarrow\mathbb P^{k-1},
                    \qquad [r_1/w_1:\cdots:r_k/w_k].
\]
It is nondegenerate by independent flips. On $C$ the union of the
pole divisors has degree $k2^k$, all simple, and clearing them
leaves no base point. Each pole belongs to only one function and
the functions have no common zero. The quotient has degree two.

The map is birational onto its image. First the squared coordinates
$[g_i]=[r_i^2/Q_i]$ recover $X$ generically. The fibre at $p_2$
on the $X$-line consists of $p_2$ alone, since just the second
coordinate vanishes there and the poles of the $g_i$ map to
coordinate points. The derivative of $g_3/g_1$ is nonzero there
for general settings, as is seen by varying $b_3$ with $p_3$
fixed. On normalization this fibre therefore has degree one.
Knowing $X$, the original ratios give every $w_i/w_1$, which
generate the fixed field. Thus the image has degree $N$.

The hyperplanes parametrized by $[a_i]$ have geometric group
$S_N$ by [Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=1).
A general hyperplane avoids the finitely many exceptional points
and meets transversely. Two distinct points above the same general
$X$ impose two independent hyperplane conditions and vary in
dimension one, so the general section has distinct abscissae.
This proves the simplicity claim and identifies the same $S_N$
on the roots of (1). It holds as well with all parameters varying.

**The square really is missing.** For two distinct generic roots
$x_A,x_B$ put $q_A=Q_1(x_A)$ and $q_B=Q_1(x_B)$. The field of
an ordered pair over the hyperplane parameter field is the
function field of the incidence of a hyperplane with two marked
points. Over an open of $D\times D$ this is a projective bundle,
since the two conditions are independent. The ratio $q_A/q_B$
is nonsquare there. Over the product, adjoining its square root
gives the connected double cover from $C\times C$ modulo
simultaneous reversal in the two factors. Indeed the ratio of
the two first radicals changes under reversal in one factor,
and the projective bundle adds only independent variables.

If that ratio became square in the splitting field, the
stabilizer $S_{N-2}$ would act on its square root by its unique
nontrivial quadratic character, the sign. The same holds for
every ordered pair by conjugation. Restrict to $S_{N-3}$ fixing
three roots $A,B,C$. Multiplication of the square roots for
$AB$ and $BC$ gives up to sign the one for $AC$, impossible
since the first two characters multiply to the trivial one.
Thus even over the splitting field $q_A/q_B$ is nonsquare.
Transitivity and §2 now give the individual nonsquares for
every metric and every root.

More precisely, adjoin the square roots of the $q_A$ for every
slot to the splitting field. The sign kernel of this Galois
extension over the splitting field contains **all even flips**.
It contains a vector with unequal entries at $A,B$, and adding
its transposed vector gives a flip of precisely those two.
Conjugate to obtain every pair. The argument works over the
geometric generic field, hence also in the arithmetic group.

**Specialization.** Use [Serre, Topics in Galois Theory,
§§3.3–3.5](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=42)
on the rational parameter space. Preserve the whole enlarged
group on a good open, inside the real neighbourhood above.
One may simultaneously preserve the group of its compositum
with any previously obtained finite Galois extension. The
ordinary root splitting field is regular because geometric
and arithmetic groups both equal $S_N$. Its specializations
can therefore be made linearly disjoint from the previous
compositum. This proves assertion 3 for rational settings.

For the auxiliary-field assertion let $\Gamma$ be the enlarged
group and $J$ the normal subgroup surviving base change by a
finite Galois extension with no $A_N$ section. The quotient
$\Gamma/J$ has no such section either, so $J$ projects onto at
least $A_N$. Commuting its lifts of three-cycles with even
pair flips gives all pair flips in $J$ (fix one index of the
pair and move the other). These fix the target splitting field
and change each individual sign. This proves the stated
persistence. It concerns the displayed forms only.

**Sharp size in this model.** Over the field of the labelled
settings any nonzero homogeneous vertical cut of $k$ such
displacements has degree at most $k2^{k-1}$ by (1), even if a
leading coefficient vanishes. The product cannot be identically
zero by the private branches. The examples attain this degree
and remain too large for fewer terms over the original field.
Thus logarithmic growth in the degree is achievable and necessary
in this particular model. No conclusion about other acquisition
methods is involved.

## 6. A prescribed factor without its complement [proof-review]

**Factor theorem.** For
\[
                  m_k=7\binom{k}{2}+2k+1\le n\le N
\]
take the closure $Y_{k,n}$ of the monic degree-$n$ factors of
general members of (1). The dimension and rational recovery of
§2 hold on a dense open of $Y_{k,n}$, with the very same centre
step and positivity check. In particular $Y_{k,n}$ has dimension
$3k-1$. The complement of degree $N-n$ is never requested as
input. These ranges cover every $n\ge118$ since $m_6=118$ and
$m_{k+1}\le k2^{k-1}$ for $k\ge6$ (check at six and compare
successive growth factors). The coefficient restriction is
substantial in each of these degrees.

*Proof.* Over the open set of labelled parameters with simple
roots, choosing a degree-$n$ factor is a finite étale cover.
It is geometrically irreducible by the action of $S_N$ on
$n$-subsets. Both ranks of §3 survive restriction to **every**
such subset at the generic point. For either matrix there is
some set of at most $m_k$ columns witnessing full rank, which
can be enlarged to $n$ columns. Every other $n$-subset is
conjugate. The sign choice does not affect rank. Equivalently
use the rational derivative columns of §3.

Write the full polynomial as $f=g h$ with $g$ the prescribed
factor. For variations along the cover,
\[
                    \dot g\equiv h^{-1}\dot f\pmod g .
\]
Thus the only change to §4 is a common unit, absorbed into $U$.
The restricted ranks give the same tangent dimension, and on the
smooth image locus the same inverse, now working modulo $g$.
To prepare the implicit ideal, include the equation $f=g h$
with both factors monic and eliminate the unknown coefficients
of $h$ together with the parameters on the simple-root open.
Verify by divisibility instead of equality. At any simple real
root of $g$ the signs and the drawing of §2 still work. If
different $n$-subsets gave the same general input with different
metric data, the intrinsic tangent calculation would recover
both as the same unordered system. This proves the assertion.

[Rank replay](scripts/WALL_projective_offsets.py) [exact mod p]
also removes a factor of degree 73 from the degree-192 example
at the rank prime. The degree-119 quotient and its unlabelled
tangent space alone return the same six settings. This checks
the restriction formula. It does not test implicit elimination.

### 6.1 Rational irreducible inputs with up to four missing roots

For $j=1,2,3,4$ the assertion of §2(3) holds also in degree
$n=N-j$, with $S_n,A_n$ in place of $S_N,A_N$. The omitted
roots may all be rational. In particular the odd-degree cases
use the same cancellation of a nontrivial common square class.

Mark $j$ distinct roots $t_h$ and a lift of each to $C$, keeping
the labelled parameters variable. This cover is geometrically
irreducible by §5. The ordinary group moves the ordered roots
transitively, and even flips realize any prescribed changes of
the $j$ orientations by using an unmarked slot. For the same
reason the stabilizer of the marked lifts projects onto $S_n$
on the remaining roots and contains all even flips there.
The one radical in a slot determines all its other radicals
by §2. Thus marking lifts imposes no additional field extension
beyond fixing the indicated roots and their first radicals.

**Rationality of the marked parameter space.** Choose the $t_h$
first. For each metric independently solve
\[
              w_h^2-t_h^2=-2p\,t_h+(p^2+b).
                                                               \tag{5}
\]
For $j=1$ choose $p,w_1$ freely. For $j=2$ the two values of
$w_h$ determine $p,b$. For $j=3,4$ put
\[
       w_h=t_h+c+\lambda u_h,\qquad u_1=0,\quad u_2=1 .
\]
On the open $\lambda\ne0$ this is just a change of variables.
Subtract $(t_h+c)^2$ from the squares and divide by $\lambda$.
The residual values $2(t_h+c)u_h+\lambda u_h^2$ must be affine
in $t_h$, so for $h=3,\ldots,j$ the only equations are
\[
   2(u_h-d_h)c+(u_h^2-d_h)\lambda=2(d_h t_2-u_h t_h),
             \qquad d_h=(t_h-t_1)/(t_2-t_1).
\]
These solve linearly for one or two unknowns. At $j=4$ the
determinant is nonzero as a polynomial in $u_3,u_4$ by the
$u_3 u_4^2$ term. In either case use rows 1 and 2 of (5) to
recover $p,b$.

For clarity the generic charts here meet the required incidence.
Before choosing weights, over independent $t_h,p_i,b_i$ the
radicands $(t_h-p_i)^2+b_i$ have independent square classes by
their distinct prime divisors. Hence the space of metric data
and all these radicals is irreducible. The displayed rational
charts have the full dimension there (the equations are
reversible, with $\lambda\ne0$ generically, since the two right
sides are not proportionate to the first column identically).
For the weights impose the $j$ linear equations
$\sum_i a_i(t_h-p_i)/w_{ih}=0$. The rows have rank $j$
generically, since a minor has terms with distinct sign
characters. They have rank $j$ also at the generic marked
section. Indeed the full evaluation matrix has rank $k-1$
by §3 applied to the columns $r_i Q_i z_i$, and §5 gives
transitivity on $j$-subsets. Consequently the marked cover
dominates the metric data with marked radicals. Its dimension
is $3k-1$, the metric base has dimension $2k+j$, and the
projective space of allowed weights has dimension $k-1-j$.
The generic fibre is open in that linear space. Solving the
linear equations therefore gives a rational parameter space
over $\mathbb Q$.

All marked lifts above the totally real open are real. That
open meets the rational charts by smoothness and density.
Apply the specialization argument of §5 there, retaining the
enlarged residual group. The residual polynomial lies on the
good open of the factor theorem by dominance onto the unmarked
factor incidence over the original parameters. Its root fields
have the claimed group, disjointness and nonsquare properties.
This argument supplies arithmetic examples for $0\le j\le4$.
The factor theorem alone makes no claim of rational irreducible
examples for all intermediate $n$.

### 6.2 Repeating the inverse with irreducible centres [proof-review]

There are also rational inputs for which the centres form one
irreducible orbit of unbounded degree and have a construction
by the same method. The following supplies examples of arbitrary
finite depth. It does not assert a minimum depth.

Start with any irreducible totally real rational polynomial $g$
of degree $k\ge6$ all of whose roots are already constructible.
Write $x_i$ for its roots. In (1) use
\[
       p_i=P_0(x_i),\qquad b_i=P_1(x_i),\qquad a_i=P_2(x_i),
       \qquad \deg P_\nu<k ,
\]
with rational coefficients. After extending the constants
to a splitting field of $g$, this is just invertible linear
interpolation on each of the three parameter lists. The monic
product has rational coefficients by permutation invariance.
Over the reals the parameter change is also invertible. The
generic rank, inverse, symmetric group and totally real open
therefore survive. Specialize rationally as in §5, keeping
the ordinary $S_N$ splitting field disjoint from that of $g$.
Over the latter field even flips can be retained as well by
preserving the enlarged compositum in the specialization.
Distinct $p_i$ ensure that their field has degree $k$ and
their splitting field equals that of $g$.

The centre polynomial recovered from this input may be in a
different generator from $g$. Allow rational changes of generator
in the recursion. These require no root acquisition. In the
centre algebra, enumerate elements with rational coefficients,
compute their characteristic polynomials and require degree-$k$
minimal polynomial. Invert the basis change by linear algebra.
One of these elements has polynomial $g$, since $x_i$ is a
rational polynomial in $p_i$ by interpolation and descent.
For a tower ending in split or degree-at-most-ten data, dovetail
the searches, with direct norm verification at each step. This
terminates on the indicated class. There is no general termination
claim on a failed search. Starting with a split rational example
from §5 and iterating this construction supplies an arbitrarily
long chain of irreducible centre equations, each independently
of full symmetric group in its degree. The argument gives an
existence and recovery theorem, without an efficiency estimate.

## 7. From coefficients to 192 readings

[Integer replay](scripts/WALL_projective_real.py) and
[input and certificate](scripts/WALL_projective_real.json) [exact].
The second file contains ascending decimal coefficients, settings
$(p_i,\sqrt{b_i},a_i)$, an integer guard and rows
$(l,r,\epsilon_1,\ldots,\epsilon_6)$ with rational endpoints.
Use Python with python-flint, NumPy and SymPy, without disabling
assertions. From the repository root run

~~~text
python notes/algebraic/scripts/WALL_projective_offsets.py
python notes/algebraic/scripts/WALL_projective_real.py --input notes/algebraic/scripts/WALL_projective_real.json
~~~

Only the coefficients are read from the certificate. Omitting
the input flag regenerates the polynomial, and adding the flag
--emit saves the certificate. The replay also checks the changes
of variables and two nonvanishing minors of §6.1 symbolically.

**Recognition with a finite list.** The integer polynomial has
all 193 coefficients nonzero. For the fast test allow centres
from $-16$ to $16$ and radii $c\,6^{2j}$ with $1\le c\le5$,
$1\le j\le8$. No weights are supplied. For each of the 1,320
forms record quadratic characters at the simple modular roots
of the input, using 45 slots over good primes $3\bmod4$
coprime to the radii. All radicands are units. A rational square
ratio at the root in the number field implies equal characters
by lifting the simple root. Exactly one matching group reaches
six and it has exactly six members.

For each recovered $Q_i$, reduction at a branch root gives
\[
     f\equiv C a_i^{2^{k-1}}
         \left(r_i^2\prod_{j\ne i}Q_j\right)^{2^{k-2}}
               \pmod {Q_i} .
\]
Here $C$ is the common normalization. Indeed only the pure
$i$ term survives clearing denominators. The test divides
these scalar values by the first and takes exact positive
integer roots. It returns

| centre | radius | weight |
| ---: | ---: | ---: |
| 1 | 36 | 1 |
| 2 | 1296 | 6 |
| 3 | 46656 | 36 |
| 4 | 1679616 | 216 |
| 5 | 60466176 | 1296 |
| 6 | 2176782336 | 7776 |

The full integer product is reconstructed and compared up to
scale. Perturbing the constant coefficient by one violates the
congruence at the first recovered quadratic. This tests the
recovered settings only. A finite list cannot exclude other
presentations. The certificate bypasses implicitization and
does not assume smoothness of this particular coefficient point.

**Group and sign checks [exact, proof-review].** Good reductions
give the following degree lists.

| prime | factor degrees |
| ---: | --- |
| 1009 | 2, 7, 30, 54, 99 |
| 1013 | 1, 6, 10, 52, 123 |
| 1021 | 7, 9, 9, 11, 17, 32, 107 |
| 1039 | 1, 2, 189 |

The subset sums intersect only in $0,192$, proving irreducibility.
The third Frobenius has a power which is a 107-cycle. In a
nontrivial block system both block count and block size are at
most 96, so no such cycle is possible. By [Jordan's theorem as
stated in Jones, Theorem 1.1](https://arxiv.org/pdf/1209.5169#page=1)
the group contains $A_{192}$. The first Frobenius is odd.
At 1123 two simple roots $465,390$ give opposite quadratic
characters for $(X-1)^2+36^2$. By double transitivity, Hensel
lifting embeds the ordered-pair field into $\mathbb Q_{1123}$
with these reductions. Their ratio is nonsquare there, so the
three-slot argument of §5 applies to the actual polynomial.

**Both singleton intersections [exact, proof-review].** First
check the sign changes of §5 by integer square-root bounds.
Degree exhaustion gives one simple zero per signed interval.
Refine by dyadic bisection until $1+lr>0$ and interval estimates
from the extrema of each $(t-p_i)^2$ make
$H'(t)=\sum \epsilon_i a_i b_i/Q_i(t)^{3/2}$ strictly one-signed
throughout $[l,r]$. All bounds are rounded outwards by integer
arithmetic. The same guard works for every crop by §2. For
$t\ne s$ in the crop,
\[
    (W(t)-D)\cdot(1,t)=
           \int_s^t H'(v)(1+tv)\,dv .
\]
The guard contributes zero to the dot product. The integrand
has constant strict sign by the two interval checks. Since
$W'$ is a positive multiple of $(1,t)$, the squared distance
to $D$ has a strict unique extremum at $s$ on this crop.
Thus its level $G^2$ is attained only there. This certifies
both intersections in all 192 rows. The integral here verifies
a derivative identity and is never a drawing step.

## 8. Scope

The construction circumvents the individual square requirement
for these settings. No arbitrary polynomial is known to be
transformable into the factor loci of §6 over available data.
The ranges of degrees, the supply of rational examples, and
the finite list used in §7 are three different statements.
No implication from an elliptic length relation to a linear
displacement relation has been used or proved. The unrestricted
bound through degree ten is unchanged. The proofs here await
independent review and have no Lean formalization.
