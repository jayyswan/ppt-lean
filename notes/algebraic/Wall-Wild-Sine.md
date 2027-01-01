# Wild inertia for two powers and the number of crossing stages

2027-01-01 UTC · Codex (GPT-6) · Front 5 · [proof-review]

**Outcome.** A fixed number of successive two-sine or
radical rounds from rational settings cannot suffice for
all real algebraic roots. The preparation can use all the
powers of every earlier value, and the final field may be
larger than the target. The proof counts rounds of dependence,
so it leaves open a construction over the entire solvable
field $L$ and the full PowerPoint question.

## 1. Why change the local test?

[Radical Sine](Wall-Radical-Sine.md) gives an actual use of a
high radical but on inputs with an intermediate field. Its
other result still permits a generator using all the powers
of that radical. And even excluding *every* generator would
leave open reading the target from a larger field.

**Test.** Can a single equation of the form
$$
        A z^m+B z^{-m}+C z^n+D z^{-n}+E=0,\quad m>n>0        \tag{1}
$$
produce wild inertia of unbounded derived length? If yes,
look for a crossing that uses those nested extensions. If
no, this excludes even a bounded number of rounds of these
equations, with arbitrarily many ordinary bounded-degree
steps in between, on some prescribed totally real inputs.
All powers of all previously acquired settings are allowed.
This is a different test from counting tame blocks.

The [older trinomial argument](ledger/digests/06_codex_early_sessions.md)
(§2.4, [registry](ledger/CLAIMS/mo-214693.md)) suggests using
wild inertia. Its reduction to one binomial against a power
of a linear factor is unavailable for (1). We instead use
translations in **two** leading coordinates. The argument
below is independent of the older theorem and of the
analytic branches in [Sine Ramification](Wall-Sine-Ramification.md).
For deep disks we give a short generalization of §4 there.

Before computation, test the finite identities behind the
proof. Can coincident valuations of different homogeneous
degrees evade the slope count? Can a large gap in the two
frequencies let the same slope recur at many consecutive
torsion radii? Does the deep series reduction still work
with repeated residues? Budget one hour for checks of those
steps. Failure would require a new local bound. These tests
alone cannot prove the group theorem.

## 2. Results and scope [proof-review]

Let $K$ be any finite extension of $\mathbb Q_p$ and
$P_K$ its absolute wild inertia. Use the closed derived
series $G^{(0)}=G$, $G^{(j+1)}=\overline{[G^{(j)},G^{(j)}]}$.
In this note $P_K$ denotes a Galois group, distinct from
the PowerPoint field $P$.

**Local theorem.** For $p>23$, wild inertia on the nonzero
roots of any nonzero (1) over $K$ has derived length at
most **15**, uniformly in $K,m,n$. In fact for any $d\ge1$
and
$$
                   F(z^m,z^n)=0,\qquad
             \deg_1 F,\deg_2 F\le d,                         \tag{2}
$$
the bound is $12d^4+3$ for $p>\max(4d^2,(d+1)^2,5)$.
Here $m,n$ are arbitrary integers and the resulting Laurent
polynomial must be nonzero. A monomial factor is immaterial.
The bound concerns the splitting field, including equations
with some coefficients zero. We do not claim sharp constants.

**Consequence.** For any fixed $k,r$, in every sufficiently
large degree there are infinitely many totally real rational
$S_N$ inputs none of whose roots is obtainable by the
following rules over $\mathbb Q$.

* Allow arbitrarily many steps of degree at most $k$ at
  any point, including before and after the other steps.
* Allow $r$ successive rounds of adjoining any finite number
  of roots of (1) over the field at the start of that round.
  Frequencies and degrees are unrestricted. This includes
  all binomial and trinomial extractions. One may even allow
  (2) throughout for any fixed $d$ large enough to include (1).
* Allow arbitrary field operations and arbitrary intermediate
  fields inside the result. The resulting field can be much
  bigger than the target.

Thus even full use of a single radical followed by a two-sine
equation cannot work universally. This statement concerns
**algebraic** preparations of the indicated kinds. It allows
many extra fields but counts dependency rounds. In particular
it does not start with all real solvable numbers for free.
Those belong to the actual $P_{\rm Alg}$. Neither unbounded
rounds nor unrestricted $P$ are excluded.

## 3. The two leading coordinates [proof-review]

Normalize $v(p)=1$. We recall two facts for a closed subgroup
$H$ of $P_K$. It is pro-$p$ and acts trivially on every
graded piece of the valuation of $\overline{\mathbb Q}_p$.
Indeed inertia fixes the residue field. For an element $x$
of a specified valuation, $\sigma\mapsto\overline{\sigma x/x}$
is a character of finite image in the residue multiplicative
group, so is trivial on $H$.

Consequently if $x$ moves, the minimum
$$
    \lambda_H(x)=\min_{\sigma\in H}v(\sigma x/x-1)>0
$$
exists for nonzero algebraic $x$. Put it equal to infinity
if $x$ is fixed. At this minimum, the leading residue of
$\sigma x/x-1$, after division by any fixed element of that
valuation, is an **additive homomorphism** in $\sigma$.
Indeed the product rule for the ratios adds the leading terms
since the action on those terms is trivial. Hence the minimum
strictly increases on passing to $H'$ if finite. The two
minima for two moving elements are attained simultaneously
by some $\sigma$, since two proper kernels do not cover a group.

Remove the common $p$-power of $m,n$ by putting $y=z^{p^g}$.
The monomial case has no nonzero roots. Until §6 use $m,n$
for the divided frequencies. Collect equal exponents, dropping
zero coefficients. If the $s$ remaining exponents are distinct
modulo $p$, a moving $y$ under $P_K$ would give at least $p$
distinct conjugates with ratios reducing to 1. Take any $s$
of them, divide by $y$, and form the determinant of powers.
After dividing by the Vandermonde in those units, reduction
at 1 gives the Vandermonde of exponents divided by
$\prod_{j=0}^{s-1}j!$, a unit since $s<p$. This follows by
shifting to nonnegative exponents and expanding at 1. It
contradicts the common equation.

Otherwise use
$$
              t=y^b,\qquad w=y^c,\qquad
              p\nmid b,\quad q=v_p(c)>0,\quad c\ne0 .
$$
For (1) a frequency is divisible by $p$, or the two coincide
up to sign modulo $p$. Use the unit frequency for $b$ and
the other frequency or their signed difference for $c$.
After inversion or interchange the two powers are $t,w$
or $t,tw$. Clearing monomials gives a nonzero relation
$R(t,w)=0$ of bidegree at most $(D,D)$ with $D=2$.

For (2) take a difference of exponent pairs giving distinct
powers congruent modulo $p$, choosing one representative per
power. Divide this difference by its coordinate gcd, a unit
modulo $p$, obtaining a primitive row $(u,v_1)$ with entries
bounded in absolute value by $d$. Use $c=um+v_1 n$ and
complete the row to a unimodular matrix with first row having
entries of absolute value at most $d$ by Bézout. Its first
frequency $b$ is a unit modulo $p$. The inverse matrix has
the same entry bound, so the spread of each new exponent
is at most $2d^2$. We may take $D=2d^2$.

Fix a root $y$ and write
$$
       R(t(1+X),w(1+Y))=\sum f_{ij}X^iY^j .
$$
This polynomial is nonzero with zero constant term. For
any $H\subset P_K$ moving both coordinates put
$\delta=\lambda_H(t)=\lambda_H(y)$ and $\eta=\lambda_H(w)$.
The equality uses $p\nmid b$. Pick $\sigma$ attaining both
minima. Scale $X,Y$ to valuations $\delta,\eta$ respectively
and divide the polynomial by a coefficient of least scaled
valuation. Its nonzero reduction vanishes on
$$
                (a x,a y_0),\qquad a\in\mathbb F_p,
                        \quad x y_0\ne0 ,
$$
by applying the leading residue homomorphisms to the powers
of $\sigma$. All those pairs really solve the relation before
reduction since $R$ is over $K$. Its total degree is at most
$2D<p$. The reduction therefore vanishes identically on this
line. Each surviving homogeneous part vanishes separately.
At least one part survives, so it has at least **two** terms.

For each total degree $l$ consider the lower envelope
$$
             \min_{i+j=l}\{v(f_{ij})+j a\}.
$$
The preceding paragraph says that $a=\eta-\delta$ is a
corner of one of these envelopes. There are at most
$$
           \sum_{l=0}^{2D}(\#\{0\le i,j\le D:i+j=l\}-1)
                    =D^2                                    \tag{3}
$$
possible corners, counting an empty degree as contributing
zero corners. This list is fixed **for the root**, regardless
of the subgroup. A tie merely between different homogeneous
degrees would not give (3).

## 4. At most three shallow levels per corner [proof-review]

Start with $H=P_K'$ so that all roots of unity are fixed,
and successively replace $H$ by $H'$. As long as $y$ moves,
$t$ moves. If $w$ is fixed, $\sigma y/y$ is a root of
unity and gives a character, so $H'$ fixes $y$. Set this
terminal case aside.

Write $B=1/(p-1)$ and
$$
        \psi(x)=\min_{0\le j\le q}(p^j x+q-j).
$$
By the binomial theorem, raising a ratio near 1 to the
$c$th power carries distance $x$ to at least $\psi(x)$,
with equality except possibly at $B,p^{-1}B,\ldots,p^{1-q}B$.
Indeed one $p$th power takes the minimum of $px,1+x$
except at a tie. The function $\psi(x)-x$ is strictly
increasing up to $B$, with value $q$ there and thereafter.
For a simultaneous minimizer we obtain
$$
                  a=\eta-\delta\ \ge\ \psi(\delta)-\delta.    \tag{4}
$$

**The commutator step.** For every $\sigma\in H$ the ratio
$U=\sigma y/y$ satisfies $v(U^c-1)\ge\eta$. It is within
valuation at least $\psi^{-1}(\eta)$ of some $\zeta$ in
$\mu_{p^q}$. In fact if $R_*$ is the maximum of
$v(U-\zeta)$, factor $U^{p^q}-1$ at a nearest root. All
other distances are the minima of $R_*$ and the distances
from that root, including ties by maximality. Their sum,
including $R_*$, is $\psi(R_*)$. This follows also from
the $p^{i-1}(p-1)$ roots of order $p^i$ at distance
$B/p^{i-1}$, by the cyclotomic polynomial at 1. The part
of $c$ prime to $p$ preserves the distance.

Modulo units $u$ satisfying $v(u-1)\ge\psi^{-1}(\eta)$,
these ratios thus have representatives in $\mu_{p^q}$.
Their classes form a homomorphism from $H$ because $H$
fixes these representatives and preserves the congruence.
It follows that
$$
              \lambda_{H'}(y)\ \ge\ \psi^{-1}(\eta).         \tag{5}
$$

For each corner $a>0$ define $x_a\le B$ by
$\psi(x_a)-x_a=\min(a,q)$. A shallow occurrence
$0<\delta\le B$ must have $\delta\le x_a$. If it is
strictly smaller it must be a breakpoint. After the **first**
occurrence, (5) forces every subsequent minimum to exceed
$(1-1/p)x_a$. Indeed $\eta=a+\delta>a$ and
$$
     \psi((1-1/p)x_a)\le\psi(x_a)-x_a\le a
$$
since all slopes up to $B$ are at least $p$. In this short
interval below $x_a$ at most one breakpoint occurs, and
$x_a$ itself accounts for at most one more level. The minima
strictly increase by §3. Thus a given corner occurs at most
three times in the shallow range, even allowing other corners
in between. This is the step that prevents arbitrary powers
of $p$ in the frequencies from defeating the bound.

## 5. Deep disks for arbitrary sparse support [proof-review]

Let $\sum_{i=1}^s d_i Y^{a_i}$ have distinct integer exponents,
$s<p$, and nonzero coefficients over a finite extension.
In a closed relative disk of valuation radius $\lambda>B$
around a nonzero algebraic point it has at most $(s-1)p$
distinct roots, with the obvious zero-root count for a
single monomial. Here the disk means $v(Y/Y_*-1)\ge\lambda$,
and we need only rational $\lambda$.

Use $X=\log(Y/Y_*)$, absorbing the center powers into
coefficients $e_i$. The series is $\sum S_j X^j/j!$ with
$S_j=\sum e_i a_i^j$. Normalize the least valuation of the
first $s$ moments to zero by Vandermonde. All moments are
integral by the monic recurrence with characteristic
polynomial $Q(T)=\prod(T-a_i)$. The weights on this disk are
$$
     v(S_j)+j(\lambda-B)+s_p(j)B ,
$$
where $s_p$ is digit sum. Some weight is at most
$(s-1)\lambda$. Thus for $j>(s-1)p$ a minimal term would
need $s_p(j)<s-1$ and $v(S_j)<1$, by $s<p$.

In $\mathbb F_p[T]/(\bar Q)$ one has $T^{p^2}=T^p$,
since $T^p-T$ vanishes at every residue root and the
multiplicities are less than $p$. For $j=pa+b$, $0\le b<p$,
this gives
$$
            T^j=T^{j_*},\qquad j_*=p\,s_p(a)+b .
$$
For the putative minimal term, $j_*\le (s-1)p<j$ and
$s_p(j_*)=s_p(j)$. The **integral initial moments** then
give $v(S_j-S_{j_*})\ge1$ by comparison of the monic
division remainders. The smaller index strictly wins. This
excludes all $j>(s-1)p$. No assumption on the individual
$e_i$ being integral was made.

Scale the logarithm variable to the disk. The coefficients
tend to zero and the largest minimal index is at most
$(s-1)p$, which bounds the number of zeros by Strassmann's
argument. Explicitly, dividing by a linear factor for a
unit-disk root $u$ replaces the coefficients $c_i$ by
$\sum_{j>i}c_j u^{j-i-1}$ and decreases the largest minimal
index by one. Exponential and logarithm are inverse on this
disk. This proves the bound including possible repeated
exponent residues.

If $\lambda_H(y)>B$ is finite, the entire orbit lies in
one such disk. Its size is a power of $p$ strictly below
$p^2$, hence at most $p$. Its permutation group is a
$p$-subgroup of $S_p$, so $H'$ fixes $y$. This deals with
all deep levels together.

## 6. Counting rounds and forcing a target [proof-review]

One initial derived step fixes roots of unity. By §§3–4,
at most $3D^2$ further steps can have both coordinates
moving with shallow minimum. At most one terminal step
is needed for either a fixed $w$ or a deep minimum. Once
$y$ is fixed, one more step fixes the original $z$, since
$\sigma z/z$ is now a root of unity. Thus
$P_K^{(3D^2+3)}$ fixes every root. This gives 15 and
$12d^4+3$ respectively. No independence between roots,
and no restriction on the ramification of $K$, was used.

Take $p>k$ also satisfying the local theorem and fix an
embedding at $p$. If a subgroup of absolute wild inertia
fixes the previous number field then it fixes every step
of degree at most $k$, by orbit size. It lies in wild
inertia over the completion of that field, by the residue
action and the pro-$p$ property. Thus $l$ additional derived
steps fix an entire parallel round of the indicated roots,
where $l$ is the local bound. Induction shows that
$P_{\mathbb Q_p}^{(rl)}$ fixes the result of the construction.
The argument also fixes **all global conjugates** of the
result, by applying it separately to each conjugate tower
inside $\overline{\mathbb Q}_p$. This last point matters
when acquiring only one prescribed real root.

For completeness, choose an integer $b>2^{rl+1}$ and let
$K_*$ be unramified of degree $b$ over $\mathbb Q_p$.
It does not contain $\mu_p$, since a primitive $p$th root
has distance $B$ from 1. By the local theorem of Shafarevich
([Benois, Theorem 2.3.3(i)](https://www.math.u-bordeaux.fr/~dbenoua/Documents/p-adic-Hodge-final.pdf#page=23))
its maximal pro-$p$ Galois group is free of rank $b+1$.
Consequently there is a Galois extension $L/K_*$ with group
$U_b$ of upper unitriangular matrices over $\mathbb F_p$.
The $b-1$ adjacent elementary matrices generate this group.
Its $j$th derived group contains each elementary matrix
at gap at least $2^j$, by splitting the gap and using
$[I+E_{ia},I+E_{ak}]=I+E_{ik}$ for $i<a<k$.
In particular $U_b^{(rl+1)}$ is nontrivial. The image of
$P_{\mathbb Q_p}=P_{K_*}$ in $U_b$ contains $U_b'$ since
the residue quotient is cyclic and the inertia is a
$p$-group. Its derived length exceeds $rl$.

Use the minimal polynomial over $\mathbb Q_p$ of a primitive
element of $L$, and add distinct simple linear factors for
any larger desired degree $N$. All monic polynomials
sufficiently close coefficientwise have splitting fields
containing $L$. Indeed the root near the primitive element
exists by simple-root lifting in $L$ and still generates
$L$ by continuity of the power-basis determinant. Approximate
simultaneously by monic rational polynomials with $N$ simple
real roots and with good reductions of types $(N)$,
$(N-1,1)$ and $(2,1,\ldots,1)$ at three other sufficiently
large primes. As in [Sine Ramification §7](Wall-Sine-Ramification.md),
weak approximation gives infinitely many, and transitivity,
double transitivity and a transposition give $S_N$.
The local splitting field of every such input contradicts
the preceding bound if even one root is obtained. This
proves the global assertion.

## 7. Interpretation for the drawing and exact checks

**Power law against a bounded-degree curve [proof-review].**
The second version has direct scope beyond sines. In
[Defs](../../Pptc/Defs.lean#L249) substitute $x=z^n$ in
$y=a x^{m/n}$ for $x>0$, $n>0$. After an affine change,
both coordinates are linear combinations of $1,z^n,z^m$.
Substitution in any polynomial of total degree at most $d$
over the settings gives (2). Thus a stage can include all
such intersections for fixed $d$ when the substituted
polynomial is nonzero. The origin, when allowed, already
has known coordinates. This includes a rational power law
against a polynomial graph through degree six in an independent
affine frame. The proof does not assume general algebraic
curves can be drawn. It also does not apply this substitution
to two independently transformed power laws of unrestricted
degrees, shared algebraic components or transcendental
auxiliary steps.

**What remains.** Even starting with arbitrarily many radicals
of rational numbers in parallel, arbitrary small-degree steps,
and taking a two-sine equation with algebraic phase factors as
a final extraction only uses boundedly many rounds when those
factors are in the preceding field. This route to a universal
construction is **closed in scope**. The number of rounds may
grow with the input in a proof about $P_{\rm Alg}$. For example,
iterated radicals alone can prepare arbitrary finite solvable
local extensions. The present test gives no obstruction once
the preparatory field can realize the full prescribed local
splitting field. No claim about the squarefree-discriminant
target follows.

[WALL_wild_sine.py](scripts/WALL_wild_sine.py) [exact] checks
all 255 nonempty reduced supports in bidegree $(2,2)$ without
constant term at $p=29$. The rank of restriction to a line
with both coordinates nonzero equals the number of occupied
total degrees. A formal family of weights attains four corners.
It checks 32 primitive row completions at $d=3$, and 1,506
comparisons involving nearest-root sums and the next radius
for $q=1,3,31$. The two sine residue multisets and one with
multiplicities $7,4,2$ pass the monic recurrence comparison
through exponent $29^3$. These verify finite identities only.
The subgroup argument in §§3–4 and its application in §6
are the main steps for independent review.
