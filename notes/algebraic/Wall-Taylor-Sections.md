# Sections and descent along the totally real solvable tower

2026-12-29 UTC · Codex · Front 4 · [proof-review]

## 1. What the section claim would have to do

Write $T=\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}\subset L$.
In the [Taylor route](../../Pptc/Algebraic/Trinomial/TaylorHypothesis.lean),
points over $T$ on the appropriate open lifts would give all the
desired roots. This route works independently of elliptic division
and of the offset equations. The [Lean] part is the implication
from the lift hypotheses. It does not establish existence.

**Uniform test.** For a smooth geometrically integral curve $U/k$,
$k\subset T$ a number field, with points at all real places, try to
produce a global point by splitting the arithmetic fundamental group
over $T$ and descending to a number field. If all the finite tests
require only one field, [finite descent](Wall-Section-Descent.md#4-what-the-section-claim-would-change)
on the proper model of genus at least two could recover a point under
the classical section conjecture, with fixed local exclusions for
the boundary. If the field must grow even on compatible data,
that inference fails. We test both the split homomorphism and the
local points. No instance computation is involved.

The [proper](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L29493-L29501)
and [open and birational](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L35066-L35102)
statements quantify over number fields. The following results do
not assume those claims.

**Results [proof-review].**

* There are full birational sections over $T$ with freely chosen
  real behavior as in §2. Some have finite projections requiring
  fields of unbounded degree. This concerns the birational group.
* For **each** bound $B$, one finite $K$, $k\subseteq K\subset T$,
  admits an adelic point of $U_K$ surviving **all** finite étale
  torsors of order at most $B$ over $K$, including nonabelian ones.
  We may prescribe the real points and points at any finite list
  of finite places of $k$ where they exist, using their base changes.
  No rational divisor class is assumed.
* Even keeping a whole adelic tuple fixed can force the degree of
  the field to grow. Section 4 gives a quantitative example on
  every pointed smooth projective curve of positive genus.

Compare [P2′ §§4–5](P2prime.md), which treats abelian descent,
and [offset descent](Wall-Section-Descent.md), which varies the
local points near a rational puncture over a fixed field.

## 2. Sections over the infinite field

Write $G_F$ for the absolute Galois group. We use
[Haran, Proposition 2.3 and Corollary 6.2](https://www.tau.ac.il/~haran/Papers/closed_subgp_invs.pdf#page=5).
Since $T(i)$ contains all roots of unity (use both sines and cosines),
it contains $\mathbb Q^{\rm ab}$. Thus $G_T$ is real projective.
For a map $G_T\to A$ to a finite group killing no involution, and
a finite surjection $D\to A$, the lift to $D$ can send all involutions
into a specified conjugacy-stable set of involutions provided their
images in $A$ are covered.

**Lifting lemma.** Suppose we choose, continuously in the space of
orderings, one extension of each ordering of $T$ to $T(U)$. There is
a continuous section of $H=G_{T(U)}\to G=G_T$ inducing these choices.

Here are details about compatibility, since unrelated finite solutions
would be insufficient. By Artin–Schreier, orderings correspond to
conjugacy classes of involutions. Let $C\subset H$ consist of the
chosen classes. It is compact by continuity (the sign of each element
is read on its square root). It maps onto the involutions of $G$.
Over each involution $g$ the fibre in $C$ is one orbit of $N=\ker(H\to G)$:
the centralizer of $g$ is $\langle g\rangle$, and multiplying a
conjugator by the source involution if necessary puts it in $N$.

Take a descending cofinal sequence of open normal subgroups $V_j$
of $H$, starting with $H$. The fields are countable. Set
$H_j=H/(N\cap V_j)$ and let $C_j$ be the image of $C$. Each $H_j$
has finite kernel over $G$. On involutions over involutions, $C_j$
is clopen. Indeed if excluded lifts converge to an allowed lift,
take allowed lifts over the same sequence of images in $G$ and pass
to a convergent subsequence. Its limit is conjugate to the first
limit by one element of the finite kernel. After this conjugation
the lifts eventually coincide, since their ratios lie in that kernel.
This contradicts exclusion.

Starting with the identity on $G$, lift a section $s_j:G\to H_j$
respecting $C_j$ to $H_{j+1}$. Pull $H_{j+1}\to H_j$ back along
$s_j$, obtaining $D'\to G$ with finite kernel. The allowed involutions
in $D'$ are clopen among those over involutions, and cover them by
the definition of $C_j$. Choose an open normal subgroup $W$ of $D'$
missing the nonidentity kernel elements, separating the two compact
sets of allowed and excluded lifts in the finite quotient, and mapping
into $G_{T(i)}$. Put $A=G/\mathrm{im}(W)$ and $D=D'/W$.
Then $D'=G\times_A D$. Haran's finite lifting property applied to
the images of the allowed involutions gives the required lift.
The inverse limit is the desired section since $C$ is closed.

**Choices.** For each real place of $k$ take any small real arc on
$U$ with a nonconstant $k$-rational function $t$ as local coordinate.
Evaluating at a point with transcendental $t$ embeds $T(U)$ into
$\mathbb R$ for each real embedding of $T$ above that place. Constant
choices on each such set of embeddings are continuous in the ordering
topology. More generally vary $t$ continuously through transcendental
values on that arc. For each nonzero rational function only finitely
many algebraic coefficients are involved, and its zeros and poles have
algebraic coordinates, so its sign is locally constant.

**The point conclusion can actually fail for these sections.** A
section with even one such transcendental real evaluation cannot
stabilize a geometric valuation above a $T$-rational point $P$ of
the smooth completion. Indeed if it did, the sign of $t-a$ for each
rational $a\ne t(P)$ would agree with the sign of $t(P)-a$ in the
chosen real embedding, whenever $t$ is regular at $P$. A square root
of this unit reduces to one of two distinct roots in the residue
field, and its sign character on the involution therefore agrees with
the residue character. The rational cuts would make the transcendental
evaluation equal to the algebraic $t(P)$. At a pole use $1/t$ instead.
This disproves the naive extension of the **birational** point
conclusion to $T$, even for constant choices above each place. It
does not preclude other sections arising from points and does not
contradict a claim for number fields.

**Failure of finite descent for a single section.** Already for
$k=\mathbb Q$, choose a Cantor set of transcendental values inside the
coordinate interval. Construct it by choosing two disjoint closed
subintervals at each stage, with diameters tending to zero, avoiding
the first $m$ real algebraic numbers at stage $m$. Index the branches
by the signs of the images of $\sqrt{p_1},\sqrt{p_2},\ldots$ for distinct
rational primes. These lie in $T$ and every sign pattern occurs.
The resulting section records the first $m$ signs in its action on
the finitely many square roots $\sqrt{t-a}$ for rational separators
$a$ between the stage-$m$ intervals.

If even this finite projection extends to a homomorphism from $G_K$,
$\mathbb Q\subseteq K\subset T$ finite, then embeddings of $T$ agreeing
on $K$ have identical first $m$ signs. Indeed their involutions are
conjugate in $G_K$, and these characters have abelian target. Hence
$K$ contains all the first $m$ square roots and $2^m$ divides
$[K:\mathbb Q]$. Each finite projection separately extends to an
open subgroup by continuity (factor through a finite quotient of
$G_{\mathbb Q}$ restricted to $G_T$). No one number field works.
The functions used here introduce moving punctures. This argument
alone says nothing about the projection to a fixed proper curve.

## 3. All bounded tests simultaneously over a finite field extension

Choose the constant real evaluations of §2. For a prescribed real point take
the evaluation in its connected component. The birational section
projects to a section of the arithmetic fundamental group over $T$.
At the real places the evaluation gives the usual point section,
up to geometric conjugacy. This follows by base change to $\mathbb R$
and taking the fibre functor at the evaluation point. On a connected
component the fibre classes of finite étale torsors are constant.

Let $\Delta=\pi_1(U_{\bar k})$. This group is topologically finitely
generated by comparison with the punctured compact Riemann surface.
Let $R_B$ be the intersection of the kernels of all continuous maps
from $\Delta$ to groups of order at most $B$. It is characteristic
and open, since there are finitely many maps to representatives of
the finitely many groups. Thus
\[
  1\to D_B=\Delta/R_B\to \Pi_B=\pi_1(U_k)/R_B\to G_k\to 1
\]
has finite kernel. The section over $G_T$ at this level extends over
some $G_{k_0}$ with $k_0\subset T$ finite over $k$. Indeed choose an
open normal subgroup of $\Pi_B$ disjoint from the nonidentity elements
of $D_B$. As in §2 this gives a pullback from finite groups. The
finite homomorphism on $G_T$ extends to $G_T V$ for a sufficiently
small open normal $V\subset G_k$ by sending $V$ to the identity.
Take $V$ also in the kernel of the finite base quotient.
All involutions of $G_k$ already lie in $G_T$ by total reality,
so this retains the prescribed real restrictions.

Over $k_0$ the complement defines a geometrically connected finite
étale cover $Y\to U_{k_0}$ with geometric fibre $D_B$, acted on
regularly by $D_B$. The real points prescribed above lift to $Y$,
since their sections are conjugate into the complement. At almost
every finite place $Y$ has integral points by good reduction, the
Weil bound on its smooth completion and Hensel lifting. At each
remaining place a finite local extension supplies a point. At a
prescribed finite place use an extension splitting the chosen fibre.

All these extensions can be included at every place above the
specified places in a totally real solvable tower over $k_0$.
Take local normal closures, whose groups are solvable by the
wild inertia, tame inertia and residue filtration. Realize their
cyclic prime-degree steps successively using
[Grunwald–Wang](https://arxiv.org/pdf/1401.0389#page=6) with all
real places split. The exceptional case cannot occur in prime degree.
At each step prescribe the corresponding base-changed local step at
every place above the original place, omitting trivial steps. The
normal closure over $\mathbb Q$ stays solvable and totally real.
This gives $K\subset T$ and an adele on $Y_K$.

Its image $x$ on $U_K$ passes every claimed test. In detail, choose
a geometric fibre point of a torsor under a finite étale $K$-group
$A$ of order at most $B$. Its cocycle on $\pi_1(U_K)$ restricts to
a homomorphism on $\Delta$, hence factors through the indicated
quotient. Restricting the cocycle to the complement over $G_K$
gives a global class in $H^1(K,A)$. Each $x_w$ lifts to $Y_K$, so
its local section lies up to geometric conjugacy in that complement
at this level. Therefore its fibre has the localization of the
global class, exactly the condition for a simultaneous adelic lift
to the corresponding twist. This works even for tests first defined
over $K$. See [Harari–Stix](https://arxiv.org/abs/1005.1302) for the
section and finite descent correspondence.

**Corollary for (MS-C) [proof-review].** Let $F$ be any of
$L,M,M_8,P_{\rm Alg}$ and $U$ a smooth geometrically integral
curve over a number field $k\subset F$ having a point under the
chosen real embedding. The same bounded-test conclusion holds
over some number field $K\subset F$. In fact we can use a single
quadratic preparation followed by compositum with subfields of $T$.

By weak approximation choose $a\in k$ positive at the chosen place
and negative at all other real places. Take $k'=k(\sqrt a)\subset F$.
All its real places now see the given curve. Replace $T$ in the
lifting argument by $k'T$. Haran's criterion still applies, and
every involution of $G_{k'}$ fixes $T$. The intermediate field
$k_0$ now lies in $k'T$. For the finite local steps above $p$, take
one finite Galois extension of $\mathbb Q_p$ containing the normal
closures of all the local fields required above $p$. It has solvable
group. Run the prime-degree construction starting at $\mathbb Q$,
then compose with $k_0$. All completions at the relevant primes
contain the required extensions, and the new constants lie in
$k'T\subset F$. Complex places impose no conditions. Enlarging to
$k'$ times a finite subfield of $T$ if necessary preserves the
lift to $Y$, and hence the conclusion even for newly defined tests.
For curves over $F$ the data of the curve descend to such a $k$.
This asserts no point over $F$ and uses no trinomials beyond the
availability of square roots.

## 4. Keeping all local coordinates fixed still allows degree growth

Let $X/k$ be smooth projective geometrically integral of genus $g\ge1$
with $O\in X(k)$. At a place $v\mid p$ choose $x_v$ so that
$Q=[x_v-O]\in J(k_v)$ is nontorsion, where $J$ is its Jacobian.
This is possible even arbitrarily near $O$ by the local parameter,
injectivity of Abel–Jacobi and finiteness of local torsion. Set
$x_w=O$ at every other place. For each $B$ the **same** tuple
base changed to some $K\subset T$ passes all tests of §3. Simply
use the complement defined by $O$ and split the fibre above $x_v$
locally as in §3. The other local lifts already exist.

Conversely, if over any finite $K/k$ the tuple passes the single test
obtained by pulling $[p^m]:J\to J$ back along $X\to J$, then
\[
                 v_p([K:k])\ \ge\ m-C(X,k,v,Q).
\]
Indeed a global class in $H^1(K,J[p^m])$ gives the local Kummer
classes. Its corestriction $c$ to $k$ is zero away from $v$ and
has value $\delta([K:k]Q)$ at $v$ by restriction–corestriction.
On $G_{k(J[p^m])}$ it is a homomorphism zero at almost all places,
so it vanishes by Chebotarev. Thus $c$ inflates from the Galois
image on $J[p^m]$.

By [Bogomolov's homothety theorem](https://arxiv.org/pdf/1001.3424#page=8)
the image on the Tate module contains a scalar $u\ne1$, fixed as
$m$ varies. Comparing the cocycle at $u\sigma$ and $\sigma u$
shows $(u-1)c=0$. Put $a=v_p(u-1)$. Then
$p^a[K:k]Q\in p^m J(k_v)$. In the free $\mathbb Z_p$ part of the
pro-$p$ completion of $J(k_v)$ the image of $Q$ has finite divisibility
$b$, since a finite-index open subgroup is a $p$-adic lattice.
This proves the inequality with $C=a+b$. The test has order $p^{2gm}$.

For the proper models of the [offset curves](Wall-Section-Descent.md)
one may take $O$ at infinity and $x_v$ affine. This particular tuple
is on the **proper** model. The obstruction concerns realizing the
specified tuple, and does not rule out another tuple or a global point.

## 5. Consequence for the wall

This separates two tasks on Taylor's route. Establishing bounded
descent over growing totally real solvable fields is automatic for
these curves. Turning it into a point by the number-field section
conjecture would require control at unbounded levels over one field.
The section in §2 and tuple in §4 show independently why the field
cannot simply be frozen. No argument excludes finding better sections,
constructing points directly, or using auxiliary fields outside $T$.
Taylor's question and real closedness for $M,M_8,P_{\rm Alg}$ remain
open. No Lean assertion is made for §§2–4.
