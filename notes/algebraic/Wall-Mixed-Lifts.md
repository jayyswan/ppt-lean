# A number-field section that fails at the next abelian layer

2026-12-30 UTC · Codex · Front 4 · [proof-review] except for the indicated finite checks

## 1. Test and result

Can we choose sections through mixed layers over one number field by
matching local points, then extend the choice or improve it after
restriction to Taylor's field? This is the lifting test from the
[inspection plan](PLAN-gln-sections.md). The distinction from
[Proper sections, Theorem B](Wall-Proper-Sections.md) is **which
choice is fixed**. Here the entire lower section is defined over
the starting number field. We rule out *every* bounded-orbit full
lift of its restriction, even if we can change all the subsequent
choices.

Let $k\subset T=\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}$ be a
number field. Take **any** smooth proper geometrically connected
$X/k$ of genus $g\ge2$ with $O\in X(k)$. Write $\Pi=\pi_1(X/k)$,
$\Delta=\pi_1(X_{\bar k})$ and use the point section $s_O$ to
identify $\Pi=\Delta\rtimes G_k$. All groups, maps and generated
subgroups are profinite, continuous and closed as appropriate.
A finite level keeps the full $G_k$ and has finite geometric kernel.

Fix $d\ge0$. Let $U\triangleleft\Pi$ be the intersection in $\Delta$
of the kernels of all finite geometric quotients that have
nonsolvable length at most $d$, are perfect, or have no $A_5$
composition factor.
Include any further fixed finite list, taking all conjugates. As in
[Proper sections §5](Wall-Proper-Sections.md), length counts the
nonabelian semisimple layers in a shortest such series with solvable
layers allowed for free. Let $V\subset U$ be the intersection of
kernels of all maps from $U$ to finite groups having only $A_5$
composition factors. It is characteristic in $U$. Thus $\Pi/V$
includes **arbitrary towers of $A_5$ factors above the old data**.
Write $\Phi_2(W)=\overline{[W,W]W^2}$.

**Theorem [proof-review, §§2–5].** Given any finite set $S$ of
places including the archimedean ones, there is a section $t$ of
$\Pi/V\to G_k$ with the following properties.

1. It is $s_O$ modulo $U$ and is conjugate to $s_O$ at every place
   of $S$ by elements of $U/V$. At each finite level its classes
   come from local points at cofinitely many places. Infinitely
   many places fail for the whole system.
2. No number field $k\subseteq F\subset T$ admits a section of
   $\Pi/\Phi_2(V)$ over $G_F$ whose projection to $\Pi/V$ agrees
   up to geometric conjugacy with $t$ **on $G_T$**. The kernel of
   this one further map is abelian of exponent two.
3. There *are* full lifts over $T$. Every such lift has unbounded
   finite-level Galois orbit sizes. Each finite geometric projection
   separately extends to some finite stage in $T$.

In fact the sections satisfying all three conclusions contain a
dense countable intersection of open sets among the section maps
agreeing with $s_O$ modulo $U$ and matching it at $S$ up to
$U/V$-conjugacy. The topology fixes maps at finitely many levels.
Different places and local points are allowed at different finite
levels in the cofinite assertion. A common cofinite set would be
stronger. No absence of points is asserted. The point $O$ itself
provides a successful choice.

**Tests set before computation.** For the exchange of two $A_5$
factors, test generation and the noncommutation of *all* pairs of
lifts of independent Klein four generators in the double cover.
Check the opposite residue class as a control. Check the loss of
a factor two in the surface count at its lower endpoint and the
small-order exception in the [puncture test](Wall-gln-Internals.md).
Any failure would invalidate the corresponding proof step or its
claimed scope. These checks concern a uniform argument, with a
one-hour limit. No curve search.

## 2. Where an abelian obstruction can enter

At a finite level with geometric group $H=\Delta/N'$, write
$E_H=\Pi/N'$. Given a section $u$, the first square for the relative
mod-two homology of its cover is

\[
\begin{array}{ccc}
 & & E^+=\Pi/\Phi_2(N')\\
 & \nearrow_{\widetilde u} & \downarrow\\
 G_k & \xrightarrow{\ u\ } & E_H .
\end{array}
\]

The kernel $A=N'/\Phi_2(N')$ has the action induced by conjugating
by lifts of $u$, independent of the lifts since $A$ is abelian.
For a lift to exist the pulled-back class in $H^2(G_k,A_u)$
must vanish. Indeed the
multiplication defects of any continuous set lift form its cocycle
(use an open normal subgroup missing the finite kernel for local
sheets). Changing the lift adds a coboundary. If the class vanishes,
choices modulo $A$-conjugacy form a torsor under $H^1(G_k,A_u)$.

For the first mixed example take $H=(A_5\times A_5)\rtimes C_2$
with exchange. A geometric surface group of genus at least two
surjects onto it. Send two handle generators to the swap and
$(a,b)$ with $a=(123), b=(12345)$, and their partners and all
other generators to $1$. Powers isolate $a,b$ in separate slots,
and swapping gives both in each. On the inverse image of the base
$A_5^2$ the first coordinate lifts to $\mathrm{SL}_2(5)$, by making
the same assignment in the wreath product of double covers.
This is a geometric example. We arrange arithmetic normality below.

Here is the local obstruction used throughout. Over a finite place
of odd residue size $q\equiv1\bmod4$, prescribe in one slot a
biquadratic character with image a Klein four group in
$A_5\simeq\mathrm{PSL}_2(5)$. Take the unramified quadratic
extension and the square root of a uniformizer. Its lift to
$\mathrm{SL}_2(5)$ would land in $Q_8$. Indeed the only nonidentity
involution upstairs is $-1$ by diagonalization, and each noncentral
lift of an involution squares to $-1$. Hence lifts of distinct
nontrivial elements of this Klein four group anticommute.

Wild inertia dies in this 2-group. For tame inertia $\tau$ and an
arithmetic Frobenius $\sigma$ the relation
$\sigma\tau\sigma^{-1}=\tau^q$ follows from the
[cyclotomic action on tame inertia, Prop. 0.59](https://math.stanford.edu/~conrad/252Page/handouts/galoisrep.pdf#page=29).
Their images downstairs are independent. Upstairs conjugation
inverts the order-four inertia image, whereas its $q$-th power
is itself. This contradiction detects a nonzero class already
after mapping the abelian kernel to $C_2$.

## 3. A fresh mixed quotient inside any prescribed neighborhood

Start with any section matching $s_O$ modulo $U$ and at $S$ as
above, for instance $s_O$ itself. Retain its values modulo $U$ and at a
finite list of levels of $\Pi/V$. Combine the list into one
$\Pi/W$ with $V\le W\le\Delta$, $W$ open in $\Delta$. Put
$U'=U\cap W$. We construct a new quotient
\[
   H=\Delta/N'\longrightarrow B=\Delta/N,\qquad
   D=N/N'=A_5^\Omega,\qquad U'\twoheadrightarrow D.       \tag{1}
\]
We will also need one coordinate $f:N\to A_5$ lifting to a map
$\hat f:N\to\mathrm{SL}_2(5)$.

Start with $\Delta^{\rm ab}/2^r$ large and iterate
[Proper sections §5.1](Wall-Proper-Sections.md) with $m=5$
exactly $d$ times. This gives $B$ of length $d$ with a nontrivial
abelian quotient. Choose $r$ so $|B|\ge11$ exceeds all orders in
the extra list defining $U$ and $|\Delta/W|$. Then $U\subset N$.

For the last step make the following modification to that proof.
The surface group $N$ has genus $h=1+|B|(g-1)\ge12$. Write
$b=\lfloor h/2\rfloor$ and $a=60$. Use the same $a^{2b-2}$ lists
of $b$ handle pairs, with the first generating pair fixed. Sort
them by the product of their **lifted** commutators in the group
of order $2a$. The choice of signs of lifts does not matter.
Two lists in the same bin give a liftable epimorphism by reversing
the second and swapping its pairs. Pad by a trivial handle if
needed. The resulting ordered pairs give distinct maps to $A_5$.
Cauchy–Schwarz gives at least $a^{4b-5}/2$ such maps.

As in §5.1 there are at most $(h-1)(2a)^{h+1}$ maps whose kernel
is stabilized by a nonidentity element of $B$. For each such
element the map extends by conjugation to $S_5$ on a surface
group of genus at most $1+(h-1)/2$. The strict inequality
$a^{h-8}>2(h-1)2^{h+1}$ holds at $h=12$ and persists by ratios.
Thus we can take $f$ with a free $B$-orbit of kernels.

Intersect the whole finite $\Pi$-orbit $\Omega$ of its kernel
to get $N'$. Distinct kernels give the full product $D$ by
simplicity, and $B$ acts freely on the labels. In particular
$C_H(D)=1$. To see the last surjection in (1), the image of
$U'$ is either trivial or all of $D$, by normality and
$\Pi$-transitivity. In the trivial case keep just one $B$-orbit
of factors in $H$, obtaining a quotient $Q$ of $\Delta/U'$.
Its unique minimal normal subgroup is that orbit product, with
trivial centralizer. By compactness $Q$ factors through a finite
subdirect product of the defining groups for $U'$.
The two projection kernels of a subdirect product commute, so
their images cannot both contain this nonabelian minimal normal
subgroup. Induction forces a surjection from one coordinate.
This is impossible by length $d+1$, the abelian quotient, the
$A_5$ factor or order, respectively
([Proper sections §5.2](Wall-Proper-Sections.md)).
Since $U$ maps into $D$, its normal image there is a product
of $A_5$ factors. Thus $V\subset N'$.

## 4. One prescribed failure, even after changing the descent

Fix any number field $k\subseteq F\subset T$. Choose a finite
Galois $C/k$ containing $F,i$ and trivializing the action via
$s_O$ on $\Delta/\Phi_2(N')$. This is a finite group by finite
generation. The field $C$ only selects primes. It contains $i$
and its normal closure need not be solvable.

At a new place $v$ of $k$ outside $S$, of residue characteristic
$>5$ splitting completely in $C$, prescribe the homomorphism
of §2 in the $f$ slot of $D$, trivial elsewhere. The residue
size is $1\bmod4$. At two more such split places **per slot**
prescribe unramified homomorphisms sending Frobenius to elements
of orders three and five respectively in just that slot.
At $S$ prescribe the trivial class. Chebotarev supplies the places.

These are local classes for the $G_k$-form of $D$ defined by
$s_O$. They are simultaneously realized by a continuous cocycle
$z:G_k\to D$ by [Boughattas–Neftin, Thm. 5.1](https://www.normalesup.org/~boughatt/en/articles/BM.pdf#page=17).
As detailed in [Proper sections §3](Wall-Proper-Sections.md),
on a rational chart of the strongly versal torsor each prescribed
local class occurs on a nonempty open set in the local topology.
Use weak approximation. At split places the ambiguity is inner
conjugation in each slot. Put $u=z s_O$ in $E_H$.

**Rigidity after restriction.** On $G_C$, $z$ is a homomorphism
onto $D$. Indeed each slot separately contains elements of orders
three and five supported there. No proper subgroup of $A_5$ has
order divisible by 15 (order 30 contradicts simplicity and order
15 would be cyclic). The image of $G_C\cap G_T$ is still $D$,
since $T/k$ is prosolvable and $D$ is perfect. On this intersection
$s_O$ acts trivially on $H$. Hence
\[
                         C_H(u(G_T))=1
\]
by (1). Any section over $G_F$ agreeing with $u$ on $G_T$ must
equal $u|_{G_F}$. For each element of $G_F$ the two images act
identically on $u(G_T)$ by normality, and differ by an element of
$H$. If agreement holds up to conjugacy, first conjugate, lifting
the conjugator to any higher level under consideration.

**Failure.** Over a place of $F$ above $v$ we still have $k_v$.
The point action on the entire finite group $\Delta/\Phi_2(N')$
is trivial there. Thus a lift to $E^+$ would, on dividing by
$s_O$, give a homomorphism into $N/\Phi_2(N')$ since the
projection to $B$ is trivial. Now $\hat f(N')\subset\{\pm1\}$,
so $\hat f$ factors through this group and gives the impossible
local lift of §2. Equivalently, pushing out the local obstruction
along $\hat f|_{N'}$ gives the quaternion obstruction. Hence **even
agreement only on $G_T$** cannot hold for a lift to $E^+$ over
$G_F$. The map $\Pi/\Phi_2(V)\to E^+$ exists since $V\subset N'$.

## 5. One section for all finite fields

The old section modulo $U'$ and $u$ agree modulo $N$ by
construction. Equation (1) gives $U'N'=N$, so
$\Pi/(U'\cap N')=(\Pi/U')\times_{\Pi/N}(\Pi/N')$ via the
natural maps. Thus they give one section.
At $S$, keep the previous conjugator in $U$ and correct its new
coordinate in $D$ using $U'$. This works because $U$ maps into
$D$ and the local cocycle is trivial up to $D$-conjugacy there.

This section extends to $\Pi/V$ preserving the local classes.
Indeed $U/V$ is an inverse limit of groups built by extensions
of $A_5$ (finite subdirect products still have only these factors,
by projection and normality). Descend from $(U'\cap N')/V$ to
$1$ by intersecting with a cofinal sequence of open geometric
levels normal in $\Pi/V$. Each transition has finite kernel with
only $A_5$ factors. Refine by minimal normal subgroups in the
ambient group, each a power of $A_5$. Pull back along the current
section. At $S$ the local point sections give lifts by lifting
the previous conjugators in $U/V$. The splitting and approximation
argument of [Proper sections §3](Wall-Proper-Sections.md) gives
each global step with these local classes. Pass to the limit.
At each prescribed place the sets of possible conjugators in
$U/V$ are nested, closed and nonempty, so a single one works.

For a fixed $F$, the union of the cylinders prescribing one of
the maps $u$ of §4 is therefore open and dense. A cylinder fixes
the whole continuous homomorphism at a finite geometric level.
To intersect these open sets, enumerate the number fields in $T$
containing $k$. At step $j$ retain all previous witness levels
and the first $j$ levels of a cofinal sequence for $\Delta/V$,
then apply §§3–4 to the next field. Also require the witness
place to avoid the first $j$ finite places in a fixed enumeration
(impose this in the corresponding open dense set). The stabilized
projections give a continuous section $t$ in every required open set. Again
use compactness at $S$. This works inside any starting cylinder.
It proves (2) and the density assertion without assuming a finite
number of continuous homomorphisms at any level.

For the cofinite statement in (1), at each fixed level the
preimage of the graph of the section gives a geometrically
connected finite étale cover over $k$. At all but finitely many
places it has local points by good reduction, the Weil bound and
Hensel lifting. Their images have the required class at this
level. The exceptional set can depend on the level. In fact at
each witness place the corresponding $u$ cannot come from a
local point, since such a point would lift to $E^+$.

Finally pull $\Pi$ back over the graph of $t|_{G_T}$ in $\Pi/V$.
For each real place of $k$ fix $c$ and $a\in U/V$ with
$t(c)=a s_O(c)a^{-1}$ modulo $V$. For $c'=g c g^{-1}$,
$g\in G_k$, the corresponding conjugator is
$a'=t(g)a s_O(g)^{-1}\in U/V$. Choose $g$ continuously in $c'$
on each of the finitely many clopen real classes by the open
quotient $G_k\to G_k/C_{G_k}(c)$ and clopen refinement as in
[Proper sections §6](Wall-Proper-Sections.md). Lift $a'$ to $U$
continuously the same way. Conjugating $s_O(c')$ by this lift
gives an involution above $t(c')$. Total reality puts all $c'$
in $G_T$. Restrict these choices to a compact transversal for
$G_T$-conjugacy and take conjugates in the pullback. This gives
one $V$-orbit above each involution, since its centralizer in
$G_T$ is generated by itself. As $T(i)$ contains $\mathbb Q^{\rm ab}$,
[Haran, Prop. 2.3 and Cor. 6.2](https://www.tau.ac.il/~haran/Papers/closed_subgp_invs.pdf#page=5)
and the inverse limit in that same §6 give a full lift.
By [Proper sections §2](Wall-Proper-Sections.md)
each finite projection extends separately. A uniform orbit bound
for any full lift would give a number-field descent, contradicting
(2). This proves (3).

**Scope.** The obstruction concerns extending a chosen lower
section. It defeats an arbitrary continuation even with the
freedom to change its descent. Replacing the lower section is
essential in this example. The proof uses neither the section
conjecture nor a claim of correctness for the external Lean proof.

## 6. Finite controls [exact]

Run [WALL_mixed_lifts.py](scripts/WALL_mixed_lifts.py) with Python 3.
The two generators in §2 give order 7200 and the base has trivial
centralizer. The script identifies the projective matrix group
with $A_5$ by its faithful even action on five Klein four groups.
For the 30 ordered bases and four lifts per basis, the tame
relation holds 0 times at $q\equiv1$ and 120 times at $q\equiv3$
modulo four. The latter is a control for this relation alone.
The count in §3 starts at $12960000>180224$. The script also checks
the peripheral lines for two to five punctures over three prime
fields. The profinite and arithmetic arguments remain [proof-review].
