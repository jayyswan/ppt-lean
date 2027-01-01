# Reading an offset partner at a singular point

## 1. Test and scope

The missing drawing for a prescribed root is a pair of real offset
arcs with settings in $K\subseteq P$ and an isolated intersection
from which the root is recovered. I test the singular partner in
[Partners §11](Wall-Rational-Kernels-Partners.md#L836). Write
$V_b(z)=(z,-b)/\sqrt{z^2+b}$. A sign of a square root can equally
well go into the weight.

* Can a partner with two real lifts supply the intersection by
  itself? If the arcs share a germ this readout fails. If they
  separate, one can dispense with the original curve for finding
  the point. For arbitrary branch degree test whether the two
  sums can combine terms from different square classes over the
  field of the two slopes. Failure would identify a way around
  the smooth decomposition. Success gives a construction with
  fewer terms, or a lower bound on the degree paid to combine them.
* Test Proposition 11.2's axis prediction for a mixed slope
  $s=u+w\sqrt v$ with $uw\ne0$. Try to interpolate both nonzero
  coordinates over the setting field and rule out every axis
  sub-sum. A certified ordinary node would disprove the general
  prediction. Failure leaves open whether the geometry forces
  the missing parity. Then try the same interpolation when the
  quadratic extension of the point field is not multiquadratic
  over the input field. A success would exhibit the mechanism in
  the open case, a failure only tests this source of witnesses.
  The checks concern these uniform assertions and the drawing
  chain (one hour of compute at most). The examples themselves
  have solvable targets.

## 2. A direct readout [proof-review]

Work with finite slopes, positive distinct shifts within each sum
and nonzero weights. Assume $t\ne0$. Write
$$
 Z(t)=\sum_{i=1}^k h_i V_{b_i}(t),\qquad
 W(s)=\operatorname{diag}(a,e)\sum_{j=1}^m k_j V_{\beta_j}(s),
 \qquad ae\ne0 .
$$
All settings belong to $K$. Signs can vary between two drawings
of the same sum. Write $p=Z(t)=W(s)$. A branch at a finite real
slope is given by a choice of the real signed square roots.
Indeed, on the radical curve they are unramified there. The map
to the image is birational. Before the placement the derivative is
$$
 (1,s)\sum_j k_j\beta_j/(s^2+\beta_j)^{3/2}.
$$
It recovers the slope in the function field, and no nontrivial
combination of sign flips fixes the ordinate there, by the distinct
simple zeros of the quadratics. Thus distinct lifts give different
branches. The same proof works for $Z$. This checks the use of
[Double Offsets §1](Wall-Double-Offsets.md#L73) here.

**Two real lifts.** If $W$ has two such lifts above $p$, draw
their two signed sums on small rational slope intervals. Two
different branches of an algebraic curve meet in isolation locally.
Equivalently the normalization is one-to-one away from finitely
many points, and one can take disjoint neighborhoods upstairs
avoiding the other exceptional fibres. The intersection reads
$p$ directly, without drawing $Z$. In particular this works
whenever the real branch field over $K(p)$ has even degree.
A finite separable extension of even degree with a real embedding
has a second real embedding over that same real place, since
nonreal embeddings pair up. All conjugate slopes are finite and
the real radicals are allowed sign choices. A pair of conjugate
lifts need not exhaust the geometric fibre, as §5 shows.

**Drawing details.** Use the guard construction of
[Offset Audit §1](Wall-Offset-Audit.md#L23). On a compact slope
window start with $R V_1$, add each signed term by vertical
scaling, offset and undoing the scaling, then cancel the guard.
The first derivative coordinate of every guarded partial sum
is positive for sufficiently large integer $R$. Hence every
input to an offset is an entire regular simple arc. Windows
can be chosen before drawing, with rational endpoints. The
final removal may create a singularity. The singleton intersection
uses [Defs](../../Pptc/Defs.lean#L112) and the
[inventory](ledger/FRONTS/engines-and-ppt-primitives.md).
Once $p$ is measured one can recover $t$ even on a singular
$Z$ by intersecting its last guarded arc with the radius-$R$
circle about $p$. If that distance were constant locally, the
guarded displacement from $p$ would be normal to $(1,t)$ and
equal by continuity to $R V_1(t)$ throughout, making $Z$ constant.
The displacement ratio gives $t$. The same argument recovers
$s$ before placement. Sign choices and rational isolating windows
never supply unknown coordinates as settings.

## 3. Splitting with no smoothness hypothesis [proof-review]

Set
$$
 X=t^2,\quad Y=s^2,\quad u=s/t,\quad
 R_i=\sqrt{X+b_i},\quad G_j=\sqrt{Y+\beta_j},\quad F=K(X,u).
$$
Use the actual signs. **Group all terms of both curves by the
square classes of their radicands over $F$.** Each group gives a
separate vector equality at the same two slopes. Indeed, after
dividing the first coordinate by $t$, the vectors are
$$
 \frac{h_i}{R_i}(1,-b_i),\qquad
 \frac{k_j}{G_j}(au,-e\beta_j).
$$
Different classes span independent lines over $F$ in the
multiquadratic compositum, by the distinct sign characters.
No reflection law for a chosen branch was assumed.

**The split can be drawn.** A nonempty sum on just one side
equal to zero gives an isolated horizontal-axis cut by its
ordinate. The analytic ordinate cannot vanish identically by
the independent signs over the rational function field. This
reads its slope, hence $p$ from the original sum and the other
slope by §2. If both sides are present, draw the two sub-sums.
At least one such crossing is isolated if the original is isolated
and there are no one-sided groups. Otherwise each pair shares
a germ, which forces the same reparametrization $s=at/e$ in
every group by the tangent slopes. More explicitly, accumulating
intersections must lie on the same irreducible image curve,
and away from finitely many exceptional points the tangents agree.
Continuity gives the slope relation at the limit and the analytic
identity theorem extends each equality in that parameter. Adding
them contradicts isolation. Thus a smaller drawing suffices
whenever more than one group occurs. An axis cut of a proper
subset on either side also suffices on its own.

The same splitting holds for an arbitrary invertible affine
placement if the field is enlarged to $K(t,s)$, putting the
translation in the trivial class. For a linear part with rows
$(a,b),(c,e)$ the common slope relation is
$t=(c+es)/(a+bs)$. The denominator cannot vanish at a shared
finite-slope germ. Constant singleton sides are handled by
cutting a nonconstant coordinate against that constant before
placement. The degree result below uses diagonal placement.

**Cost of keeping the terms together.** Consider a single group
containing all terms. Assume finite algebraic data over $K$,
$K(p)=L_*=K(t,R_1,\ldots,R_k)$ (in particular $p$ smooth on
$Z$ suffices), and independence of $X,X+b_1,\ldots,X+b_k$
modulo squares in $A=K(X)$. Set
$$
 D=A(R_i/R_1:i>1),\quad B=K(Y),\quad N=[A:K],
 \quad r=[F:D],\quad q=[B(X):B],\quad j=[F:B(X)] .
$$
Then
$$
 \boxed{\quad F=D(u)=B(G_i/G_1: i>1),\qquad
 [B:K]=\frac{N\,2^{k-1}r}{qj},\qquad j\le2 .\quad} \tag{1}
$$
Here the $G$ indices run over the partner terms. The number $r$
is at most the number of geometric branches of $W$ at $p$.
In particular (1) applies even if some branches are nonreal.

To prove this, one group gives $R_i/R_1,G_j/R_1\in F$,
so $D\subset F$ and $D(u)=F$. Denote the field of partner
ratios on the right by $D_W$. Each coordinate square of $p$
belongs to both $D$ and $D_W$. The two squares generate $D$,
since $[L_*:D]=4$, $K(p)=L_*$ and adjoining two square roots
has degree at most four. Thus $D\subset D_W$. Both coordinates
are nonzero by independence. Their ratio is $t$ times a nonzero
element of $D$ and also $s$ times one of $D_W$. Hence
$u\in D_W$ and $F=D_W$. Now $u^2=Y/X$ gives $j\le2$, and
$[D:A]=2^{k-1}$ gives the degree formula. Finally, over $D$ the
normalized branch equations are
$$
 a u\sum k_j/w_j=\sum h_i R_1/R_i,\quad
 e\sum k_j\beta_j/w_j=\sum h_i b_i R_1/R_i,\quad
 w_j^2=(Xu^2+\beta_j)/(X+b_1),\qquad w_j=G_j/R_1 .
$$
Every $D$-embedding of $F$ gives a lift by multiplying the
new $u,w_j$ by the original $t,R_1$ respectively. Different
embeddings have distinct $u$. This proves the assertion on $r$.
In particular a genuine quadratic slope extension over $L_*$
at an ordinary node forces $r=2$.

**Symmetric-group bound.** If the normal group of $X$ over
the actual setting field $K$ contains $A_N$ in its natural
action, $N\ge5$, then
$$
 [K(s^2):K]\ \ge\ N\,2^{k-2}.
 \tag{2}
$$
For $r<N-1$ one has $q=1$. In particular a genuine conjugate
node costs at least $N2^{k-1}$, and for a node or a smooth
point the shifts $Y+\beta_i$ occupy **at most two square
classes over $B$ itself**. In the latter assertion any one
class supplies projective witnesses
$(Y+\beta_i)/(Y+\beta_{i_0})\in B^{\times2}$ for its members.

Indeed $F/B$ is multiquadratic by (1). Thus $q$ is a power
of two and all $q$ conjugates of $X$ over $B$ lie in $F$.
In a common normal closure the group fixing $D$ still induces
at least $A_{N-1}$ on the other roots. Each 3-cycle fixing
$X$ has a lift fixing $A$. The fourth power of that lift fixes
$D$ since $D/A$ is multiquadratic, and acts by the same
3-cycle. These generate $A_{N-1}$.
The group fixing $F$ fixes the $q-1$ other specified roots
individually. Its index in the group fixing $D$ is $r$. If
$q>1$ this gives $r\ge N-1$ by transitivity, hence $r\ge q$
unless $q=N$. In that case $N$ is a power of two at least
eight and $r\ge(N-1)!/2\ge q$. This proves (2). When $q=1$,
$[F:B]\le2$, so at most two classes become trivial in $F$,
which gives the assertion about ratios.

**An unbounded number of witnesses in one class.** Keep the
hypotheses of (2) and assume the two irreducible plane images
are distinct. Allow arbitrarily many branches on either curve.
If $H$ is the largest number of partner shifts in a single
square class over $B=K(Y)$, then
$$
 H\ge \frac{m}{2q},\qquad
 \frac{N!}{2(N-q)!}\le Nr\le \frac{k\,m2^m}{2},\qquad
 2^{k-1}\le (m2^m)^2 .                                    \tag{3}
$$
In particular
$$
 \boxed{\displaystyle H\ \ge\ \frac{\log_2(N/8)}{16}} .    \tag{4}
$$
For a smooth partner point or ordinary node the stronger bounds
$H\ge m/2$ and $m2^m\ge2^{(k-1)/2}$ hold. The point of (4)
is uniformity as the numbers of terms and branches both vary.

Indeed all $G_i/G_1$ lie in the multiquadratic field $F/B$
of degree $jq\le2q$. At most $2q$ classes become squares in
that field. The orbit of the ordered $q-1$ other roots in
the preceding group argument has size at least
$(N-1)!/(2(N-q)!)$, since the alternating group has index two.
This proves the first two lower bounds.

The plane degrees are at most $k2^k$ and $m2^m$, by counting
simple poles on the respective radical covers, as in
[Double Offsets §1](Wall-Double-Offsets.md#L73).
There are $N2^{k+1}$ conjugates of $p$. Each contributes at
least $r$ to the intersection count, because each of the $r$
distinct partner lifts is a zero of the pulled-back first
equation on the partner normalization. Conjugation preserves
that count. Bézout gives the upper bound on $Nr$.
For the last inequality use the sign flip of
[Partner Translates §4](Wall-Partner-Translates.md). For fixed
$t$ the $2^k$ sign choices give distinct points by independence.
Flipping the first sign gives $2^{k-1}$ pairs at one fixed
nonzero displacement. All lie on $W$ by conjugacy. A nonzero
translate of the nonlinear irreducible $W$ is distinct from
$W$, so a second application of Bézout proves the bound.
This use of translation needs neither smoothness nor rationality
of $W$.

Finally $m2^m\le 2^{2m}$ gives $k\le 4m+1$ and thus
$Nr\le 2^{4m}$ since $(4m+1)/2\le 2^{2m}$ for $m\ge1$.
At least half of the $q$ factors $N,N-1,\ldots,N-q+1$ are
at least $N/2$. Therefore $4m\ge(q/2)\log_2(N/2)-1$.
Dividing by $8q$ yields (4).

This is a lower bound on **distinct shifts** on one projective
square problem. Taking a reference shift $\beta_0$ in the
largest class gives $H$ distinct $\beta\in K$ with
$(Y+\beta)/(Y+\beta_0)$ a square in $K(Y)$, including $\beta_0$.
It uses no rank heuristic for the weight system. The hypothesis
concerns the group **after** preparation. One cannot use an
$S_N$ group over $\mathbb Q$ without checking it over $K$.
The result quantifies the cost for an unsplit drawing.
It makes no assertion that high-degree shifts are impossible.

## 4. A mixed node over the original base [proof-review, exact]

In [Partners §11.2](Wall-Rational-Kernels-Partners.md#L883),
the inference from $v\in A$ to the axis alternatives overlooks
that $s^2$ can already absorb $\sqrt v$. The involution over
$L_*$ then exchanges two different slope squares. It does
not act by a sign on the slope. The special case
$s\notin L_*,\ s^2\in L_*$ really does give axis cuts.
The quadratic involution negates $s$ and acts by a sign on
each $G_j$. Comparing the two equations shows that the
unchanged radicals contribute zero abscissa in total and the
negated radicals zero ordinate. Describing each surviving
coordinate by a single $Z$-term takes further hypotheses.

Here is a construction of the other case over $\mathbb Q$.
Take $Z=V_1$, $X=2$, $t=\sqrt2$, $p=(t,-1)/\sqrt3$,
$v=5$, and $s=t(1+\sqrt5)$. The point field is
$\mathbb Q(\sqrt2,\sqrt3)$ and the slope generates its
quadratic extension by $\sqrt5$. Use
$$
 G_a=\sqrt3(a+2\sqrt5/(3a)),\qquad
 \beta_a=3a^2+20/(3a^2)-12,\qquad a=2,3,4,5 .
$$
Then $G_a^2=s^2+\beta_a$. The rational weights in order are
$$
 -1301473/34020,\quad5954891/20160,\quad
 -5214943/10206,\quad80683975/326592 .
$$
They solve $W(s)=p$ without any placement. This interpolation
works for any four distinct sufficiently large positive rational
$a$. Indeed put $q=2/3$, $z=a^2$. Multiply each column of
the system for $\sqrt3(W_x/t,-W_y)$ in the basis $1,\sqrt5$
by $(a^4-5q^2)/a$, then by $z$. The four rows evaluate
$$
 z(z-5q),\quad z(z-q),\quad z^2\beta_a,\quad -qz\beta_a .
$$
They span cubics since the first two span $z,z^2$ and the
last two supply the cubic and constant terms. This is an
invertible change of basis from Vandermonde interpolation.
The displayed choice has no nonempty subset with either
coordinate zero, including on the conjugate branch. The
point is an ordinary node by §6. Thus the extension comes
from $A=\mathbb Q$ exactly as required in Proposition 11.2
and neither axis alternative applies.

## 5. Beyond a multiquadratic extension [proof-review, exact]

Let $r_0=\sqrt[4]2$, $T=r_0^2$, $S=1+r_0$. The same eight
rational settings in a projective square problem give two
different branch patterns. The
[certificate](scripts/WALL_partner_nodes.py) gives the eight
vectors $w_i$ in the power basis of $\mathbb Q(r_0)$, with
$$
 w_i^2=e_i(S^2+d_i),\qquad e_i,d_i\in\mathbb Q_{>0},\quad w_i>0 .
$$
These come from the intersection of two quadrics
$w^2\in\langle1,S^2\rangle$. Here is a way to generate points
without solving a quartic. Start with $1,S,T,TS$. Given
points $P,Q$ take the plane spanned by $P,Q,U$, where
$U=1/P$ or $S^2/P$ is independent of $P$ and lies on the
tangent line at $P$. For $w=xP+yQ+U$ reduce the square modulo
$\langle1,S^2\rangle$. Solve the two linear equations for
$xy,y$ with columns $2PQ,2QU$ and right side $-U^2$ in
this quotient. Keep nonsingular systems with $y\ne0$ and
repeat with the new rational points. The script generates all
eight vectors from the four starting points by twelve such
steps and checks the square identities independently.

The eight columns $(S/w_i,d_i/w_i)$ form a rational basis of
$\mathbb Q(r_0)^2$ by exact elimination. For any
$C,D_0\in\mathbb Q(T)$ solve
$$
 \sum_i \lambda_i(S/w_i,d_i/w_i)=(C,D_0)\quad
 \text{over }\mathbb Q.
$$
For any positive rational $a$ the actual partner has
$$
 s=\sqrt a\,S,\quad \beta_i=a d_i,\quad
 k_i=\lambda_i\sqrt{a/(3e_i)},\quad
 W(s)=(\sqrt a\, C,-a D_0)/\sqrt3 .                 \tag{5}
$$
The real signs follow from $G_i=\sqrt{a/e_i}\,w_i$.
The complete setting field needed for the partner is contained in
$K_a=\mathbb Q(\sqrt{3a e_i}:1\le i\le8)\subseteq L\subseteq P$.
Only the rational multiplication table $r_0^4=2$ enters the
linear solve. The two real parameters $\sqrt a(1\pm r_0)$
map to the same point on appropriate sign sheets, by applying
$r_0\mapsto-r_0$ to the equations. If every weight is nonzero
these lifts suffice for the drawing in §2. This is an open
condition on the four rational coordinates of $C,D_0$.

**An ordinary node with two independent first terms.**
Take $a=5$, $t=\sqrt5$, $Z=4V_{43}+8V_{91}$ and
$$
 C=1+T,\qquad D_0=(43+91T)/5 .
$$
This makes (5) exactly $Z(t)$. The setting classes $15e_i$
generate none of the seven nonidentity classes generated by
$2,3,5$ over $\mathbb Q$, checked by enumerating all 256
products. Thus $5,48,96$ are independent over $K_5$, and
$L_*=K_5(\sqrt5,\sqrt3,T)=K_5(p)$ by smoothness of $Z$
checked in §6. The branch field is $L_*(r_0)$, since it
contains the slope and the radicals belong to this field.
The squared half-difference of the slopes is $v=5T$.
This is genuinely outside the base-change case in §11.2.
The field $L_*$ is totally real and has an automorphism
negating $T$ over $K_5$. The extension $L_*(r_0)$ is real
and lacks the nonreal conjugate of $r_0$ over $K_5$, so is
not even normal over $A=K_5$. In particular no alternative
choice of quadratic generator has square in $A$. Both $Z$
terms participate in the same group of §3, since $u=S$
generates $T$ and $G_i/R_1\in K_5(r_0)$. No nonempty subset
of the partner vanishes in either coordinate. The script also
checks that no subset of the drawn terms has the abscissa of
either individual $Z$ term at this crossing.

**Four branches.** Take $a=1$, $C=T$, $D_0=1$ and
$Z=V_1$ at $t=T$. The same check with $3e_i$ excludes
$2,3,6$ from the setting classes. The real slopes $1\pm r_0$
give two branches. Sending $r_0$ to $\pm i r_0$ negates $T$,
so negating the new slope as well brings the abscissa back.
This yields the further slopes $-1\pm i r_0$ over the very
same point. The calculation can be made in the normalized
rational equations for $\lambda_i$ before taking any setting
square roots. Section 6 proves there are exactly four branches
and they are regular with distinct tangents. Only the first
two are used as drawings.

## 6. Checking every branch [exact, proof-review]

Here are details of the [script](scripts/WALL_partner_nodes.py).
It uses Python's standard library. It checks both rational
coordinate equations, all nonempty subset sums, the projective
witnesses and their signs, and the setting-field square classes.
For the branch count consider
$$
 H(z)=\prod_{\epsilon}
 \left(A_0z+B_0+\sum_i\epsilon_i\sqrt{c_i(z^2+d_i)}\right).
$$
The expression is polynomial by signs and has degree at most
$2^m$. It is the signed product of the tangent intercept
conditions. In §4 use $z=s$, $(A_0,B_0)=(\sqrt2,1)$,
$c_i=3k_i^2$, $d_i=\beta_i$. For (5) use $z=s/\sqrt a$,
$(A_0,B_0)=(C,D_0)$ and $c_i=\lambda_i^2/e_i$.
For the two-term $Z$ use the same scaling with $a=5$,
$d_i=43/5,91/5$ and $c_i=48/5,192/5$.

Indeed $sW_x-W_y=\sum_i k_i G_i$ and the derivative of the
right side is $W_x$. At each lift one analytic factor has
both value and derivative zero. Its second derivative is a
nonzero constant times the branch's first velocity coordinate.
No lift at a radical zero gives a finite point because the
shifts are distinct, and at infinity the ordinate is zero,
unlike all targets here. Distinct sign lifts contribute
separately even at a shared slope.

The script evaluates over $\mathbb F_{1009^2}$ at $2^m+1$
distinct arguments with $\sqrt2\mapsto570$, interpolates
over $\mathbb F_{1009}$ and computes the polynomial gcd.
All denominators used for $H$ are units and the leading
degree survives. Hence the modular gcd degree is an **upper**
bound for its characteristic-zero counterpart, for instance
by the Sylvester matrix rank.

| Case | Degree of $H$ | Degree of $\gcd(H,H')$ modulo 1009 |
|---|---:|---:|
| §4 mixed slope | 16 | 2 |
| §5 four branches | 256 | 4 |
| §5 two branches | 256 | 2 |
| §5 first curve with two terms | 4 | 1 |

The exhibited lifts already use the full bound in each case.
Thus every factor at those lifts vanishes to exactly order two,
each lift is regular, and there are no additional lifts. In
particular the real crossings used for the construction are
transverse. The first slope and partner slopes are distinct
at the displayed crossings.

## 7. Consequence for the wall

The extra branches in §5 really can be made with available
settings. The construction solves the interpolation step for
a fixed quartic algebra. It has no source of the eight columns
in a replacement of growing degree. In fact (2) rules out a
bounded-degree partner slope for the independent symmetric
family as $N$ grows under its stated group hypothesis. For
a smooth point or node at least half the shifts must share a
projective class in the partner slope-square field. Even
unbounded branching requires an unbounded number of shifts in
one class by (4) for distinct images. Specially dependent
columns could still suffice.
The examples acquire no new algebraic number for $P$.
Neither real closedness nor a statement about $M$ or $M_8$
follows. The separate rational-curve test is in
[Partner Translates](Wall-Partner-Translates.md).
