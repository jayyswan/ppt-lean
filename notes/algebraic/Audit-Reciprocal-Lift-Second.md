# Reciprocal Lift and the offset endpoint, second audit

2026-12-21 · Codex (GPT-6), separate review session · Front 4 · Full $P$

I checked [Reciprocal Lift](Wall-Reciprocal-Lift.md) §§1–5 and
[Nearby Poles](Wall-Nearby-Poles.md) §§1–3 against their stated
hypotheses. This covers the open checks from
[the earlier audit](Audit-Reciprocal-Lift-4.md). I found no failure
of those theorems. Below I separate the paper checks of existing
arguments [proof-audited] from new proofs in §§3–4 [proof-review].
This was an independent session in the same model family as the
author. There is no human or Lean verification here.

**Uniform test.** Does one proper product actually give a drawing
after reading the smaller helper, and can the whole product force
even one pair relation? A failure of descent or of the offset
endpoint would invalidate the proposed recursion. A positive
answer to the second question for symmetric inputs would supply
the missing relation. The negative test must cover every input and
all pairs, including imprimitive target actions. §§3–4 give an
independent proof by descent and gonality. The separate
[joint variation argument](Wall-Joint-Witness.md) tests the
exceptional choices left by that proof.

## 1. Extension and exclusion, Reciprocal Lift §§1–3 [proof-audited]

**Paper check.** In Lemma 2 use the image sheaf of the two sections.
A nonzero section injects $\mathcal O_C$ into it even at a singularity,
by integrality and torsion freeness. The quotient has length
$\deg A$, at most $d+\delta$ upstairs by the Euler characteristic
of the normalization, or $d$ for a series defined on $C$.
The kernel on the surface is locally free by depth one on the
support. Its dual has Chern classes $C,\deg A$, which meet the
strict inequality of
[Lazarsfeld, Theorem 4.2](https://arxiv.org/pdf/alg-geom/9408011#page=21).
For the instability quotient of class $D$ there is a nonzero
projected section, since the original two sections span off $C$.
Thus $0\le x=C\cdot D/C^2<1/2$. Hodge index gives
$x(1-x)\le b/C^2<2/9$, so $x<1/3$.

With local frame $(-r,1),(z,0)$ for the kernel, the dual columns
are $(-r,z),(1,0)$. Their projections satisfy $a_0=-r a_1$
generically on $C$, and $a_1$ cannot vanish there as both would
then vanish and $C\cdot(D-C)<0$. The lift has no pole component
$C$. The strict bound matters twice. Three pole divisors have total
intersection $<C^2$, forcing additivity by vanishing along $C$.
For a finite basis, outside a finite union of proper linear
subspaces a linear combination has the largest pole order at every
prime pole simultaneously. Additivity makes this combination
another small lift. Hence the *maximum* divisor has the same
bound, and evaluating quadrics uses at most twice this divisor.
Uniqueness gives descent. No base point freeness on the surface
is needed.

In Lemma 3 the resultant argument counts each vanishing row even
at a repeated root of a special fibre. Evaluations at the distinct
vanishing slots extend to a row basis and a zero of order $e$
in a coordinate gives a common factor of order at least $2e-1$
in that row. The remaining degree after removing fixed factors
is 1 or 2. This gives $g-1\ge(n-8)d/4$ as claimed. A curve image
of the ambient smooth complete intersection is impossible since
blowing up points preserves irregularity zero.

For the surface image, the relevant quotient of $H^2(1)$ is by
**all geometric divisor classes**, not just the classes defined
over the base. This is why nonsplit blow-up centres cause no
problem. The projection formula gives injectivity modulo divisors
even when the mapping degree is even, since the coefficients are
$\mathbb Q_2$. On each plane stratum one surviving coordinate
normalizes the signs. The other signs act by translations over
the base, with no permutation of the surviving labels. Powers of
the augmentation ideal in the mod-two regular representation
therefore have trivial successive quotients. Excision for a split
line arrangement and then for its inverse images preserves the
property of having only trivial composition factors. Reduction of
integral cohomology modulo two injects into mod-two cohomology.
The free lattice modulo two is a quotient of that reduction, and
the successive congruence kernels are 2-groups. These steps justify
the pro-2 assertion.

On the target a squarefree numerator complementary to six slots
has degree $n-6$. Its residue is nonzero on the torus by adjunction,
and the volume form supplies the missing product of signs. The
rational sign projectors preserve the divisor subspace, so Hodge
type $(2,0)$ survives in the quotient by comparison. Six-subsets
are **distinct** characters of the sign group modulo common sign.
Even cardinality makes a character descend, without identifying
complementary subsets. The faithful permutation of these spaces
would give a non-2 quotient. This proves the contradiction.

Finally $C^2=(m-1)A$ and $2p_a-2=(2m-7)A$ give the strict
$2/9$ bound at $n=26$ for every finite $m$. For a map only on
the normalization the cost $\delta$ in $b$ must be restored.
Combining $d+\delta\ge 2C^2/9$ with the genus estimate gives
$(n-12)\delta\ge(2(n-8)(m-1)/9-4m+14)A$. At $n=26$ the right
side is $10A$. Thus the statement about morphisms on a whole
integral section does not exclude all singular normalizations
or all components.

## 2. Theorem 4 and its endpoint [proof-audited]

**Discriminant check left open in the first audit.** At the
generic double-root divisor of $G$ all values at the fixed support
of $H$ are units. Square roots modulo $H$ form an étale choice
there, since their derivatives $2W$ are units even in each
truncated local algebra. For each choice set
$$
     D=HL^2+2WL+(W^2-G)/H,\qquad R=HL+W.
$$
At $H(a)=0$, $D(a)$ has nonzero coefficient $2W(a)$ on $L(a)$.
At a zero of $G$ off $H$ avoid $R=0$. Elsewhere $D(x)=0$
forces $R(x)$ to be one of two nonzero values. Then $D'(x)=0$
fixes $L'(x)$ because its coefficient is $2R(x)$. Evaluation
and derivative on the free lower coefficients of the monic
$L$ are independent. Varying $x$ recovers only one dimension.
Thus for general $L$ no double zero occurs, and avoidance of $0,-1$
costs only finitely many further exclusions. This works for each
of the finitely many choices of $W$. Ordering $D$ and taking both
square roots per slot are consequently unramified at the generic
divisor, also after normal closure. The intersection with the
generic splitting field of $G$ is a normal quotient killing a
transposition, hence trivial. This validates the geometric $S_k$
step before Hilbert specialization with $N$ adjoined.

The top matching, sign construction, norm identities and odd
cancellation agree with [the first audit §1](Audit-Reciprocal-Lift-4.md).
In particular the small real perturbation makes $D$ negative at
the roots of $H$ by the **linear** term in the perturbation.
Double roots of $H$ require value and derivative matching. The
$2r+p+2e=n$ disjoint sign changes certify all slots. This
provides an open box, without assuming any numerical evaluation
is available as a drawing constant.

**Nearby Poles Theorem 1.** Restoring the constant column, put
$e=z-t_i$ and $\delta=c-t_i$. The moving row entries are
$\delta/e^2+1/e$ and $-2\delta/e^3-1/e^2$. Expanding
$vM'-v'M$ gives $2\delta M_0$, $M_0+3\delta M_1$,
$2M_1+4\delta M_2$. If the first two vanish identically then
$M_0=M_1=0$. Hence even the last possible leading coefficient
is divisible by $c-t_i$. Constancy of the determinant ratio
would force a polynomial of degree $n-1$ over $F$ to vanish
at a degree-$n$ element. This is impossible.

The first $n-3$ fixed columns give rank at most two for the
difference. The first pole column differentiates into the second,
so the derivative has rank at most one. Its trace after right
multiplication by $B_w^{-1}$ is the nonzero logarithmic derivative
of $\det B_w$ in the pole. Thus the second elementary coefficient
is $O(h^3)$ and the squared trace has strictly positive quadratic
term. The full characteristic polynomial is
$$
       T^{n-3}(T^2-aT+b)=T^{n-1}-aT^{n-2}+bT^{n-3}.
$$
The first two displayed degrees occur, and $n-3$ occurs exactly
when $b\ne0$. Only a real quadratic is read. In the identically
singular first-coordinate case there is instead a vertical
intersection.

In the two-curve case $1+\lambda\ne0$ and $\lambda(s-c)\ne0$.
A nonzero list cannot give a constant arc, by independent radical
signs followed by the pole principal parts. Even at a zero of the
velocity the leading displacement is along $(1,s)$, by integration
of $h''(T)(1,T)$. The second limiting line has different slope.
On short closed intervals this gives exactly one intersection as
sets. In the vertical case one uses isolated zeros of the
nonconstant first coordinate. The guard can be chosen strictly
increasing in first coordinate at every intermediate stage after
its addition, by increasing its integer radius and then shrinking
the interval. The initial nonzero cubic is itself regular there
since a zero would make $s$ linear over a field of degree at most
two. With no cubic start on a cropped circle. Each input to an
offset is a whole regular injective arc. The last output need
not be regular. The guarded predecessor intersects the readout
circle in isolation, since a constant distance would make the
final arc constant. These are precisely the restrictions used in
[Defs](../../Pptc/Defs.lean) and the
[engine inventory](ledger/FRONTS/engines-and-ppt-primitives.md).
I did not audit the separate higher-cover argument in Nearby Poles §6.

## 3. An independent pair descent [proof-review]

Keep the notation of Reciprocal Lift. Fix a number field $F$, a
degree-$n$ field $K/F$ with normal closure $N$, and a primitive
$y=s^2$ with conjugates $X_i$. Let $B$ split the helper and
assume $\operatorname{Gal}(NB/N)=S_k$ on its $k$ shifts, with
$k$ odd and $k\ge5$. Thus $B,N$ are disjoint over $F$.
Use only the nonzero product identity
$$
                 a\prod_j (y+t_j)=R(y)^2,\quad a\in F^\times. \tag{A}
$$

**Lemma.** For *any* target group, (8) is equivalent to (9) under
these hypotheses. It is also equivalent to the pair test in $NB$
for every row pair in one column. For a primitive target action
one pair and any nonempty proper subset of columns suffice.

*Proof.* For a fixed row pair $i,l$ set
$Q_j=(X_i+t_j)(X_l+t_j)$. The product of all $Q_j$ is a
square in $N$ by (A). If one nonempty proper subproduct is a
square in $NB$, applying a transposition across the subset and
multiplying shows two individual classes coincide. All coincide
by permutation, hence all vanish by oddness.

In fact $Q_1$ is square in $N(t_1)$. If not, its square root
would generate the unique quadratic subfield of $NB/N(t_1)$,
whose group is $S_{k-1}$. This field is obtained by adjoining
$\sqrt{\Delta}$, with $\Delta\in F^\times$ the helper discriminant,
since sign restricts to sign. Thus $Q_1/\Delta$ is square in
$N(t_1)$. Taking the norm down to $N$ contradicts (A) since
$k$ is odd and $\Delta$ is nonsquare in $N$.

If (8) holds then the initial pair test holds on **every** pair,
by multiplying evaluations at those rows. For a single successful
pair, all pairs in its target group orbit follow. Pairs connected
by a path follow by multiplication, since internal factors occur
twice. For a primitive action this graph is connected because
its components form an invariant partition and it has an edge.

Suppose now that all pairs work. Write $J=F(t_1)$ and set
$q_i=X_i+t_1$. Over $NJ$ choose a projective vector $[v]$
with $v_i^2=q_i/q_1$, using the descended pair roots. Let
$\Gamma=\operatorname{Gal}(N/F)$ act both on the coefficients
and by permutation of slots. For $\gamma\in\Gamma$ one has
$\gamma[v]=\epsilon_\gamma[v]$, with coordinatewise signs modulo
common sign, since the projective square is fixed. Take
coordinatewise norms to $N$ and divide by the vector of $R(X_i)$.
The result
$$
       [d]=[\,N_{NJ/N}(v_i)/R(X_i)\,]_i
$$
is a projective sign vector by (A). As $\gamma$ fixes $J$
in this action, it commutes with the norm in the indicated slots.
Thus $\gamma[d]=\epsilon_\gamma^k[d]=\epsilon_\gamma[d]$.
The quotient $[v/d]$ is fixed by $\Gamma$. Express it in the
power basis of $y$ and normalize one nonzero coefficient to $1$.
The coefficients then belong to $J$, and its square is a scalar
over $J$ times $y+t_1$. This is (9). Conversely (9) gives (8)
on a singleton. $\square$

This proof does not require uniqueness of a projective square root
over $BK$. A target field with a quadratic intermediate field can
lack that uniqueness. For such a target it is the odd norm in
(A) that removes the ambiguity.

## 4. Theorem 5 via finitely many pair tests [proof-review]

**Proposition.** For each fixed generator in Theorem 4 only
finitely many monic helper polynomials of the stipulated degree
can satisfy (A), disjointness and even **one** pair-square test
over $NB$ on a nonempty proper subset of columns. There is no
target group restriction, and (10) is unnecessary. Finiteness
here is ineffective.

Fix the orbit graph of an initial pair. It has $c$ components
of equal size $b\ge2$, by transitivity. Over $N$ consider the
smooth projective curve obtained by adjoining to $N(T)$ the roots
$$
                  \sqrt{(T+X_i)(T+X_l)}
$$
for edges of a spanning forest. Set $r=n-c$. These $r$ square
classes are geometrically independent. In a nonempty subforest
a leaf contributes a simple zero. The cover is therefore
geometrically connected with group $(\mathbb Z/2)^r$. By §3
a successful helper gives a point of degree at most $k$ over
$N$, at $T=t_1$. All radicands are units there.

At each $-X_i$ the inertia involution flips just the incident
forest edges, and fixes $2^{r-1}$ geometric points. These
involutions generate the deck group by the rank of the incidence
matrix of a forest (or the same leaf argument). For $b=2$ the
same involution occurs at both ends of an edge and fixes $2^r$
points. A pencil of degree $d$ which changes under one of the
involutions must have $2d$ at least its number of fixed points,
by pulling back the diagonal. An invariant pencil for all of
them has degree at least $2^r$. Thus geometric gonality is at least
$$
 \begin{cases}
  2^{n/2-1},& b=2,\\
  2^{\lceil2n/3\rceil-2},& b\ge3 .
 \end{cases}
$$
Both exceed $2k$ for the indicated $n\ge9$. The first starts
at $16>14$ for $n=10$ and doubles every two degrees.
The second is $16,32,64$ at $n=9,10,11$ and quadruples every
three degrees. Apply
[Frey as stated in Doyle–Poonen, Lemma 5.1](https://math.mit.edu/~poonen/papers/dyn_gonality.pdf#page=9).
There are finitely many such $t_1$ and hence finitely many monic
helpers, since the polynomial of $-t_1$ over $F$ has degree $k$.
There are only finitely many pair orbits. $\square$

**Recovering density carefully.** For fixed $u,H$ each exceptional
$t_1$ leaves at most two choices of $R(0)$ by substitution in (10).
One must still obtain enough *admissible* specializations.
A fixed line need not meet the real box or have generic group
$S_k$. Instead, in any smaller open box of Theorem 4, outside
any prescribed proper closed set, specialize all parameters to
retain the full group at one good point by Hilbert irreducibility
with approximation as in Theorem 4. On the line through that point
varying only $R(0)$ the generic group contains the full specialized
group by finite étale specialization, so is full. Now specialize
the constant on this line by one-variable Hilbert irreducibility
with approximation, omitting the finite exceptions. This gives
the full simultaneous pair failure of Theorem 5.

**Check of the original proof [proof-audited].** The system on $y_0^2=G_0(X)$
has degree $\deg H+2e=n$. At each zero of $H$ the opposite sheet
supplies the full pole, while at infinity the section $X^e$
supplies order $2e$. The system recovers $X,y_0$ generically.
Thus [Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=2)
applies to its image. The two-point incidence solves for the
constant and linear coefficients of $L$ away from equal abscissae.
The remaining sign quotient ramifies at a simple unmarked double
zero, whereas the marked product is a unit there. For $e=3$ use
the full projective system to impose two first jets. Cubics alone
supply four independent values including derivatives. At $X=0$
when $H$ vanishes there, the regular sheet has
$w=(G_0-V^2)/(H(y_0+V))$. Hence $w$ is regular and prescribing
$L(0)=b w(0)$ does not prescribe $L'(0)$. The other sheet is
excluded by the pole. This validates the simple valuation used
for each ordered square root. The independent proof above also
avoids having to infer the arithmetic conclusion from that
geometric calculation.

**Scope.** Theorems 1, 4 and 5 of Reciprocal Lift and Theorem 1 of
Nearby Poles pass this review. The statement in
[the earlier audit §3](Audit-Reciprocal-Lift-4.md) about density on
every line needs the qualification just given for admissibility.
Its fixed-generator finiteness for (8) under the alternating-group
hypothesis did not by itself settle failure of every individual
pair test for an arbitrary transitive target. Neither proof rules
out exceptional choices on individual inputs.
