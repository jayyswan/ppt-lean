# Which sections on a fixed proper curve descend through Taylor's field?

2026-12-30 UTC · Codex · Front 4 · [proof-review] unless marked

## 1. The test and the answers

Write $T=\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}$, a subfield of
$L$. Let $k\subset T$ be a number field and $X/k$ a smooth projective
geometrically connected curve of genus $g\ge2$ with points at every
real place. Write
\[
  1\longrightarrow\Delta\longrightarrow\Pi=\pi_1(X/k)
    \stackrel{p}{\longrightarrow}G_k\longrightarrow1,\qquad
  \Gamma=\operatorname{Gal}(T/k).
\]
Here $G_E$ is the absolute Galois group of $E$. Sections are continuous,
taken up to geometric conjugacy. A *level* means passage to $\Pi/U$
for $U$ open in $\Delta$ and normal in $\Pi$. The kernel becomes
finite. The arithmetic quotient stays infinite.

The [proper clause in constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L29407-L29501)
uses compatible differentials on affine opens for the genus, automorphisms
of the finite étale fibre functor, the action on finite constant
extensions to define the projection, and conjugacy by elements above
the identity. Its point assertion is for **number fields**. It is the
[first clause of the section target](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37699-L37702).
We separate the classical section conjecture from the group arguments
below. None of the latter assumes the release correct.

There is a second possible use of the drop. In the
[pinned challenge](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37700-L37724),
**ClosedProPReciprocityAtEveryPrime** characterizes curve extensions
using Weil or automorphic layers. **IsProIdentification** uses the
intersection of the kernels of all finite $p$-group quotients of
the geometric group. **CurveIsUniqueUpToUniqueIso** concerns
identifications of the underlying curve. These are statements
about the extension. Could one also recognize a point by its
splittings after *all* these projections? Theorem B tests this
extra inference. Its two sections can live on precisely the
same curve and agree at all those projections.

**Mechanism for (MS-C).** Construct a section over $T$ by real
projectivity, descend it, then apply the number-field assertion. The
previous [argument with moving punctures](Wall-Taylor-Sections.md#2-sections-over-the-infinite-field)
left open whether the descent failure survives on a **single proper
curve**. Test whether it suffices to control the field on every
solvable cover, even allowing more general covers to any fixed
nonsolvable length. A positive result would reduce descent to those
quotients. A counterexample must give one compatible full section
with the same controlled data, whose field nevertheless grows.

**Theorem A [proof-review, §2].** For a section $s$ over $T$,
the least intermediate field of definition is the fixed field of
its stabilizer in $\Gamma$. It is a number field exactly when
the sizes of the $\Gamma$-orbits of its level classes are uniformly
bounded. The degree is then the maximum orbit size. No choice
of compatible conjugators or of compatible descents at the levels
is required.

**Theorem B [proof-review, §§3–6].** Fix any section $s_0$ over
$T$ with the real classes of chosen real points, and any integer
$d\ge0$. Fix one $m=5$ or $m\ge7$. There is a full section $s$
over $T$ with the following properties simultaneously.

1. It has the same real classes. It agrees with $s_0$ on the joint
   quotient made from **all** finite geometric quotients of
   nonsolvable length $\le d$ and **all** finite perfect geometric
   quotients. In the same joint quotient include every group whose
   composition factors omit this one $A_m$, and any further finite list.
2. On a sequence of levels whose geometric groups have only
   $C_2,A_m$ as composition factors and have nonsolvable length
   **exactly $d+1$**, the least fields of definition of its
   projections exhaust $T$. They can be required to contain any
   preassigned sequence of finite subfields, term by term.
3. Thus $s$ has trivial stabilizer in $\Gamma$ and cannot come from
   any $T$-point. When $X(k)$ contains $O$, we can take $s_0=s_O$.
   In this case the least fields in (2) can be **exactly** any
   chosen exhausting sequence of finite Galois extensions of $k$
   inside $T$.

In particular **even on a pointed curve** the full geometrically
prosolvable section of a point, together with the entire system of
perfect quotients and the real components, does not force descent
of a specified lift. The construction applies to the proper models
of [(11) and (13)](Wall-Global-Factors.md#84-absorbing-every-local-restriction-into-one-rational-equation)
with $O$ at infinity. It rules out an inference about sections.
It does not rule out points, or assert equality of the *full*
sections over any finite completion of a number field.

**A sharp distinction for towers of covers.** The sections
agree on monodromy from all towers of geometric finite étale
covers of individual degrees $<m$, even with arbitrarily many
steps. Such a monodromy group embeds into an iterated wreath
product of symmetric groups of degrees $<m$. Intersect with
the natural series and project one coordinate at a time. Every
composition factor has order at most $(m-1)!<|A_m|$.

The detecting geometric Galois covers in (2) are
towers with each step of degree $\le m$. Refine a composition
series by point stabilizers $A_m>A_{m-1}>\cdots>A_3>1$ inside
each alternating factor. This is a statement over $\bar k$,
with no assertion that intermediate nonnormal covers descend
to $k$. For $m=5$ the change already occurs between degrees four
and five. These are degrees of covers of the curve. They give no
restriction on adjoining roots in PowerPoint constructions.

**Independent positive result [proof-review, §3].** Over the
original $k$ one can already construct a compatible section on
the joint quotient of **all** geometric groups built by successive
extensions of $A_m$ for $m=5$ or $m\ge7$, with prescribed real
components, to unbounded depth. This includes extensions with
nontrivial permutation actions between layers. The class omits
abelian factors and $A_6$. For the subfamily with only $A_5$
factors one can match arbitrary point sections at any prescribed
finite set of places as well.

**Checks planned before computing.** Test the lifting step for
fixed and exchanged factors, including parity of the conjugator,
and the arithmetic separation step after a solvable base change.
A failure would break the prescribed real classes or the asserted
least field in B. These are finite checks of the proof below, with
a one-hour limit. For the strengthening to one fixed $m$, check
the generation argument at $m=5$ with all relative labelings and
the map count at its lower bound. Failure would invalidate the
five-letter refinement. No search for favorable curves or inputs.

## 2. Orbit size measures descent [proof-review]

Here one may replace $T/k$ by **any** possibly infinite Galois
extension $D/k$ with $k$ a number field and $D\subset\mathbb R$.
Fix this real embedding. In particular $D=kT$
also works for a real number field $k$ of mixed signature.

**No fixed Tate vector.** For an abelian variety $A$ over a finite
intermediate field $E$ and any prime $\ell$,
\[
                         V_\ell(A)^{G_D}=0.
\]
Indeed $D/E$ is Galois, so the fixed part is $G_E$-stable.
By [Faltings, Theorems (a) and (b)](https://pazuki.perso.math.cnrs.fr/index_fichiers/Faltings83b.pdf#page=1),
semisimplicity and the endomorphism theorem, the projector onto
that part along an invariant complement belongs to
$\operatorname{End}_E(A)\otimes\mathbb Q_\ell$. It is killed on
the left by $c-1$ for complex conjugation $c\in G_D$.

Identify the Tate module with the completed period lattice by
complex uniformization, compatibly with $c$ and endomorphisms.
On rational homology the linear map $u\mapsto(c-1)u$ on the
rational endomorphism algebra is injective. In fact the real image
of a holomorphic endomorphism is a complex subspace on the universal
cover, whereas complex conjugation fixes no nonzero complex subspace
pointwise. Clear denominators for rational endomorphisms. The
injectivity survives tensoring with $\mathbb Q_\ell$, so the
projector vanishes. This argument only uses one real place.

**Trivial centralizer.** Suppose $1\ne z\in\Delta$ commutes with
$s(G_D)$. Choose a finite characteristic quotient of $\Delta$
where $z$ survives. Such quotients are cofinal by finite generation.
Let $V$ be the inverse image of the cyclic subgroup generated by
its image. Then $V$ is normalized by $s(G_D)$ and $z$ is nonzero
in $V^{\rm ab}$. The open subgroup $V s(G_D)$ of $p^{-1}(G_D)$
gives a geometrically connected finite étale cover $Y/X_D$ with
geometric group $V$. Both the cover and its Jacobian descend to
a finite $E\subset D$. The group $V^{\rm ab}$ with this $G_D$-action
is the product of the integral Tate modules of the Jacobian of $Y$
(by Kummer theory and the principal polarization). Its invariant
$z$ contradicts the preceding paragraph. The cover need not be
Galois, and no point of $Y$ was used.

**Descent.** An element of $G_k$ acts on a section by conjugating
the source and using any lift to conjugate the target. On geometric
conjugacy classes this factors through $\operatorname{Gal}(D/k)$.
Let $H$ be the stabilizer of $[s]$. Its inverse image in $G_k$ is
exactly the image under $p$ of the normalizer of $s(G_D)$ in $\Pi$.
Indeed a lift can normalize the graph precisely when the transported
section is geometrically conjugate to $s$. The kernel on this
normalizer is the centralizer just shown trivial, since $p$ is
injective on the graph. By compactness the inverse is continuous.
It gives a section over $D^H$ restricting to $s$. Any intermediate
field of descent contains $D^H$. This proves uniqueness too, once
the representative of $s$ is fixed.

For clarity, a projection of $s$ at any one level always extends
over some finite intermediate field. In the group at that level
choose an open normal subgroup missing the nonidentity elements
of its finite geometric kernel. The group is the pullback of its
finite quotient along a finite quotient of $G_k$. The corresponding
finite homomorphism on $G_D$ extends to $G_D W$ by killing a small
enough open normal $W$ of $G_k$ contained in the kernel of the base
quotient, with $W\cap G_D$ in the kernel of the homomorphism.
Thus level stabilizers are open. Along a descending cofinal sequence
they decrease, and their intersection is $H$. For the last assertion
the closed sets of possible conjugators in $\Delta$ are nested and
compact. Bounded indices therefore stabilize and give the asserted
degree. This does **not** assert descent to the field of moduli
for each finite level separately.

**Point consequence [conditional on the classical proper section
conjecture].** A section on $X_D$ comes from a $D$-point iff these
indices are bounded. Apply the conjecture over $D^H$ in one
direction. In the other, the point itself is defined over a finite
subextension. The latter direction is unconditional.

## 3. Lifting through alternating kernels over one number field [proof-review]

Let $E$ be any number field. Consider an extension of $G_E$ by
$A=A_m^\Omega$ for a nonempty finite set $\Omega$ and $m=5$ or $m\ge7$.
At each real place choose a splitting over its conjugation group,
up to $A$-conjugacy. We show there is a global splitting with
these restrictions. This concerns homomorphisms. It does not
ask for a surjective solution to a finite embedding problem.

As $A$ is centerless, the extension is the pullback of
\[
  \operatorname{Aut}(A)=S_m^\Omega\rtimes S_\Omega
    \longrightarrow\operatorname{Out}(A)=
               \{\pm1\}^\Omega\rtimes S_\Omega                 \tag{1}
\]
by the outer action. Indeed conjugation together with projection
is an isomorphism on the kernels and on the quotients. We use
the [automorphisms of alternating groups](https://sites.math.rutgers.edu/~lyons/math555/nnotes.pdf#page=42)
and permutation of the minimal normal factors. The map in (1)
takes signs in each slot.

**Reduction to one label.** Regard the outer action as permutations
of the labels with signs on the arrows $i\to\gamma i$. In each
orbit choose a label $o$, with stabilizer $G_{E_o}$ and sign
character $\chi_o$ on it. A lift of $\chi_o$ to $S_m$ suffices.
For each label $i$ in that orbit choose a transporter $g_i$ taking
$o$ to $i$, with $g_o=1$, and a permutation $b_i$ of the prescribed
sign on that arrow, $b_o=1$. If $\rho_o$ lifts $\chi_o$, use on
$i\to\gamma i$ the permutation
\[
              b_{\gamma i}\,\rho_o(g_{\gamma i}^{-1}
                      \gamma g_i)\,b_i^{-1}.                    \tag{2}
\]
The signs agree by the arrow composition rule, which also verifies
multiplicativity.

For a real involution, a fixed label in this orbit specifies a real
embedding of $E_o$ over the place, via $g_i$. Thus each prescribed
fixed-label permutation requires a number $t$ of transpositions
at one real place of $E_o$, with $(-1)^t=\chi_o(g_i^{-1}c g_i)$
for the base involution $c$ fixing $i$. These
requirements are well defined by transport of the chosen real
splitting. They completely determine the conjugacy class above
that outer involution.

* Two involutions or identities of the same cycle type are conjugate
  by an **even** permutation. An odd conjugator can be corrected by
  a transposition commuting with the source, either one of its pairs
  or any transposition for the identity.
* On two exchanged labels the arrows have form $a,a^{-1}$.
  To replace them by $a',a'^{-1}$ one changes coordinates on the
  target of the first arrow by $a'a^{-1}$, which is even. There is
  no extra choice of real type on those labels.

**Realization.** On $\lfloor m/2\rfloor$ disjoint pairs use
quadratic characters of $G_{E_o}$. At each real place mark exactly
$t$ of the pairs for exchange. Weak approximation gives the desired
signs for all but the last character. Choose the last one to make
their product $\chi_o$. Its signs are forced correctly. This proves
the assertion.

**Iteration.** If a surjection between levels has geometric kernel
$A_m^\Omega$, pull it back along the section at the lower level.
For a real point class already matched below, choose a representative
above whose projection is exactly the given local section by lifting
a geometric conjugator. The preceding construction lifts the global
section. More generally any finite normal kernel with composition
factors in the allowed list has a series normal in the ambient
group with successive kernels of this form, by taking minimal normal
subgroups inside it. This works also for an infinite ambient group
since the kernel is finite.

The family of levels all of whose geometric composition factors are
on this list is directed under common refinement by intersections.
Indeed the new kernel over one factor is a normal subgroup of the
other geometric group. There are countably many levels by finite
generation. Lift successively up a cofinal sequence starting at
$G_k$, matching the chosen real points each time, and take the
inverse limit. This proves the positive assertion in §1. It does
not make the resulting section locally geometric at the finite
places or solve a descent problem with prescribed finite-place data.

**All $A_5$ layers at a finite set of places.** In this subfamily
one can match arbitrary local point sections at **any fixed finite
list** of places as well. For one step, take any preliminary global
splitting as above. Its conjugation action gives the kernel the
structure of an $E$-form $D$ of $A_5^\Omega$. Splittings modulo
kernel conjugacy are the pointed set $H^1(E,D)$ by taking the
ratio with the preliminary splitting. Likewise locally.

By [Boughattas–Neftin, Theorem 5.1](https://www.normalesup.org/~boughatt/en/articles/BM.pdf#page=17)
every such form in characteristic zero has a strongly versal torsor
over a rational variety. Consequently
\[
                       H^1(E,D)\to\prod_{v\in S}H^1(E_v,D)
\]
is onto for every finite $S$. Indeed use versality on a rational
open chart to represent each local class (switch left and right
torsors by inversion if needed). The class is locally constant
there because the scheme of isomorphisms with the given torsor
is finite étale and has a local point above the chosen parameter.
Approximate all parameters at once in the chart. This uses the
theorem on **forms of powers** directly. The weaker tame Grunwald
statement in the paper's introduction would not give this conclusion.

Apply this at each step with the local sections adjusted to project
to the previously chosen ones. At the limit the conjugators exist
by compactness separately at each prescribed place. The finite
set of places must be selected before the induction. Matching
the first level at a newly added place is not automatic.

**Separation from full existence.** For instance, Schinzel's quartic
\[
                 x^4-17z^4=2(y^2+4z^2)^2
\]
is smooth of genus three and has points at every completion of
$\mathbb Q$. By [Wittenberg, Theorem 1.1](https://www.math.univ-paris13.fr/~wittenberg/sectionq.pdf#page=1)
its full sequence over $\mathbb Q$ has no section. Thus even
existence of a compatible section over one number field on
this entire alternating system, together with local points
everywhere, is insufficient for full existence over that field.
No simultaneous matching of the finite local points is claimed.
This example has a $T$-point, for instance take $z=1$, $y=0$,
$x=\sqrt7$.

## 4. Putting an arbitrary field into one new layer [proof-review]

Here is the extra freedom in (1). Let $R$ be a level with geometric
group $B$ and $\widetilde R\to R$ a refinement with geometric
kernel $A=A_m^\Omega$, $m=5$ or $m\ge7$, $\Omega\ne\varnothing$. Both
are quotients of $\Pi$ over $G_k$. Let $F/k$ be finite Galois
inside $T$. Suppose a section of $\widetilde R$ over $G_F$ is
given as a reference. We will keep its projection to $R$ and
all its real classes. The **new** section of $\widetilde R$ over
$G_F$ will have restriction to $G_T$ with stabilizer exactly
$\operatorname{Gal}(T/F)$ in $\Gamma$, even modulo the entire
geometric group of $\widetilde R$.

Pull back along the reference projection to $R$. Use (1)–(2)
over $F$. Let $C/k$ be finite Galois containing $F$ over which
the outer action becomes trivial, so $C$ contains every label
field $F_o$. Choose a finite prime of $k$ splitting completely
in $C$, of residue characteristic larger than $m$, by
[Chebotarev](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf).
Distinguish **one** prime $w$ of $F$ over it.

**First take $m\ge7$.** Put $a=m-2\ge5$. For each orbit choose a degree-$a$ polynomial
over $F_o$ with these properties.

* At each real place with required count $t$, give it
  $\min(t,\lfloor a/2\rfloor)$ conjugate pairs.
* At every prime over $w$ make it Eisenstein. At all primes
  over the other primes of $F$ over the chosen prime of $k$,
  make it split with distinct reductions.
* At three further large primes give it squarefree factorization
  types $(a)$, $(a-1,1)$ and $(2,1,\ldots,1)$.

These are simultaneous open conditions on the monic coefficients,
realized by weak approximation. The last three give $S_a$ by
transitivity, a transitive point stabilizer and a transposition.
Use its permutation representation on $a$ letters. On the two
remaining letters use $\chi_o$ times its sign. This corrects the
sign and adds precisely one real pair where the first block fell
short. Equations (1)–(2) give a section $r$ over $G_F$ with
the prescribed projection and real restrictions.

**Why the distinction survives $T$.** Write $\rho$ for conjugation
on $A$ by $r$. On $G_C$ the labels are fixed. Let $I$ be an inertia
group of $C$ over $w$ and $J$ its closed normal closure in $G_C$.
At a chosen base label the image of $G_C$ on the first block
is normal in $S_a$ because $C/F_o$ is Galois. The image of $I$
is nontrivial by total ramification of the Eisenstein root and
complete splitting in $C$ over the original prime. Thus the
image of $G_C$ contains $A_a$, and so does that of $J$ by
normality and simplicity. Here if the larger image is $S_a$ we
use that every nontrivial normal subgroup contains $A_a$.

The quotient $J/(J\cap G_T)$ is prosolvable, as $T/k$ is.
Hence the image of $J\cap G_T$ on that block still contains
$A_a$. Choose $h$ in this intersection with $\rho(h)\ne1$.
For any $\tau\in G_k\setminus G_F$, the prime $\tau w$ is
different from $w$ by complete splitting. **All** labels are
unramified there, since the transporters belong to $G_F$ and
the sign correction on $G_C$ has trivial $\chi_o$. Consequently
\[
                      \rho(\tau h\tau^{-1})=1.                  \tag{3}
\]
This uses the whole normal closure of inertia before intersecting
with $G_T$. Inertia itself need not survive that intersection.

If $\tau$ stabilized the geometric class of $r|_{G_T}$, some lift
of $\tau$ in $\widetilde R$ would normalize its graph. Conjugation
by this lift on the normal subgroup $A$ would conjugate $\rho(h)$
to the identity in (3), impossible. All of $G_F$ stabilizes the
class by construction. This proves the exact assertion. In
particular any intermediate field carrying a descent contains $F$,
and $F$ itself works. This step needs no centralizer statement
for finite levels.

**The case $m=5$.** Here the block of size $m-2$ would be
solvable. Instead enlarge $C$ to kill the **whole** action of
the reference section on $A$ and contain $\zeta_5$. Make the
same split-prime choice after this enlargement. At $w$ prescribe
a totally ramified cyclic quintic character into a single $A_5$
factor. It exists by taking the fifth root of a uniformizer since
$\mu_5\subset F_w$. At the other primes of $F$ over the original
prime prescribe trivial characters. At one further prime of $F$
split completely in $C$, prescribe an unramified order-three
character in that same factor. Use decomposition groups chosen
in $G_C$ at these places. At the real places keep the reference
classes. The approximation result in §3 produces a global cocycle
with these restrictions up to $A$-conjugacy. Multiplying the
reference by it gives $r$.

On $G_C$ the action $\rho$ is now by inner automorphisms from
the cocycle, which there is a homomorphism. The selected factor
of its image contains elements of orders 5 and 3. It must be
$A_5$. There is no index-two subgroup by simplicity and a group
of order 15 would be cyclic. The image of $J$ in it is nontrivial
and normal, hence all of $A_5$. At the other primes over the
original prime the action is trivial. The proof of (3) and the
stabilizer argument apply verbatim. This also allows keeping
any fixed finite list of additional local restrictions of the
reference by using fresh split primes.

## 5. Keeping all the lower tests fixed [proof-review]

Use [nonsolvable length](https://arxiv.org/abs/1310.2434) $\lambda$.
In a normal series allow solvable factors and direct products of
nonabelian simple groups. Minimize the number of the latter layers.
All groups in the series are normal in the whole group. Length
cannot increase under quotients. Perfect means equal to the
commutator subgroup.

### 5.1 Adding a layer to a geometric quotient

Take a $\Pi$-normal open subgroup $N$ of $\Delta$ with
$B=\Delta/N$ of order at least 11. For each $m=5$ or $m\ge7$
there is an epimorphism $N\to A_m$ whose kernel has
**free** $B$-orbit under conjugation. The action on kernels is well
defined since they are normal in $N$.

By comparison with compact Riemann surfaces and Riemann–Hurwitz,
$N$ is a profinite surface group of genus $h=1+|B|(g-1)\ge12$.
Put $b=\lfloor h/2\rfloor$ and $q=|A_m|$. There are at least
$q^{4b-5}$ epimorphisms. Indeed take $b$ pairs of generators
and fix the first pair to generate $A_m$. For odd $m$ take an
$m$-cycle and the 3-cycle on three consecutive letters. For even
$m$ take $(2\,3\,\ldots\,m)$ and $(1\,2\,3)$. Conjugation gives
the consecutive 3-cycles or the cycles $(1\,i\,i+1)$, respectively.
In both cases they generate by induction on
the letters (at four letters they give $A_4$, then use double
transitivity). Group the $q^{2b-2}$ lists by their product of
commutators. Cauchy–Schwarz counts at least $q^{4b-5}$ ordered
pairs of lists with equal product. Reverse the second list and
swap its pairs internally to obtain the inverse product. Pad one
trivial handle if needed. These are distinct epimorphisms.

If an element of $B$ of order $e>1$ fixes a kernel, conjugation
gives a homomorphism from the inverse image of its cyclic subgroup
to $S_m$ restricting to the given epimorphism under
$A_m=\operatorname{Inn}(A_m)$. The larger surface group has genus
$1+(h-1)/e$, so there are at most $(2q)^{h+1}$ such maps per
element. Now $4b-5\ge2h-7$ and $|B|\le h-1$. The inequality
$q^{h-8}>(h-1)2^{h+1}$ holds already at $h=12$, $q=60$, and
persists as either variable increases. Thus the union over $B$
misses some epimorphisms even for $m=5$.

Take the whole $\Pi$-orbit $\Omega_m$ of the chosen kernel and
let $N_m$ be its intersection. The orbit is finite by finite
generation of $N$. All the $B$-orbits are free by normality
of $\Delta$. We have
\[
  1\longrightarrow A_m^{\Omega_m}\longrightarrow
  B_m=\Delta/N_m\longrightarrow B\longrightarrow1.              \tag{4}
\]
Indeed the image of $N$ is subdirect and the kernels are distinct.
A subdirect product of copies of a nonabelian simple group with
distinct coordinate kernels is the full product. Induct on the
coordinates. If the kernel of the earlier coordinates does not
surject to the last one it maps trivially there by simplicity.
The last map factors through the earlier product, hence through
one coordinate because the coordinate images are commuting normal
subgroups of a nonabelian simple group. That contradicts
distinctness.

**Length and detection.** We have $\lambda(B_m)=\lambda(B)+1$.
The upper bound follows by (4). For the lower bound retain just
one $B$-orbit of simple factors, quotienting by the other factors.
Call the resulting group $Q$ and its simple product kernel $D_0$.
The action of $B$ on this orbit is faithful, so
$C_Q(D_0)=1$ by centerlessness. Transitivity implies $D_0$ is
minimal normal. Every nontrivial normal subgroup contains it,
since otherwise it would centralize it. Thus the first nontrivial
term of a series as above must be a direct product of simple groups,
and equals $D_0$ because any extra factors would centralize $D_0$.
The quotient is $B$. Moreover $Q$ cannot be perfect if $B$ has
a nontrivial abelian quotient.

### 5.2 Joint independence with just one alternating group

Fix **one** $m=5$ or $m\ge7$. Start with
$B=\Delta^{\rm ab}/2^r\Delta^{\rm ab}$ for $r$ sufficiently large,
and iterate §5.1 exactly $d$ times with this $m$, keeping full
$\Pi$-orbits. Call the resulting subgroup $N^{(j)}$, the geometric
quotient $B^{(j)}$ and the arithmetic level $R_j$. Do this for
$j=1,2,\ldots$, choosing $r$ each time large enough that
$|B^{(j)}|$ exceeds all preceding orders and all the orders in
the extra finite list. Its length is $d$ and it has a nontrivial
abelian quotient. Take one more step of §5.1 over $B^{(j)}$,
writing $N'_j$ for the smaller subgroup, $\widetilde R_j=\Pi/N'_j$
and $D_j=N^{(j)}/N'_j=A_m^{\Omega_j}$.

Let $U_0$ be the intersection of kernels of all the geometric
quotients specified in B(1), taking the extra list at $\Pi$-normal
levels. Any finite list can first be refined by all its conjugates,
before choosing the orders above. Then $U_0$ is normal in $\Pi$
and contained in each $N^{(j)}$. We claim
\[
                   U_0\twoheadrightarrow\prod_j D_j.             \tag{5}
\]
For a single $j$ the image is a $\Pi$-stable normal subgroup of
$D_j$, hence trivial or the whole product by transitivity on
labels. If trivial, the group $Q$ of §5.1 from one $B^{(j)}$-orbit
would be a quotient of $\Delta/U_0$. Its map factors through a finite
subdirect product of the tested groups by compactness.

Here is why that is impossible even with all perfect quotients
included. Any surjection from a finite subdirect product to $Q$
factors through a single coordinate. Group the coordinates into
two parts. The two projection kernels commute. If both images
were nontrivial they would both contain $D_0$, impossible since
$D_0$ is nonabelian. Hence the map factors through one part,
and induction applies. A single tested group cannot surject to
$Q$ by length, by the abelian quotient, by the missing $A_m$
or by order. This argument avoids assuming that a subdirect
product of perfect groups must be perfect.

**No diagonals between different $j$.** The kernels of the maps
$U_0\to A_m$ within a single $D_j$ are distinct by surjectivity.
Their stabilizers under conjugation by $\Delta$ are all
$N^{(j)}$. Indeed the geometric action on the labels factors
through $B^{(j)}$ and is free by §5.1. Thus kernels at different
$j$ are distinct too, by the different indices of their stabilizers.
The subdirect product argument of §5.1 and compactness give (5).

It follows that in the joint quotient of $\Pi$ by
$U_0\cap\bigcap_j N'_j$ we may specify a coordinate in $\Pi/U_0$
and one in each $\widetilde R_j$, subject only to matching their
projections to $R_j$ for each $j$. Lift the first coordinate and
correct all the others simultaneously by (5).

## 6. One full section with all the prescribed projections [proof-review]

Choose a representative of $s_0$. Such sections exist for the
given real data by [Taylor sections §2](Wall-Taylor-Sections.md#2-sections-over-the-infinite-field).
For each $j$ descend $s_0$ modulo $N'_j$
to some finite Galois $F_j/k$ inside $T$ using §2, enlarging to
include the requested field, all preceding fields and the next
term in an exhaustion of $T$. This is possible since $T/k$ is
Galois and countable. For a point over $k$ simply restrict its
section to each desired $F_j$.

Apply §4 to $\widetilde R_j\to R_j$ over $F_j$, then restrict to $G_T$.
Keep $s_0$ itself modulo $U_0$. These maps give a single continuous
section at the joint quotient by §5.2. At every involution of
$G_T$ it is geometrically conjugate to the projection of $s_0$.
In fact the correcting conjugators for the individual new
levels lie in $D_j$ since the section of each $R_j$ was
kept fixed. Equation (5) realizes them **simultaneously** while
leaving the old quotient untouched.

**Lift to the full group.** Write $V=U_0\cap\bigcap_j N'_j$ and
let $H\subset p^{-1}(G_T)$ be the inverse image of the graph of
the joint section. This is an extension of $G_T$ by $V$. To use
real projectivity one must specify compatible real lifts in $H$.
Simply allowing every $\Delta$-conjugate of $s_0(c)$ that lies
in $H$ need not visibly give one $V$-orbit over $c$.

Take a compact transversal $Z$ for conjugacy on the involutions
of $G_T$. For $c\in Z$ choose the correcting conjugators above
continuously in $c$. At each $j$ the choice is finite and each
candidate works on a clopen set, by taking the ratio of two lifts
over the same base in a finite kernel. Then lift their tuple to
$u(c)\in U_0$ continuously by (5). Both selections of representatives
used here are available for an open continuous surjection of
compact metrizable profinite spaces. Refine by finite clopen
partitions of the source of diameters tending to zero and choose
recursively the first child whose image contains the target point.
Images of clopens are clopen. The conjugacy quotient is open by
saturation, and (5) is open as a quotient of compact groups.

Take the $H$-conjugates of $u(c)s_0(c)u(c)^{-1}$ for $c\in Z$.
They belong to $H$ and form a compact set covering all involutions
of $G_T$, with **one** $V$-orbit above each. Indeed the centralizer
of an involution in $G_T$ is generated by that involution (its fixed
real closed field has no nonidentity order-preserving automorphism
over the rationals). Thus a conjugator over that centralizer can be
adjusted into $V$ by the lifted involution itself.

Now apply the inverse-limit argument of
[Taylor sections §2](Wall-Taylor-Sections.md#2-sections-over-the-infinite-field)
with precisely this $H,V$ and compact set. Briefly, intersect $V$
with a descending cofinal sequence of open normal subgroups of $H$,
starting with $H$. Each transition has finite kernel. After pullback
along the current section the allowed lifts cover the involutions
and form a single orbit under the transition kernel over each one.
They are clopen among lifts of involutions. For if excluded lifts
approach an allowed lift, choose allowed ones over the same base
sequence and pass to a convergent subsequence. Conjugate its limit
to the first limit by a kernel element. The two sequences then
agree eventually by finiteness of the kernel. Separate allowed
from excluded lifts in a finite quotient, also retaining the kernel
and the quotient for $T(i)/T$.
[Haran, Proposition 2.3 and Corollary 6.2](https://www.tau.ac.il/~haran/Papers/closed_subgp_invs.pdf#page=5)
give the next lift since $T(i)$ contains $\mathbb Q^{\rm ab}$.
Passing to the limit gives the required section $s$ in $H$.

By §4, any element of $\Gamma$ fixing $[s]$ fixes every $F_j$
pointwise, hence is the identity. A point of $X(T)$ would be
defined over a number field, and $T/k$ is infinite. This finishes B.
The argument never introduced punctures.

## 7. Applying the criterion to an open curve [proof-review, with the conditional step marked]

A proper point at the boundary would not suffice for Taylor's
construction. The distinction can be handled **before** seeking
a section. Let $U/k$ be a smooth geometrically integral curve
having real points at all the real places and let $X_0$ be its
smooth completion. Pick a nonconstant function $t$ on $X_0$
regular at the boundary. One can take a map to the line followed
by a fractional linear change moving its pole away from that
finite set. Choose a real value in the interior of the image of
$U$ at one real place, avoiding all real boundary images. Choose
$r<s$ in $k$ so that the closed interval between them lies there
and misses those images. At the other real places require the
interval to meet the image in its interior. Weak approximation
allows these choices. Avoid the finite branch values of $t$ at
both ends and choose distinct positive rational numbers $a_1,a_2,a_3$
such that $\pm i a_j$ also avoid the branch values.

On the smooth completion $Y$ of
\[
                  y^2=(t-r)(s-t)\prod_{j=1}^3(t^2+a_j^2)
\]
there are real points above the interiors and no real point
above the boundary at the distinguished place, by sign.
The eight unramified fibres give simple geometric zeros,
hence connectedness and genus at least three by Riemann–Hurwitz.
Every $T$-point on $Y$ therefore gives a point of $U$. This only
uses a sufficient cover. Nothing asserts that a given $T$-point
of $U$ lifts.

[Conditional on the classical proper section conjecture] A
uniform bound on the level orbit sizes of a single section for
each such $Y$ would give the required open points by §2, hence
Taylor's PRC assertion. Theorem B defeats the proposed inference
from control on the indicated quotients of a chosen section,
including for these $Y$. It leaves the choice of a better section
open. The [Lean implication from trinomial lifts](../../Pptc/Algebraic/Trinomial/TaylorHypothesis.lean)
does not supply those points. There is no new root or real
closedness conclusion for $M,M_8$ or $P_{\rm Alg}$.

## 8. Finite checks [exact]

Run [the replay](scripts/WALL_proper_sections.py) with Python 3.
It uses only integer arithmetic and finite permutations.

* For $m=5,7,8$ the even conjugacy orbits of the fixed-label
  representatives have sizes $(1,10,15)$, $(1,21,105,105)$ and
  $(1,28,210,420,105)$ in order of increasing number of pairs.
  Omitting a required sign correction fails. All $120+5040+40320$
  exchanged-label targets are attained from one representative per
  sign. Reversing a single parity fails the even-conjugator test.
* For $m=5$ the $24\cdot20=480$ pairs of elements of orders
  five and three all generate $A_5$. A single 5-cycle only gives
  order five. The §5.1 count passes at $q=60$ for $h=12,13$,
  and the displayed generating pairs work for $m=5,7,8$.
* In §4 take $F=C=\mathbb Q(\sqrt2)$, one label, $m=7$ and
  trivial sign. The script constructs a dense monic quintic by CRT.
  At 17 it is Eisenstein on the side $\sqrt2\equiv6$ and split
  with simple reduction on the opposite side. At primes over
  $41,73,31$ it has types $(5),(4,1),(2,1,1,1)$ by the orders
  of the three power residue classes. Alternating signs at six
  rational arguments give five real roots at both places. Setting
  both 17-adic conditions equal produces a rational polynomial
  and loses the distinction.
* The normal closure of a 5-cycle in $S_5$ has order 60 and
  is perfect. The 4-cycle control gives successive orders
  $24,12,4,1$. Thus the survival argument cannot use that
  smaller block. The calculations check ingredients, without
  representing an infinite Galois group on a computer.
