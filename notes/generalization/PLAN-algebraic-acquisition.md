# Can PowerPoint construct every real algebraic number?

Research handoff · 2026-12-28 UTC · Codex · full PowerPoint toolkit

## Start here

**2026-12-29 UTC · [Global factors](../algebraic/Wall-Global-Factors.md)
[proof-review, exact controls].** Read §8.4 first. For an
arbitrary separable rational polynomial with a real root,
one affine rational point of (11) gives all the square
ratios and the actual drawing. The two guaranteed rational
points are at infinity. Alternatively (13) has genus $n$
and one point with coordinate degree at least $2(n+1)$
in a specified real cyclic field gives enough metrics
by conjugation. The fields exist, the point is open.
The tests of §8.2 work with arbitrary class number.

For the earlier local preparation §2 produces a single
irreducible factor, possibly of prohibitive degree.
Sections 3–6 change the family and give a sufficient
target in any unbounded set of degrees. Acquire one
embedding of every totally real field of odd squarefree
discriminant split at prescribed finite prime lists.
This is a reduction for full $P$ only.

**2026-12-29 UTC · [Available factors](../algebraic/Wall-Available-Factors.md)
[proof-review, exact, exact mod p].** The small-factor target
below fails for any fixed finite list of general rational
offset lines and planes over towers of degree-at-most-ten
steps from the rationals. See §2 for the precise scope.
For a positive alternative read §§3–7. A hidden square
ratio gives an actual rational factor including the matching.
With a plane passing through an order-eleven contact this
gives totally real symmetric examples beyond the fixed list.
The [replay](../algebraic/scripts/WALL_available_factors.py)
implements the smaller matrix test in (9).

**Open arithmetic step.** Given an arbitrary input, adapt
the metric and weight space or allow auxiliary fields with
the required local indices. Forcing the local indices alone
does not supply the hidden square ratio or the matching.
The full $P$ toolkit allows radical steps that the fixed-list
theorem explicitly omits. [§9](../algebraic/Wall-Available-Factors.md)
gives one radical removing all large-prime inertia and
a cyclotomic preparation for simultaneous local factors.
Producing more local factors alone cannot finish the task.

**2026-12-29 UTC · [Forcing the last equation](../algebraic/Wall-Iterated-Preliminary.md)
[proof-review, exact, interval].** On the original rational
offset pencil, iterate a degree-four rational map after a shift.
For all sufficiently large depths there are many simple real
shifts meeting the good hypersurface. Or use a fully rational
start followed by $t+\lambda t^2$. In this version the degree
bound on $\lambda$ is independent of the iteration depth.
The [mixed replay](../algebraic/scripts/WALL_iterated_preliminary.py)
checks the correct shared matching. [Direct quadratic](../algebraic/Wall-Quadratic-Preliminary.md)
avoids iteration by increasing the metric count and choosing
the rational weight space after the input.

**Arithmetic target.** Force an available factor carrying a
good real root in (3) of Iterated preliminary. A factor through
degree ten suffices. The proof permits preparation anywhere
in a real open set, with the generator still in the original
algebra. It does not permit independently varying its monic
coefficients over the ground field. Both scalar steps remain
open and the local interval certificates do not settle them.

**2026-12-29 UTC · [Unknown rational functions of offset slopes](../algebraic/Wall-Offset-Inverse-Hypersurface.md)
[proof-review, exact mod p].** On the new hypersurface the
input determines the point in a fixed weight space and the
rational function of the slopes together. For whole sections
of degree $N=k2^{k-1}$ this gives a birational parametrization
and dense totally real symmetric examples over the rationals.
The criterion in §§2–3 uses variation of the numerator and
intersection of evaluation spaces. The [control](../algebraic/scripts/WALL_offset_inverse_hypersurface.py)
uses a finite grid in characteristic 3643.

**Residual test decided in §6.** For the previous general
line with $N\ge5n$, every nonconstant pencil on the matched
curve still costs degree at least $n!$ after all base points
are removed. Do not repeat the fixed-line degree-reduction
test below. Special individual factors and different families
remain outside the proof. The input still needs a way to reach
the hypersurface or an available setting for (7).

**2026-12-29 UTC · [Change of generator](../algebraic/Wall-Offset-Hypersurface.md)
[proof-review, exact, exact mod p].** Read §§4–5 first. A
single rational pole $u$ suffices to transform an arbitrary
separable degree-$n$ input with real roots into a degree-$n$
factor on a fixed rational pencil, after acquiring a simple
real zero $T$ of (7). Formula (9) recovers the numerator
without a second equation. One can make the setting field
independent of the input splitting field. There is no
constructibility guarantee for $T$. In the polynomial
case two simultaneous rows recover the setting rationally
on a hypersurface (§§2–3,5.2). [The rational replay](../algebraic/scripts/WALL_offset_single_pole.py)
uses the additional structure of a known square transformation.

**Earlier constructive test, now addressed above.** Try a family of rational denominators
$B$ in (10) that forces the hyperplane to pass through already
available points on the matched curve and leaves a residual
intersection of attainable degree. Check that any proposed
base points do not require matching the original roots in advance.
A useful construction must give a nonconstant remaining setting
and a simple real match satisfying (8). Generic hyperplanes have
full symmetric monodromy by §5.3. Neither an arbitrary point of
the coefficient hypersurface nor generic disjointness supplies
the required setting.

**2026-12-29 UTC · [Positive construction from square ratios](../algebraic/Wall-Projective-Offsets.md)
[proof-review, exact, exact mod p].** For a general member of
the factor loci of §6, use the intrinsic tangent space and
bordered determinants of §4. A factor alone recovers the
unordered settings. The complementary polynomial is unnecessary.
The degree-$k$ centre equation must be available, with positive
recovered data. The construction can be repeated. For every
$k\ge6$ and $0\le j\le4$ the rational examples of degree
$k2^{k-1}-j$ have full symmetric group and genuinely nonsquare
values even in the splitting field. [The degree-192 replay](../algebraic/scripts/WALL_projective_real.py)
uses a finite list of possible forms and a direct divisibility
check. The general tangent computation has no efficiency claim.

**Remaining issue.** The recovered coefficient loci have dimension
$3k-1$. The construction supplies a displacement dependence and
the matching square class together. It leaves the length-to-displacement
question below open. Test any proposed new source of settings
on prescribed input coefficients, without assuming that a
complementary factor, a labelled tangent basis or the desired
root has already been supplied.

**Start with a prescribed polynomial. Obtain one root exactly
from settings available before the drawing.** Both probes from
the previous handoff have been carried out.

* [Algebraic length bound §§1–6](ALGEBRAIC-LENGTH-BOUND.md)
  [proof-review, exact]. The third rotation is given by (5)
  in the input algebra. Its coefficients need not be available
  in the data field. Even granting the settings, no fixed
  number of ellipse metrics suffices in towers of the stated
  marks. With arbitrarily many metrics **every active square
  class** must grow to permit unbounded new alternating groups.
  This does not exclude three directions at eleven.
* [Helper comparison](../algebraic/Wall-Helper-Comparison.md)
  [proof-review, exact]. With independent symmetric helpers
  the matching test separates. Even helper degree permits
  a shared twist from the target field. For fixed symmetric
  input and fixed generator, only finitely many pairs work
  under the local preparation. There is no proof that any
  pair works. Do not spend a session scanning parameters.

* [Residual helpers](../algebraic/Wall-Residual-Helpers.md)
  [proof-review, exact]. The follow-up test was to produce
  several helper orbits at once by dividing $W(T)^2-cQ(T,s)$.
  A bounded factor left over the input field fails for
  unbounded degrees in the range (3), even with moving $s$
  and entangled orbits. Do not assume the bound for a general
  Chinese remainder representative.

**Open constructive problem.** On the wall route seek a growing
class of positive quadratic forms with square **ratios** at
a common generator. [§6 of the new note](ALGEBRAIC-LENGTH-BOUND.md)
explains why a small class cannot be helped by unrelated signs,
and gives the existing $n+1$ threshold for a direct crossing.
Between these bounds, for a totally real alternating or symmetric
target of degree at least eleven over the settings, a concrete
test is whether the length relation forced on one nontrivial
class by (6) can itself produce a linear dependence of the
displacement columns over the input data.
Try translating the period relation to an identity of rational
addition errors, with the common radical factored out. A true
dependence would replace the corresponding mark by an offset
crossing. A counterexample must give the actual period
relation and verify full column rank, with weights and settings
known first. This is a proposal, not a known implication.
Read [Joint Witness](../algebraic/Wall-Joint-Witness.md)
before trying generic formulas. A new mechanism for positive
acquisition takes priority over extending an exclusion.

On the separate beyond-octics track the degree-35 preparation
in §3 remains open. Keep 23 and 24 as checks, not a search
agenda. Write the uniform test and both outcomes first.

**Earlier work, 2026-12-28 UTC.** The original Wave
experiment in §2 was [run](WAVE-ACQUISITION.md) [proof-review,
exact]. The [positive length runs](ELLIPSE-ROUNDTRIP.md)
[proof-review, exact, numerical] used solvable controls. The
[two-direction bound §§1,7](TWO-ELLIPSE-BOUND.md) [proof-review]
excludes direct acquisition of a new real generator in the stated
totally real alternating splitting field for **every** weight
ratio. Retire the direct
two-direction search. The earlier recommendation to try $1:3$
has been carried out.

### Earlier test, completed · Can the input supply the third rotation?

**Original protocol.** The opportunity is to use elliptic
subtraction to *determine* a third rotation from two known square
witnesses. A free third angle would just move the preparation
problem. Write the uniform claim and both outcomes before computing.

1. Start with §1's totally real symmetric input $f$ and work
   symbolically in $K=\mathbb Q[X]/(f)$. Use
   [Elliptic Shifts Thm 1](../algebraic/Wall-Elliptic-Shifts.md)
   [proof-review, external input] to try a generator $s$ with
   $s^2+A,s^2+B$ squares in $K$, $0<A<B$ rational.
   Take $t=s/(AB)^{1/4}$, $r=(A/B)^{1/4}$, $\theta=\arctan t$.
   Check the normalization against [Orientation search (2)](ORIENTATION-SEARCH.md).
   It gives $Q_0=(s^2+B)/B$ and
   $Q_{\pi/2}=r^2(s^2+A)/A$. This supplies two square witnesses,
   not a length relation.
2. On the [Jacobi curve](PAIRED-LENGTHS.md) form the first two
   triples formally at $\theta,\theta+\pi/2$. Try to force
   $T_3=V-[a]T_1-[b]T_2$ for a known reference $V$ (start at
   the identity). Test whether the sine and cosine of the
   resulting third angle **relative to** $\theta$ and the exact
   error from [Two ellipses (1)](TWO-ELLIPSE-BOUND.md) can both
   be obtained over available constants. Compute the error by
   iterating the addition formula. Seek a choice of generator
   and weights from the coefficients, allowing dependence on
   degree. Verify the real sheet, three distinct directions,
   winding number and every auxiliary field used.
3. **Pass** only with an exact path from coefficients to
   settings, the length mark and two boxes of [Paired lengths
   §9.2](PAIRED-LENGTHS.md), then recovery of $X$ from $s$.
   No snapping. A numerical match, a square test, an existence
   algorithm or a family generated by choosing drawings first
   leaves the central question unanswered.

**Stop rule.** Time-box the first symbolic probe to one hour
of compute. If an essential setting still requires the target,
identify that operation and try to prove the obstruction for
the stated class. If the only next move is more weights, more
directions, a height search or another example, stop this route.
An unsuccessful special choice does not exclude three directions.
Pivot to the independent arithmetic test in [Elliptic Shifts
§6, (10)](../algebraic/Wall-Elliptic-Shifts.md). Can one choose
the two smaller helper equations together to force equal square
classes while preserving the independent permutations needed
for reconstruction? Name a mechanism for that equality before
computing. Preserve independent judgment if a better route emerges.

### Read selectively

1. [Wall plan §0 and §2.1](../algebraic/PLAN-wall.md) and
   [current ledger](../algebraic/ledger/INDEX.md). For wall research
   observe the uniformity and scope rules in [AGENTS.md](../../AGENTS.md).
   The user also opened [beyond octics](../beyond-octics/README.md)
   as a separate track for degree-specific work.
2. [Toolkit §§1–2](../algebraic/ledger/FRONTS/engines-and-ppt-primitives.md)
   and the constructors in [Defs.lean](../../Pptc/Defs.lean).
   Check [CLAIMS](../algebraic/ledger/CLAIMS.md) for retractions.
   Read old notes with the notation change of 2026-12-22 in mind.
3. Only if revisiting the Wave derivation in §2, open [TextBox.lean](../../Pptc/Defs/TextBox.lean), especially
   `Glyph.pieces`, `waveMap`, `handleRange` and `outlineAt`. Read
   [text-warp theory §§10, 14.6–14.8](../warp/TEXT-WARP-THEORY.md)
   for the earlier question about first-kind elliptic inversion.
   Skip the archives unless a specific claim needs checking.

## 1. What would count as progress?

The main question is whether $P_{\rm Alg}=P\cap\overline{\mathbb Q}$
equals the real algebraic numbers, where $P$ contains all reals
constructible under `PConstructible`, including transcendentals.
Transcendental intermediates are fair game. Keep $L$ (real solvables),
$M$ (real trinomial closure of $L$), and $M_8$ (also adjoining real
roots through degree eight) separate from both.

The most concrete all-degree target is [Wall-Sym, Theorem S′](../algebraic/Wall-Sym.md)
[proof-review]. Given any totally real irreducible polynomial over
$\mathbb Q$ with full symmetric Galois group, obtain **one** root in
$P$. Check the cited reduction before relying on it. A useful partial
result could instead settle a uniform statement about a whole class
of finite construction sequences.

The recurring gap is preparing the drawing. For every proposed step
write down what is already known, how each new setting is obtained,
the legal operation, and what number can be read back. Circle the
first setting that depends on the unknown answer. Attack that step.
Arbitrary precision, a nonsingular real solution, a large Galois
group or high degree alone cannot certify acquisition.

## 2. Original Wave experiment, completed

See [Wave acquisition](WAVE-ACQUISITION.md) for the results.
The following is the original test plan.

**Hypothesis to test.** Some legal text outlines have a transcendental
ordinate and an algebraic tangent slope. A vertical cut after an
offset might eliminate the integral, while preserving the effect of
the slope. Can this give an inverse operation with settings chosen
in advance and a way to read the original parameter? Can the operation
be used repeatedly to acquire a specified factor?

### A. Derive the actual curve from the constructor

Try one lower-right triangle glyph, single Wave, sideways handle zero.
Hold the width and $d_0=ah>0$ fixed, where $a$ is the vertical handle
and $h$ is the box height. The guide cubics should be vertical
translates. Denote the upper graph by $(x,g(x))$, set $q=g'$, and let
\[
 J(x)=\int_{x_0}^x\sqrt{1+q(t)^2}\,dt,\qquad L_g=J(x_1).
\]
For the sloping edge the expected normalized glyph ordinate is $u$
or $1-u$, with $u=J(x)/L_g$. Check the orientation, translation and
any scale directly. The candidate outline, up to translation, is
\[
 C(x)=(x,g(x)+\lambda J(x)),\qquad
 |\lambda|=(h-2d_0)/L_g .
\]
**Key test.** Measure $L_g$ on the known cubic first. For a desired
positive algebraic magnitude $\ell$ try setting
$h=2d_0+\ell L_g$ and $a=d_0/h$. The single Wave handle has
upper stop $0.2$ in normalized units, so check $\ell L_g\ge3d_0$.
Verify that the guide speed stays fixed,
the handle is legal and a rational crop isolates the edge from the
rest of the glyph. A free choice of an arbitrary guide or an
arbitrary text warp of a drawn graph is unavailable.

### B. Test both directions of the proposed inverse

Write $m=q+\lambda\sqrt{1+q^2}$. For the normal
$(-m,1)/\sqrt{1+m^2}$, signed distance $d$ and vertical line $X=p$,
the candidate crossing condition is
\[
 x-p=d\,m/\sqrt{1+m^2}.
\]
Put $r=x-p$ and $D=d^2-r^2$. A candidate polynomial after squaring is
\[
 [D(q^2+\lambda^2(1+q^2))-r^2]^2
       -4D^2\lambda^2q^2(1+q^2).
\]
Derive it independently. Check leading cancellations, forbidden
denominators, signs, isolation, the actual guide interval and
possible extraneous roots from the other sheet. Use $\lambda=0$
as an algebraic control where appropriate. A generic upper bound
of twelve on the degree for quadratic $q$ says little on its own.

The crossing abscissa is the **known** number $p$. Read its
ordinate too. Try a circle centered at that recovered point of
radius $|d|$ against the cropped predecessor. Prove isolation of
the normal foot, including the scope of any curvature exceptions.
Its abscissa would be the desired $x$. Keep every crop, normal,
and endpoint legal under `restrict`, `offset` and `inter_x/inter_y`.
Prove that the settings can be chosen before the root. Rational
isolating boxes can certify a branch by existence.

### C. Decide whether to invest further

For wall work, write the uniform claim and both outcomes **before**
running a computation. A suggested claim concerns arbitrary finite
affine-offset sequences based on the above translated guides.
After pulling each affine frame back, do the cuts retain the
algebraic slope and allow recovery through every preceding layer?
Can the new first radical be absorbed into the old square-witness
construction, or does it permit a relation previously inaccessible?
Compare with [Offset inverse §§1, 7–8](../beyond-octics/Sextic-offset-inverse.md)
and [Offset ampleness §1](../algebraic/Wall-Offset-Ampleness.md).

* If the inverse works, start from a target polynomial $f$ and work
  in $F[X]/f$. Derive the coefficient identities needed for a cut
  to contain that factor. Try to produce all settings over the
  current field by linear algebra and available small steps.
* If it reduces to a known construction, exhibit the reduction
  including readout. If it fails, locate the first invalid step.
  A failure for one cut does not exclude towers. Move on if the
  remaining setting merely asks for the original root again.
* Time-box the first symbolic probe to one hour of computation.
  On the separate beyond-octics track a genuinely new degree-eleven
  or twelve construction is worthwhile. Keep that conclusion local.

## 3. Independent routes and priorities

Use these percentages as rough guidance across sessions. Follow a
productive lead if the evidence warrants it.

| Effort | Question | First decision |
|---|---|---|
| 45% | Can the full toolkit turn analytic intermediate values into exact algebraic outputs? | Start with the three-direction test at the top. For a different mechanism inspect [invertible length sums §5](../beyond-octics/Sextic-interactions.md) and [power periods](POWER-PERIODS.md). Identify the actual inverse operation and where the unknown endpoint term cancels. |
| 30% | Can one prepare an unbounded family of offset settings from an input field? | Read [Elliptic shifts §§1–6](../algebraic/Wall-Elliptic-Shifts.md). Attack the remaining global square test by varying the initial data or comparing two helper fields. Specify how to draw the helpers in a descending induction. |
| 20% | Can the degree-35 step be avoided or drawn? | In [Legendre shears §§5–6](LEGENDRE-SHEARS.md) try to select the plane so the two remaining forms share a point accessible by small steps. A recoverable line in the first three odd traces leaves only a septic. Require an explicit choice of the line from the input. |
| 5% | Does a new mechanism reach the actual Legendre critical points? | Use §4 only when the new idea predicts a way to recover the settings or avoid them. |

Before repeating period division, check the scopes of
[Toolkit escape](../algebraic/Wall-Toolkit-Escape.md) and
[two offset inversions](../offset-inversion/R6-chains.md). A known
forward integral need not have an available inverse. Following one
stroke twice may collapse to one mark. In the arithmetic route,
[elliptic multiples](../algebraic/Wall-Elliptic-Multiples.md)
[proof-review, external Bombieri–Lang input] limits success along
a fixed rank-gain sequence. It leaves exceptional points and
varying initial shifts open. Higher rank alone does not supply
the missing squares.

## 4. Background before the Wave and ellipse experiments

* **Baseline.** [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
  [Lean] covers all real roots through degree ten over $P$.
  [Sextic reach §1](../beyond-octics/Sextic-reach.md)
  [proof-review, interval] covers degree eleven with at least
  two nonreal pairs. Nine and eleven real roots remain open in general.
* **Best general reduction.** [Legendre shears §5](LEGENDRE-SHEARS.md)
  [proof-review, exact] reduces separable degrees eleven and twelve
  with real roots to small steps $3,6,4,4,3$, one degree-35 equation
  with exactly one real root, then a cubic Bézier and a sextic.
  The degree-35 group can be $S_{35}$. A favorable special choice
  remains possible. The endpoint support on twelve slots is
  $12,10,8,6,4,3,2,1,0$ before any zero-spare cancellation.
* **Named targets.** Let $P_n$ denote the Legendre polynomial.
  Form $f_n(y)$ by removing the factor $c$ for even $n$ from
  $P'_n(c)$, substituting $y=c^2$, then making it monic. For
  $n=23,24$ each $f_n$ is totally real of degree eleven with
  group $S_{11}$ [exact mod p] in [Legendre trees §5](LEGENDRE-TREES.md).
  One exact square per index suffices by division and AllDecics.
  The logarithm in [Power inversion §1](POWER-INVERSION.md)
  vanishes only at an exact critical shear. The
  [rational alternatives](SHEAR-BYPASS.md) solve different equations.
* **Earlier stopping point.** [Lines §§9–10](SHEAR-LINES.md)
  [proof-review, exact mod p, interval] tests a unit-circle coordinate
  $z$ with vanishing moments of orders $\pm1,\pm3,\pm5$. Rational
  degree at most two fails at both inputs. Cubic maps exist and
  all seven directions work. The six real coefficients are still
  unknown as constructions. [Replay](scripts/shear_cubic_map.py)
  verifies the boxes. Increasing the map degree would need a new
  reason to expect coefficient recovery.

## 5. What to leave the following session

Write one short argument stating the input, the construction or
obstruction, its exact scope, and the first unresolved operation.
Save any replay inside the repository. Check the actual nonzero
degrees of the endpoint and the reading in the drawing. Use the
repository's evidence tags, update the touched ledger entries and
append the dated session log. If a new idea truly bypasses the
coefficient problem, make its proof the main artifact.
