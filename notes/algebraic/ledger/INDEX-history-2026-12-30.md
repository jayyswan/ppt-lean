> **Historical snapshot through 252f9b0.** For current results and priorities read [INDEX](INDEX.md).
> The former index follows intact, including its original dates, notation, status labels and superseded tasks.

# Algebraic World — Coordinated Research Ledger (`INDEX`)

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

**Last synthesized:** 2026-12-14  
**Sources unified:**
1. Repo notes `notes/algebraic/` (through 2026-12-11 `Nonic-five-cubic.md`) + Lean ground truth `Pptc/`
2. Authoritative Claude Real Algebraics project `notes/imports/RealAlgebraicsProject/` (Sessions 25–123, through 2026-12-11)
3. Codex research chain `notes/imports/codex-2026-12/` (8 sessions + 31 curated writeups, 2026-12-11 to 2026-12-13)
4. Collaborator notes on Row E for nonics, `notes/imports/collaborator-2026-12-14/` (2 PDFs), checked in `notes/algebraic/Collab-nonic-rowE.md`. **Their $M$ is our $P$.**

**Separate tracks** (opened by the user; not wall research, so `AGENTS.md` §5 does not apply):
- [Beyond octics](../../beyond-octics/README.md) (opened 2026-12-22). [Degree ten](../../../Pptc/Algebraic/Decic/AllDecics.lean) holds in every signature [Lean]. [Degree eleven](../../beyond-octics/Sextic-reach.md) holds with at least two nonreal conjugate pairs [proof-review, interval, exact]. [Four odd traces](../../beyond-octics/Odd-traces-11-12.md) and [sextic interactions](../../beyond-octics/Sextic-interactions.md) give coefficient families including totally real inputs [proof-review, exact]. [Offset inverse](../../beyond-octics/Sextic-offset-inverse.md) recovers the slope and individual squares for general members of a tower family and gives a finite auxiliary system for every degree and signature above ten with a real root. Constructibility of its auxiliary field and unrestricted degrees eleven and twelve remain open.
  [Degree twelve with two real roots](../../beyond-octics/D12-two-real.md) (2026-12-30): the $P$-line route in $V(p_1,p_3,p_5)$ breaks at a $P$-point on a curve of degree $\le720$; no real obstruction [proof-review, numerical]. Open.
  [Elliptic 11-division](../../beyond-octics/Level11-sextic.md) [proof-review, exact] gives all $11^r$-division over $P(i)$ on curves over $P$ by one sextic crossing and radicals. §§6–7 give an infinite family of Jacobi values of degree $60\cdot121^{r-1}$.

---

## 1. Where Things Stand (Executive Summary)

**[Inside the section proof](../Wall-gln-Internals.md) · 2026-12-30 UTC
[proof-review, exact controls].** Filling a single stable puncture
already gives a section of the filled group. Deprioritize this
use of the release for selecting sections. [Mixed lifts](../Wall-Mixed-Lifts.md)
strengthens the earlier failure on a pointed proper curve.
A lower section through arbitrary $A_5$ layers can be defined
over the original number field, yet **every** full lift over $T$
can fail finite descent. An abelian kernel of exponent two
suffices to detect failure. The choice of lower section matters.
The general point and root questions remain open.

**[Proper sections](../Wall-Proper-Sections.md) · 2026-12-30 UTC
[proof-review, exact controls].** Following the constantterm review,
a full section over Taylor's field descends to a number field iff
its finite geometric projections have bounded Galois orbit sizes.
On one fixed proper curve it can agree with a point on all solvable
and all perfect quotients yet require fields of unbounded degree.
Geometric towers with steps of degree five already detect this.
The negative result concerns a chosen section. Finding one with
bounded orbits and the general point question remain open.

**[Taylor sections](../Wall-Taylor-Sections.md) · 2026-12-29 UTC
[proof-review].** For (MS-C), bounded finite descent including
nonabelian tests is automatic if the number field inside $L,M,M_8$
or $P_{\rm Alg}$ can grow with the bound. Even one fixed adelic
tuple can force unbounded degree. Some birational sections over
the totally real solvable field have no point interpretation.
This leaves other sections and direct point constructions open.

**[Constantterm review](../../generalization/CONSTANTTERM.md) ·
2026-12-29 UTC [proof-review].** [Modular values](../../generalization/MODULAR-VALUES.md)
extends elliptic division to holomorphic forms with constructible
Fourier data and their derivatives for levels supported on
$2,3,5,7,11$ at real $j\in P$. All levels work at CM. This includes
Jacobi theta at torsion arguments. [Section descent](../Wall-Section-Descent.md)
shows why testing finitely many covers cannot supply the missing
affine point below without additional restrictions. No wall closure.

**[Global factors](../Wall-Global-Factors.md) ·
2026-12-29 UTC [proof-review, exact controls].**
The original local branches can belong to one irreducible
polynomial even over prescribed finite extensions. Its degree
can be forced to be at least $n!$. A different offset
construction reduces the full $P$ wall to one embedding of
every totally real field of **odd squarefree field discriminant**
in any unbounded set of degrees, with arbitrary finite splitting
lists per degree (§6). For direct acquisition, §8.4 replaces
all square ratios by one rational square test (11) for every
input. Another option is one large-degree point on (13) in
a real cyclic field. The latter fields exist at every large
2-power degree with fixed tests independent of class number.
The required global points remain open. No closure for
$P_{\rm Alg}$, $M_8$ or $M$.

**[Available factors](../Wall-Available-Factors.md) ·
2026-12-29 UTC [proof-review, exact, exact mod p].**
A hidden square ratio forces a linear factor with rational
settings for families of unbounded degree after any fixed
duplication depth. A plane through order-eleven contact
produces totally real symmetric examples outside any finite
list of general rational lines and planes, even with arbitrary
towers of those sections and steps through degree ten from
the rationals. The small-factor proposal on the original
fixed pencil therefore fails for some inputs. Adaptive
families and higher-degree constructible factors remain open.

**[Forcing the coefficient condition](../Wall-Iterated-Preliminary.md)
· 2026-12-29 UTC [proof-review, exact, interval].** For every
separable degree-$n$ input with a real root, $n\ge11$,
repeated rational duplication puts the original fixed-pencil
hypersurface within reach of one common shift or a final
quadratic change. [Direct quadratic](../Wall-Quadratic-Preliminary.md)
uses $4n+4$ metrics and no iteration, choosing a rational
weight line or plane after the input. Both give simple real
parameters. Constructing one in $P$ remains open.

**[Inverse offset hypersurface](../Wall-Offset-Inverse-Hypersurface.md)
· 2026-12-29 UTC [proof-review, exact mod p].** Recover both
an unknown rational function and the unknown weight point
from a general member of a hypersurface for odd $n\ge37$
or even $n\ge72$. When $n=k2^{k-1}$, this hypersurface
has a birational parametrization and dense rational totally
real symmetric examples. Removing fixed intersections from
a pencil on the earlier matched curve leaves moving degree
at least $n!$ (§6). The arbitrary-input weight is still open.

**[Changing the generator into an offset equation](../Wall-Offset-Hypersurface.md)
· 2026-12-29 UTC [proof-review, exact, exact mod p].** The last
nondominant polynomial change expands the earlier factor loci
to a hypersurface with a recoverable change. For an arbitrary
separable input of degree $n\ge11$ with a real root, one rational
pole and a fixed rational pencil reduce all the settings to one
simple real auxiliary root. Acquiring that root is open. A known
forward rational function of all slopes permits a separate
generic recovery of a missing weight. No change to the unrestricted
bound of ten. [Current handoff](../../generalization/PLAN-algebraic-acquisition.md).

**[Homogeneous offset crossings](../Wall-Projective-Offsets.md) · 2026-12-29 UTC
[proof-review, exact, exact mod p].** A general member of the
degree-$n$ factor loci in §6 recovers the metrics and squared
weights up to a degree-$k$ centre equation. For $N=k2^{k-1}$
there are totally real rational $S_{N-j}$ inputs for $0\le j\le4$
with one nontrivial square class and no individual square even
in the splitting field. [Replay](../scripts/WALL_projective_real.py)
checks a dense polynomial of degree 192 through both crossings.
The inverse applies on restricted coefficient loci. The general
bound remains ten. See the [acquisition handoff](../../generalization/PLAN-algebraic-acquisition.md).

**Exact PowerPoint root acquisition · 2026-12-28 UTC.**
Read the [current handoff](../../generalization/PLAN-algebraic-acquisition.md)
first. The third-rotation and independent helper tests below
leave the general degree bound at ten.

**[Algebraic length bound](../../generalization/ALGEBRAIC-LENGTH-BOUND.md)
[proof-review, exact].** For any curve with a higher pole in
the length differential, (2) bounds the degree of an algebraic
endpoint over the data of (1). This includes nonreal conjugates.
No bounded number of ellipse metrics suffices in such towers
for all degrees, regardless of weights or depth. Even one
bounded-size active square class per mark suffices for this
obstruction. The three-direction degree bound of 16,600 leaves
the Legendre tests open.

**[Independent helper comparison](../Wall-Helper-Comparison.md)
[proof-review, exact].** At a fixed symmetric input and generator,
only finitely many pairs in Elliptic Shifts §6 can succeed.
Odd helper degree requires individual projective successes.
Even degree allows only a computable finite list of twists
from the target field. Existence with a moving generator is open.

**[Residual helpers](../Wall-Residual-Helpers.md) [proof-review, exact].**
In (3), producing all orbits by dividing one square identity
requires residual degree growing at least logarithmically in
the primitive input degree. Includes moving generators and
arbitrary factorizations over the data field. Outside the
coefficient range (2) the method leaves the problem open.

**2026-12-28 UTC · [Two ellipse directions](../../generalization/TWO-ELLIPSE-BOUND.md)
[proof-review, exact].** The exact length correction has degree
at most $a^2+b^2$ for unequal primitive magnitudes. This rules
out $1:3$ towers as a source of new $A_n$ sections for $n\ge11$.
For any weights the two-direction mark in §1 admits at most ten
real conjugates of such a target. Thus neither Legendre input
is reachable directly in this class. For totally real targets
the alternating action survives towers with $a^2+b^2<2n$.
The larger unrestricted towers and three directions remain open.

**2026-12-28 UTC · [Testing positive marks](../../generalization/ELLIPSE-ROUNDTRIP.md)
[proof-review, exact, numerical].** A shared finite search and
two-box simulation recover a quadratic and a reciprocal quartic.
Both are solvable controls. For $k$ distinct rotations with
primitive integer weights $a_i$, the elliptic sum map has degree
$2^{k-1}\sum_i a_i^2$. Thus two directions with equal magnitudes
or ratio $1:2$ cannot supply a new $A_n$ section for $n\ge11$
in the towers of §2. See the two-direction refinement above.

**2026-12-28 UTC · [Choosing the ellipse](../../generalization/ORIENTATION-SEARCH.md)
[proof-review, exact].** For a specified real $A_n,S_n$ root
of degree $n\ge11$, Theorems A and B decide the length mark
(1) on paper. The axis ratio, doubled rotations and a projective
change are all free over a fixed available number field as in §8.
This uses external effective Vojta. A separate fixed-coordinate
result for cyclotomic recipes avoids it. The rational filter is
implemented. §6 also bounds all projective quadratic witnesses
at a fixed generator. [Four fixed shifts](../Wall-Four-Fixed-Shifts.md)
[proof-review, exact] gives fixed-field finiteness with all twists
and at least seven distinct squared conjugates, using external
non-density. No general supply of settings or new root obtained.

**2026-12-28 UTC · [Rotated ellipse marks](../../generalization/PAIRED-LENGTHS.md)
[proof-review, exact, numerical].** Given a target polynomial,
one eccentricity and a finite list of rotations, §10 determines
all distances and levels of (8) over a supplied number field.
Two boxes recover the normal of the marked arc. See the entry
above for choosing the settings in two scopes. §§1–7 give a tower
obstruction for mismatched elliptic lengths and an exact mixed
Wave–ellipse identity. No new general degree or wall closure.

**2026-12-28 UTC · [Wave diagonal inverse](../../generalization/WAVE-ACQUISITION.md)
[proof-review, exact, exact mod p].** Vertical cuts recover the
original parameter at arbitrary offset depth. A single cut has
eight-dimensional families in degrees eleven and twelve with
recoverable settings and totally real symmetric examples. At
23 and 24 neither given critical-square input fits this single
offset. [Length cancellation](../../generalization/OFFSET-LENGTH-CANCELLATION.md)
[proof-review, exact] rules out creating an algebraic length
primitive by noncanceling offsets on the listed bases and
corrects R1 §4. The general degree bound stays at ten. The wall
and construction of the two critical shears remain open.

**2026-12-28 UTC · [Lines on three odd traces](../../generalization/SHEAR-LINES.md)
[proof-review, exact, exact mod p, interval].** The circle
prescription at 23 and 24 has sharp rational map degree three.
Both cubic solutions have seven usable directions. Constructing
the coefficient data in $P$ remains open. Positive results
include the three frequencies $11,7,3$, hidden conic and cubic
families and a nine-dimensional family of degree-eleven inputs
with recoverable quadratic maps. The general degree bound is ten.

**2026-12-27 UTC · [Rational shears](../../generalization/SHEAR-BYPASS.md)
[proof-review, exact, exact mod p].** For every $n\ge3$, a
slope-one shear on exponent $1+1/n$ and a vertical offset
crossing give degree $(2n+2)^j$ with $4^j$ real conjugates.
The preceding exponent gives $6^j$ with a horizontal cut.
At 23 and 24 the single vertical readings have groups $S_{48}$
and $S_{50}$ even with integer distances. These alternate
inverses leave the Legendre critical points open.

**2026-12-27 UTC · [Elliptic multiples](../Wall-Elliptic-Multiples.md)
[proof-review].** With the initial elliptic curve and $S_n$
field fixed, only finitely many multiples of a rank-gain point
admit a further projective shift of joint degree $<2^{n-6}$.
This includes $n-5$ throughout the proposed range. The arithmetic
result invokes external Bombieri–Lang. Exceptional points and
varying initial shifts remain open.

**2026-12-27 UTC · [Nonzero Legendre shears §§5–6](../../generalization/LEGENDRE-SHEARS.md)
[proof-review, exact, exact mod p].** All signatures with real
roots in degrees eleven and twelve reduce to one degree-35
equation having just one real root after small steps, then a
cubic Bézier against a sextic. The auxiliary root is open.
[Shear offsets](../../generalization/SHEAR-OFFSETS.md) gives
a different reduction for every totally real degree.
[Two sextics §4](../../generalization/MUTUAL-GRAPHS.md) yields
certified approximations at 23 and 24. Exact shears there,
unrestricted degrees eleven and twelve, and the wall stay open.

**2026-12-27 UTC · [Legendre inverse trees](../../generalization/LEGENDRE-TREES.md)
[proof-review, exact, exact mod p].** One fixed rational power graph
for every odd $d\ge5$ yields widths of degree $d^k$ for all $k$.
Their sharp polynomial degree cost in $r$ parallel rounds is
$d^{\lceil k/r\rceil}$ with solvable steps free. A separate tower
hierarchy by allowed nonreal pairs is strict at every step with
witnesses in $P_{\rm Alg}$. The degree-920 width below extends to
$20\cdot46^k$. The next two nonzero shears remain open over $P$.
No general degree or wall change.

**2026-12-27 UTC · [Power inversion](../../generalization/POWER-INVERSION.md)
[proof-review, exact, exact mod p].** The Legendre derivative test
classifies algebraic arc lengths of affine rational power curves.
The inverse gives a box width of degree 920 over $\mathbb Q$ with
an $S_{46}$ section. [Power periods](../../generalization/POWER-PERIODS.md)
[proof-review, exact] gives a linear separation from all lower genera
for lengths of $y=x^{p+1}$ at each odd prime $p$, and full period
matrices of a family in every genus. These full-$P$ results leave
the all-signature degree bound at ten and the wall open.

**2026-12-25 UTC · [Sextic reach](../../beyond-octics/Sextic-reach.md) [proof-review, interval, exact].** A split quadric cone gives the missing two-pair trace construction in every degree $n\ge10$. In degree eleven the tail has degree six. A real line with two nonreal pairs then gives (MS-C) for all smooth plane curves of degree eleven over $P_{\rm Alg}$ and $P$. The all-degree wall remains open. [Sextic Abel](../../generalization/SEXTIC-ABEL.md) [proof-review, exact] gives a holomorphic genus-two integral and transcendental values linearly independent modulo elliptic integrals of all three kinds and logarithms with algebraic data.

**2026-12-23 · [Moving Gonality](../Wall-Moving-Gonality.md) [proof-review]: the moving-configuration lemma is false for two forms.** Offset Gonality Thm 1 has no relative version over moving configurations for $b\le4$: rational families with any number of moving slots carry two honest forms, one moving (Theorem N, [exact]); the Helper Gonality §6 bound fails at helper degree two. Labelled repair: Helper Gonality Thm A needs $k_t\ge4$ or a non-square $A+tB$ (no downstream change). The family node of Arena B now reads (MOG$_3$; $F$), three forms, threshold sharp; break point (MOG$_3^s$), a section count uniform in degenerate fibres. Wall status unchanged.

**2026-12-23 · Arena B mechanisms decided in scope; two audits; toolkit escape (eight parallel tracks, [proof-review]).** No missing root; wall status unchanged. Mordell–Weil families carry at most two forms ([Rank Growth](../Wall-Rank-Growth.md) Thm RS, Cor. MW); solvable-point theorems act only through genus $\le4$ curves and are subsumed by the gonality route ([Solvable Points](../Wall-Solvable-Points.md) Thm 3.7); infinite shift fields reduce to projective witnesses over number fields ([Infinite Bases](../Wall-Infinite-Bases.md) Thm I; Lemma F's reading re-scoped to honest witnesses); five further mechanisms settled, incl. wall ⟺ $P_{\rm Alg}$ hereditarily Pythagorean ([Fresh Mechanisms](../Wall-Fresh-Mechanisms.md)); arc length transfers torsion data and never creates it ([Toolkit Escape](../Wall-Toolkit-Escape.md), Front 5); lead (RU) reduced to a covering-gonality statement for horizontal curves ([RU Families](../Wall-RU-Families.md)). Audits: [Witness Traces](../Audit-Witness-Traces.md) and [Elliptic Shifts Thm 1](../Audit-Elliptic-Shifts.md) pass with small repairs. Next: Offset Gonality for moving configurations (PLAN-wall §4).

**2026-12-22 · [Witness Traces](../Wall-Witness-Traces.md) [proof-review]: Arena E closed.** Every field that makes forms honest at $s$ contains the trace field generated by the twisted traces $\sum_{i\in O}s_i^k\sqrt{Q(s_i)}$ (Theorem T, elementary), and for totally real $f$ that field is in $P$ iff the $E$-conjugates of $s$ are (Cor. T2). Entangled witness fields are therefore the target restated. The square-certificate program has **one arena**: projective witnesses over shift fields (Arena B). Next: Arena B with a named positive mechanism. Wall status unchanged.

**2026-12-22 · [Audit](../Audit-Entry-Steps-Odd-Towers.md) and [Quadratic Layer](../Wall-Quadratic-Layer.md) (R-d, R-c).** Entry Steps Thms A, C, Prop. 3.2 and Odd Towers General C′, E, F pass the audit and are now [proof-audited] (same model family); scripts were rerun. R-c is done: one quartic, $\sigma^2=\Delta w^4+2pw^2+1$, governs both two-form constructions. The quadratic layer is finite per generator, with no bound and no many-pairs mechanism, so the line stops. **Next: Arena E** (Entry-Steps §5 Next 1, positive side first). Wall status unchanged.

**2026-12-22 · Direction: all wall effort on square certificates ([Wall-Review-2026-12-22](../Wall-Review-2026-12-22.md) §6, Jason left the choice to the review).** Over $P$, enough points on the certificate curves is equivalent to the wall, and the drawing side is audited. Two arenas: **B**, base-field points with the generator moving (first: the quadratic layer of Odd Towers Prop. E); **E**, entangled auxiliary fields through root-free entry steps (Entry-Steps (NE), Next 1). Audit Entry-Steps A/C and Odd Towers C′/Prop. E first. The Ampleness Ladder "do not attack" was an assessment, not a rule: (A2) not recommended, (A4) is part of Arena B. Not scheduled: R5 one-step exclusions and loop measures, R4.

**2026-12-22 · [Wall-Review-2026-12-22](../Wall-Review-2026-12-22.md) (review, no new mathematics).** Priority order reset. The R5 line had drifted into a per-engine census of one-step exclusions (Tschirnhaus-Stable, Tschirnhaus-Adjoint, Chebyshev-Moment, Engine-S-Conductor); these are paused, and AGENTS §5.8 / PLAN-wall §0.1 now say that shrinking a one-step no-go's exceptional set is not a session result. The offset line's break point (HJ) has the shape of (B-ar). Next: audit Entry-Steps → R5 from Entry-Steps Theorem C (towers) → one quadratic-layer session on the offset line → R4 once (PLAN-wall §4).

**2026-12-22 · [Entry Steps](../Wall-Entry-Steps.md) [proof-review].** Auxiliary witness fields collapse: if the Galois closure of $E$ does not contain $N$, every honest witness over $E(s)$ is a projective witness over $F(s)$ with scalar in $F$ (Theorem A, all $n\ge5$, both parities). The entangled fields $J_t$ show this is sharp. In any tower, the step at which $N$ enters has degree $\ge n$, adjoins a root of $f$ if the carrying constituent has degree $n$, and otherwise has degree $\ge2n$ for $n\ge7$, $n\ne8$ (Theorem C, any base; GAP sweep). Offset-line auxiliary freedom and Loop3's "other $A_D$-field" gap reduce to root-free entry steps of degree $\ge2n$: break point (NE).

**2026-12-22 · [Chain Check](../Wall-Chain-Check.md) and [Odd Towers General](../Wall-Odd-Towers-General.md) [proof-review].** The ES → Nearby Poles → drawing chain passes an end-to-end check on planted inputs; the guard readout is a tangency (legal) and is optional. Theorem C′ removes the pencil from Odd Narrow C: for odd $h^+(K)$, honest odd-tower helper shifts are points of the genus-$\lfloor(n-1)/2\rfloor$ curve $v^2=\prod(x+s_j^2)$, for every $n\ge5$. New break point (HJ), strictly smaller than (CYC). Conjugate quadratic pairs are elliptic (Prop. E); fixed shift sets give at most two forms (Lemma F, genus $1+2^{m-1}(m-2)$). Random-model finiteness is contradicted by ES Thm 1 itself (Remark H). Wall status unchanged.

**2026-12-22 · [Odd Narrow](../Wall-Odd-Narrow.md) [proof-review], positive direction.** For targets with odd narrow class number, the Elliptic Shifts square test reduces to even valuations (Lemma S). Genus theory keeps $h^+$ odd in towers of one-prime cyclic $2$-power fields (Theorem G). Rational shifts become points on $v^2=N(t+Y)$ (Prop. R). An ES helper in such a tower closes the step with no character test and no helper drawing (Theorem C; odd $n\ge11$, $n\ne2^m+1$). Open: existence of such a cyclic helper (CYC), heuristically rare. Wall status unchanged.

**2026-12-22 · [Helper Gonality](../Wall-Helper-Gonality.md) [proof-review].** The Governing Field break point loses an explicit stratum. If the moving generator is a rational substitution in fixed slots of weight $b$ (fixed, Möbius and translated generators have $b\le2$), then (T1) and (T2) fail generically for every helper orbit of degree $2\le k_t<B(\lfloor n/2b\rfloor-2)/\operatorname{gon}\Gamma$, with $B(m)=m(m+1)+2$. *Why:* the helper curve would be a low-gonality curve of square witnesses, which Offset Gonality Thm 1 forbids. At the offset line's helper degrees this excludes $b\le2$ for $n\ge28$ (rational base) and $n\ge44$ (genus one), and in general $b\lesssim\frac12\sqrt{n/\gamma}$. Remaining break point: high-weight or rigidly split families with the Helper Nodes nodes. The density route is confined but **not proven dead**; the "closed in practice" wording below is a heuristic and is amended. Wall unchanged. [Checks](../scripts/WALL_helper_gonality.py) [exact].

**2026-12-22 · [Helper Nodes](../Wall-Helper-Nodes.md) [proof-review].** The Governing Field break point is confined. If an Elliptic Shifts character vanishes on a family (over any base curve, $u$ of polar degree $m$), the helper curve must have singularities off its base points of total $\delta\ge(1-2^{1-2g})k^2m$ (Hodge index on the 2-torsion cover; $\ge\frac12k^2m$ for a single class). The exact helper genus is $1+k(\gamma-1)+km(n+p+k-3)-\delta_{\rm nb}$. Node-free families are dense and always fail. The surviving stratum has negative expected dimension in every degree, so the density route to (CV) was judged closed in practice unless a structural mechanism forces the nodes (heuristic; amended above: not proven dead). Wall unchanged.

**2026-12-22 · [Governing Field](../Wall-Governing-Field.md) [proof-review].** The governing-field mechanism for the open Elliptic Shifts step is closed. At a fixed generator all three square tests fail generically (Lemma 1). On any parameter family where a test fails generically its successes are thin (Theorem GF), so Chebotarev, governing-field and density methods cannot find a preparation. They could succeed only on a family with identically vanishing character. Over a function field that is a 2-torsion class on the helper curve (Prop. F); this is the new break point. Wall status unchanged. [Checks](../scripts/WALL_governing_field.py) [exact].

**2026-12-21 · [Joint Families](../Wall-Joint-Families.md) [proof-review].** At the open Elliptic Shifts step ($r_0=3$ rational forms, $k=n-5$ projective helpers, helper field varying) no family of solutions is parametrised by a rational curve (Theorem U, for all $k\le g(D_Y)$) or by a genus-one curve (Theorem E, for $k\le2^{n-2}-n$). The same holds for abelian varieties containing elliptic curves. With a fourth rational form the variety would be of general type for every $k<g$ (Theorem G). The step is now an arithmetic demand for individual points, of (B-ar) type. Wall status unchanged. [Checks](../scripts/WALL_joint_families.py) [exact].

**2026-12-21 · [Joint Variety](../Wall-Joint-Variety.md) [proof-review].** The simultaneous-square variety $X_{n,m}$ is of general type iff $\min(n,m)\ge4$. With helper columns taken up to scalar (projective witnesses) it is of general type iff $n\ge5$. So no covering family of rational, genus-$\le1$ or abelian solutions gives a fourth form with a fixed helper field. With the helper field varying the same holds for $n\ge2k+3$ (projective, $k\le12$). The open Elliptic Shifts step ($k=n-5$) is outside the certified range. Sporadic points are untouched, and the wall status is unchanged. [Checks](../scripts/WALL_joint_variety.py) [exact].

**2026-12-21 · [Elliptic Shifts](../Wall-Elliptic-Shifts.md) [proof-review].** For every totally real $S_n$ input, $n\ge9$, two fixed rational positive shifts give simultaneous squares in the original field at a primitive slope. The proof uses the December 19 Sha finiteness preprint cited in §1. This leaves $n-5$ forms. Independently, §4 makes a remaining square test everywhere unramified and split at any preassigned finite list of places. [Checks](../scripts/WALL_elliptic_shifts.py) [exact]. Global triviality of the character and real closedness remain open.

**2026-12-21 · [Joint variation](../Wall-Joint-Witness.md) [proof-review].** For $n\ge15$ no rational formula for the generator over generic coefficients supplies the smaller helper in Reciprocal Lift. Finite lists of algebraic rules returning candidates over the input number field miss totally real $S_n$ inputs in every real open box. Unbounded arithmetic choices remain open. [Second audit](../Audit-Reciprocal-Lift-Second.md) [proof-audited] confirms Reciprocal Lift Theorems 1, 4 and 5 and the Nearby Poles endpoint in an independent session of the same model family.

**2026-12-21 · [An odd orbit of forms](../Wall-Reciprocal-Lift.md) [proof-review].** For every totally real degree-$n$ input with $n\ge9$, the first slope can be chosen with enough further forms in a single odd orbit. The whole product is witnessed up to scalar and every individual norm has the required square class. One proper subproduct would give all individual witnesses. For $A_n,S_n$ this has a [coefficient test](../scripts/WALL_orbit_test.py) [exact controls]. Forcing it remains open. Smooth reciprocal curves cannot supply the forms in degree at least 26 while a root is missing. No real-closedness conclusion.

**2026-12-21 · [Two nearby poles](../Wall-Nearby-Poles.md) [proof-review].** In full $P$, $n-3$ positive definite square forms suffice without degree descent or a parity exception. Two offsets intersect after a placement obtained from a real quadratic. [Exact tests](../scripts/WALL_nearby_poles.py) [exact] include a case where neither individual line equation has a real direction. For the rational toolkit bases in §6 even a higher cover of either square curve by one offset source would require the totally real roots to be available already. Supplying the simultaneous forms for arbitrary input is open.

**2026-12-20 · [Two offset curves](../Wall-Double-Offsets.md) [proof-review].** The unbounded product construction works in full $P$. Both drawings are recovered from the polynomial and first shifts, with [512 real crossings](../scripts/WALL_double_offsets_out.json) [exact]. A pole test blocks the matching ordinary trace norm after separation. A plane ordinate gives a trace partner, but no birational plane model of either square-witness curve comes from rational-base offsets while a root is missing. This needs no retained alternating group. Higher covers and individual arithmetic choices remain open.

**2026-12-20 · [Square sections](../Wall-Square-Sections.md) [proof-review].** Full $P$ recovers ellipse crossings in degree $k2^k$ and tilted crossings in degree $k2^{k+1}$ with a genuine three-index term for the chosen pole space. The [64-root](../scripts/WALL_square_sections.py) and [128-root](../scripts/WALL_square_tilt.py) controls certify $S_{64}$ and $S_{128}$ [exact]. From arbitrary totally real $f$ one can also construct auxiliary inputs with matching degrees and prescribed squares. Their unique relation can require products of all the radicals. Acquiring enough of those auxiliary roots would draw $f$ and remains open.

**2026-12-20 · [Reciprocal extensions](../Wall-Reciprocal-Extensions.md) [proof-review].** The reciprocal construction extends to the full Ampleness Lemma 1 class: $S_N$ norms of degree $(k+3)2^k$ with all real roots in $P$ ([controls](../scripts/WALL_reciprocal_towers.py) [exact]). Iterating it produces no new symmetric fields without special members (Prop. I). Descent to conjugate slots on $S_f$ is equivalent to the wall target (Theorem D), so it is not a smaller step. New open node (RD$_f$): reciprocal domination of curves of gonality $>D$ on $S_f$. No new root.

**2026-12-20 · [Reciprocal sections](../Wall-Reciprocal-Sections.md) [proof-review].** Full $P$ draws the real fibres of (6), a class of curves of unbounded gonality with symmetric projections and totally real intervals. For $k\ge5$, a general totally real input of the $2k$-dimensional family (4) reduces from degree $k2^{k-1}$ to degree $k$ by reconstructing the shifts. The [explicit test](../scripts/WALL_reciprocal_input.py) [exact] starts with 81 coefficients, recovers a quintic and certifies all 80 real roots with group $S_{80}$. This leaves arbitrary totally real input open.

**2026-12-20 · [Offset towers](../Wall-Offset-Towers.md) [proof-review].** With $A_D$ retained on the roots, direct factorizations into steps of degree $<D$ fail on the linear-shift curve and every line of quadratic forms ($D\ge7$), and on the full witness surface ($D\ge9$). The obstruction allows Galois steps over the base of arbitrary degrees. Auxiliary covers can escape at the costs in (2)–(3). Nonlinear curves and isolated arithmetic choices remain open. [Exact controls](../scripts/WALL_offset_towers.py) [exact]. No new root acquired.

**2026-12-20 · [Offset curve induction](../Wall-Offset-Gonality.md) [proof-review].** For every separable input of degree $D\ge28$, every curve of positive definite square witnesses on $S_f$ has geometric gonality $>D$. This rules out $(\mathrm{CI}^{\flat\flat})$ in large degree. After the first-square shift, a second witness on generic input requires total algebraic degree at least $D$ for $D\ge97$. Arithmetic choices and longer towers remain open. [Exact checks](../scripts/WALL_offset_gonality.py) [exact]. No new root acquired.

**2026-12-20 · [Moving the line in the offset construction](../Wall-Offset-Moving-Line.md) [proof-review].** Under induction on degree over $P$, $n-3$ simultaneous square forms suffice for even $n$ and for odd $n$ passing the pole-content test. The general $n-2$ statement without lower-degree hypotheses is unchanged. The source of enough simultaneous squares is open. [Symbolic checks](../scripts/WALL_moving_line.py) [exact].

**2026-12-20 · [Rational changes before a sine crossing](../Wall-Rational-Generators.md) [proof-review].** In either direction a degree-$d$ rational map to or from a scaled $T_n+aY+b$ generator has a sharp dominance threshold $2d+3\ge n$. For $n\ge3d+5$ the relative generic map is recoverable after normalization. At equality $n=2d+3$ the two generic generator counts give arithmetic obstructions to preparation by unlimited octic steps for odd $n\ge13$, starting with any fixed number field. Full $P$ only. [Exact checks](../scripts/WALL_rational_generators.py) [exact] recover nonlinear changes on dense totally real $S_n$ inputs. Real closedness remains open.

**2026-12-19 · Steering (Jason): offset line back to the general certificate.** The [Generators](../Wall-Offset-Generators.md), [Pair-Readout](../Wall-Offset-Pair-Readout.md), [Ramification](../Wall-Pair-Ramification.md) and [Affine-Readout](../Wall-Affine-Readout.md) entries below work inside two Chebyshev test families whose real roots are already in $P$ (Generators §1). They put no new number in $P$ and do not transfer to a general $f$. That sub-line (residual rows, pair labels, degree-15 label) is **parked**. The open step on the offset route is the general square certificate of [Wall-Offset-Ampleness](../Wall-Offset-Ampleness.md) §5 for totally real $S_D$ targets over $\mathbb Q$: produce an exceptional solvable shift without first solving $f$. Rules and acceptable outputs: [`PLAN-wall.md`](../PLAN-wall.md) §0.3.

**2026-12-19 · [Form surface as a generalised Kummer surface](../Wall-Offset-Kummer.md) `[proof-review]`.** Second session on the §0.3 target.
- The planned Reider/"very general" step is withdrawn on scope grounds.
- Theorem K: $S_f\cong\mathrm{Sym}^2(C_f)/V$, so the Ampleness curve and the form surface are one object; Theorem A points are the untwisted case.
- $H^2(S_f)=\mathbb Q\oplus\bigoplus_{|I|\ge4}\Lambda^2H^1(H_I)$. For every $f$ this gives a linear relation (R) on intersections with the $2^{D-1}$ lines. For group $\supseteq A_D$ (Zarhin): the lines span NS, $\rho=2^{D-1}-\binom D2$, and $\Gamma^2$ is exact.
- Theorem W: $A_D$-stable curves other than lines have degree $\ge\frac14\min_{|D-2w|\le\sqrt D}\binom Dw$ ($\gg2^D/\sqrt D$; 21 at $D=9$), against $D$ in Theorem L.
- Break point (CI$^{\flat\flat}$); gonality untouched. No target closed. Checks `[exact]` (`scripts/WALL_form_surface_kummer.py`).

**2026-12-19 · [General certificate: the form surface](../Wall-Offset-Certificate.md) `[proof-review]`.** This is the first session on the §0.3 target.
- Theorem P: certificates may use any constants in $P$. Then $\deg_P(s)-2$ points of the surface $S_f=\{w^2\in\langle1,X,X^2\rangle\}$ suffice. Over the largest Galois-stable field $\tilde E$ with real part in $P$, a single totally real, totally positive definite form with $\ge D-2$ conjugates suffices. This answers the larger-field question with yes.
- $S_f$ is a smooth complete intersection of $D-3$ quadrics, of general type for $D\ge7$. Its only lines lie over degenerate forms.
- Decided no-go theorems for every $f$ with group $\supseteq A_D$, over $\tilde E$: no rational or elliptic curves besides $\ell_0$ ($D\ge9$), no curves of degree $<D$ ($D\ge11$), covering gonality $\ge D-4$.
- An induction on $D$ through low-gonality curves on $S_f$ would prove the wall. It breaks at (CI$^\flat$): sign-free curves of degree $\ge D$ with gonality $\le D-1$.
- The `Wall-Dependent-Crossings` checks were rerun and pass. No target closed.

**2026-12-19 · Full $P$ only.** [Offset construction](../Wall-Offset-Ampleness.md) `[proof-review]`. In degree $D\ge5$ one sufficiently high-degree solvable point parameter on a specified intersection of $D-2$ quadrics over $\mathbb Q$ gives all real roots. The curve already has a rational point. Thus ampleness of $\mathbb Q^{\rm solv}$ suffices `[conditional]`. No unconditional closure, and no transfer to $M$ or $M_8$. The remaining arithmetic test is in §5 and [front 4](FRONTS/trinomial-and-PRC.md) §4.

**2026-12-19 · [Offset audit](../Wall-Offset-Audit.md) and [single-orbit test](../Wall-Offset-Sweeps.md) `[proof-review]`.** The author recheck passed. Forcing a square product over $4n$ constructible shifts fails to force a square at even one shift, in two infinite families. Fixed-cut finiteness also has a precise scope. Other shifts and the general construction remain open.

**2026-12-19 · [Pair products and nonnormal fields](../Wall-Offset-Pairs.md) `[proof-review]`.** In every degree $n\ge5$ there are Chebyshev auxiliary orbits with only the full-product relation among $4n$ shifts. A nonnormal field can supply the square witnesses. With unchanged target group $A_n$, the smallest field degree for the $n-2$ offset forms before solvable closure is $2^{d(n-2)}$, $d=n-1$ in odd degree and $n-2$ in even degree. Real generators exist. Their construction in $P$ remains open.

**2026-12-19 · [One offset generator](../Wall-Offset-Generators.md) `[proof-review]`.** Both Chebyshev families above admit a direct drawing of every real target root in every degree. The real generator of a single projective field can then be drawn if at most six nonreal roots remain. For $n\ge9$ one positive residual value of degree $2^{d-2}$ suffices. On infinite subfamilies neither proposed scalar admits a direct fractional linear Engine S readout. The general generator question and real closedness are open.

**2026-12-19 · [Positive sum via pair labels](../Wall-Offset-Pair-Readout.md) [proof-review].** In the preceding setting, for $d\ge8$ nonreal rows the minimum largest step for one positive sum in an unrestricted real algebraic tower is 15 at $d=8$ and $\binom d2$ thereafter. The smaller tower leaves the projective field. A first primitive decrease of the signed group with all real embeddings drawable gives full splitting. Direct Engine S attempts on separated pair phases and a new family of generators of the projective field fail. Drawing the first label in $P$ remains open.

**2026-12-19 · [Ramification](../Wall-Pair-Ramification.md) and [degree-15 plane label](../Wall-Affine-Readout.md) [proof-review].** The pair cover has the least normalized ramification for a first decrease by fixed auxiliary covers in the two families, even jointly, outside finitely many inputs. Before the discriminant square root of an $S_8$ residual octic, combining real inputs each of degree at most 27 over the original field cannot replace the two-step construction. The degree-15 polynomials are now computable directly from rational input and drawn real marks. The first sine and cosine frequencies fail for this generator. Full $P$ drawing still open.

**2026-12-19 · [Dependent crossings](../Wall-Dependent-Crossings.md) [proof-review].** In every $n\ge9$ a square root used in a sine coefficient solves totally real $S_n$ families outside the reach of the fixed independent menus of §0 up to finite exceptions. The note gives parallel round bounds at arbitrary finite depth and recovers hidden projective changes. Full $P$ only. Arbitrary polynomials remain open.

We track **three nested questions** — keep them strictly separate:
- **(Q1) $M = \mathbb{R}_{\mathrm{alg}}$?** (MathOverflow 518307: closure of $L = \mathbb{R} \cap \mathbb{Q}^{\mathrm{solv}}$ under real roots of $x^n + ax + b$).
- **(Q2) $M_8 = \mathbb{R}_{\mathrm{alg}}$?** ($M$ plus real roots of all degree-$\le 8$ polynomials over $M_8$).
- **(Q3) $P = \mathbb{R}_{\mathrm{alg}}$?** (Full PowerPoint toolkit of `Pptc/Defs.lean`: $M_8$ + Engine S/Chebyshev + $\mathbb{Q}$-graphs $\deg \le 6$ + $P$-quartic graphs + cubic Béziers + power curves + offsets + eggs/warps + arc length + $\exp/\log/\text{trig}$).

**Headline status:**
- **Lean-verified (`Pptc/`, sorry-free outside `Scratch/`):** All real algebraic numbers of degree $\le 8$ over $P$; all real algebraic numbers with solvable Galois closure ($L \subseteq P$); all rational nonics with a nonreal root; conditional Taylor/trinomial closure (`Pptc/Algebraic/Trinomial/` T0–T3).
- **Paper-proved (audited or verified, not yet in Lean):**
  - Over $M$: every irreducible quintic with 1 or 3 real roots lies in $M$ (so every irreducible quintic over $M$ is totally real) `[proof-review]`; MO 214693 (one-round complex rational trinomials) is **answered negatively** via explicit degree-81 $\beta = (1+\alpha)^{1/3}$, $\alpha^{27}+2\alpha^9-1=0$ `[proof-review][exact]`; genus 2–5 curves over $M$ have dense $M$-points with one explicit genus-5 Humbert exception `[proof-review]`.
  - Over $P$: all real roots through degree ten, and degree eleven with at least two nonreal pairs (see the 2026-12-25 update). Earlier results include **every totally real number field with root discriminant $|D_K|^{1/[K:\mathbb Q]} \le 14$** (all 1,229 fields, incl. all 6 primitive $S_9$ nonics) `[exact]`; the **LMFDB `9.9.11729467378561.1` (`9T33`) totally real $A_9$ benchmark** `[exact]`; an infinite linearly disjoint family of totally real $S_9$ nonics via **PH cubic offset × conic** provably outside Möbius-B5 `[exact][proof-review]`; explicit totally real $S_n$ numbers in every degree (Engine S `C1`) and arbitrary-depth $A_9$-wreath inverse trees `[exact]`.
- **Every unconditional route has converged on the same wall:**
  - *For $M$ / $M_8$ / $P$ in general:* Real closedness $\iff$ PRC $\iff$ `(MS-2)` $\iff$ `(MS-C)` $\iff$ `(MS-Sym)` $\iff$ `(RG_S)` for all nonabelian simple $S$ with $m(S) \ge 9$. No soft field invariant (local, archimedean, height, cohomological, real-root-count, composition-factor) can disprove it; no uniform/bounded-dial/bounded-degree construction can prove it. Progress requires either **acquiring an actual missing root via a genuinely unbounded/per-field construction**, or proving **non-density on a curve of genus $\ge 6$ and $P$-gonality $\ge 9$**.
  - *For totally real nonics over $\mathbb Q$ in $P_{\rm Alg}$:* the [quintic-graph proof](../../beyond-octics/D9-D10-quintic-graphs.md) [proof-review] bypasses the old rational-point problem on $V_A$.

---

## 2. Unified Status Table by Degree & Signature

| Degree | Case | Over $M$ (MO 518307) | Over $M_8$ | Over $P$ (Full Toolkit) |
| --- | --- | --- | --- | --- |
| $\le 4$ | all | Closed (`L`) | Closed (`L`) | **Done `[Lean]`** |
| 5 | $r \in \{1, 3\}$ | Closed `[proof-review]` | Closed | **Done `[Lean]`** |
| 5 | $r = 5$ ($A_5/S_5$) | **OPEN** (first open case for $M$) | Closed | **Done `[Lean]`** |
| $6$–$8$ | all | Open (nonsolvable) | Closed | **Done `[Lean]`** (`Algebraic/AllOctics`, `Algebraic/AllSeptics`) |
| any | solvable Galois | Closed (`L`) | Closed (`L`) | **Done `[Lean]`** (`Algebraic/Solvable/RealRoots`) |
| 9 | $\mathbb{Q}$, nonreal root | Open | Open ($r=5,7$); $r \le 3$ via 4-trace? (needs engine) | **Done `[Lean]`** (`Algebraic/Nonic/NonrealRationalNonics`) |
| 9 | base field, $r \le 3$ | Open | 4-trace killed (`real-octics`), tail deg 4 | **Closed `[proof-audited][interval]`** (`S48`, $V_4 \to x^9=\text{quartic}$) |
| 9–10 | all remaining signatures, including totally real, over $\mathbb Q$ or the indicated field | Open | Open | **Closed** [proof-review] by [D9–D10](../../beyond-octics/D9-D10-quintic-graphs.md) and `Pptc/Defs.lean`, independent of retracted S49–50 |
| 11 | $r=1,3,5,7$ | Open | Four traces available, no general sextic graph | **Closed** [proof-review, interval, exact] by [Sextic reach](../../beyond-octics/Sextic-reach.md) |
| 11 | $r=9,11$ | Open | Open | **Open**, including over $\mathbb Q$ |
| $\ge12$ | general | Open | Open | **Open** |

---

## 3. Active Research Fronts (Drill-Down Index)

> **Degree-specific fronts paused (2026-12-17, user direction).** Fronts 1–3 now produce per-field or per-degree benchmarks: one more field, one more degree, or one more conditional reduction. None of these changes the status of the wall (front 4), and a growing benchmark count is not progress. Work on fronts 1–3 needs a stated uniform claim on the wall map that the work tests; see the relevance gate in `AGENTS.md` §5. The next session follows [`../PLAN-wall.md`](../PLAN-wall.md).
>
> **2026-12-25 UTC.** Rows 1–3 below describe the historical work before the graph rule changed. For current degree results use §2 above. The old restriction on quintic graphs in row 5 has also been lifted.


| Front | File | Latest State & Immediate Next Move |
| --- | --- | --- |
| **1. Totally Real Nonics** | [`FRONTS/totally-real-nonics.md`](FRONTS/totally-real-nonics.md) | 7 explicit benchmark fields in $P$ (6 Voight $S_9$ + 1 $A_9$); B5 local+Br proved; PH-offset infinite family outside Möbius-B5; Claude P8 at **Session 124 checkpoint** after negative line census (`S123`). P8 checkpoint (c) was spent 2026-12-17 on a decic B5 search (`Decic-B5-search.md`). It puts 14 $S_{10}$ fields with $\mathrm{rd}\le16$ in $P$, but that is a per-field benchmark, not progress on any row. **Front paused 2026-12-17 (§3 note, `PLAN-wall.md`).** Former next step: test actual degree of $\mathcal{D}(f_u)$ on $q_3$; **Row E (2026-12-15, collaborator):** rational points on all 11 Voight nonics `[exact]` and no local obstruction for any nonic `[proof-review]`, but no new fields and $q_3$ still null; `S122.3` independently proved (`Collab-nonic-rowE.md`). **D5 closed negatively 2026-12-16** (`D5.md` §9). The surface of good lines has no pencil of Plücker degree $\le 8$. Proof: Hodge uniqueness, then $A_9$/$\mathrm{PSL}(2,8)$ symmetry. Numerics: $\deg S \ge 13{,}946$, $S$ irreducible. Three new component types of $F_1(X)$. **P8 checkpoint (b) closed 2026-12-16** (`Cubic-type-rows.md`): no toolkit crossing is cubic-type (Lemma T + 373-row census). The 4/2 rational graph × $y^2=x^5$ would give exactly $\{p_1=p_3=0\}$ and close every nonic over $P$, but rational graphs are disallowed. **Row census 2 (2026-12-16, `Row-census-2.md`): negative.** It added offsets (PH, parabola, Bézier, ellipse), $\mathbb Q$-quintic and $\mathbb Q$-sextic graphs, 81 power curves, circle readouts and marked-point rows: 1,092 rows, and no new row with $\dim\ge6$ has low weight. With the gap lemma and the bound $\dim R\le r+p-6$, the $P$-linear-space mechanism is closed toolkit-wide. **P8 checkpoint (a) closed 2026-12-17 (`Q5-fano-scheme.md`): no structured route.** $\operatorname{Sing}Q_5$ is 280 block lines, which never descend; $F(Q_5)$ is a pure 6-dim lci with $\omega=\mathcal O(7)$; every cone of lines has degree 120. Only (c), re-targeting, is left. Smooth cubic $y=\sqrt{x^3+x^2+\epsilon}$ **closed 2026-12-14** as subsumed by `D3` §5 (`LeadC-smooth-cubic.md`: ellipse offsets match $E_\epsilon$ abstractly iff $\epsilon<0$; the embedding is D3's partner condition). |
| **2. Nonics over $P$ ($r=5,7$)** | [`FRONTS/nonics-over-P.md`](FRONTS/nonics-over-P.md) | $r \le 3$ audited confirmed (`S48`); $A_9\ r=5$ reduced to $\mathrm{PSp}_4(3)$ / 27 real lines on $S_{x,L}$ (`Nonic-five-cubic`) or singular-surface $(2,2,3,4)$ in $\mathbb{P}^6$. **2026-12-15 (`Nonic-five-twisted-cubic.md`):** line-first form, no rank-2 pencil member `[proof]`, and a new real-feasible twisted-cubic locus $Z'$ (cube-class normal form $gf_g'(g)\in F^\times K^{\times3}$), whose fibre is 2916 with orbits $\ge200$ `[numerical]`, so it is the same wall. **Eckardt divisor (2026-12-15, `Nonic-five-eckardt.md`):** an $F$-Eckardt point gives an $F$-line directly, but the Eckardt locus is an irreducible degree-150 surface in the spinor $\mathbb P^3$, with line monodromy $S_{150}$ `[numerical]` and good real points, so it is the same wall again. Only "coplanar four" is untested (not recommended). $S_9\ r=7$ has $y^3=x^4$ codim-3 rows with no $P$-point source. |
| **3. Decics ($\mathbb{Q}$ and $P$)** | [`FRONTS/decics-over-Q.md`](FRONTS/decics-over-Q.md) | Over $\mathbb{Q}$: Totally real (2026-12-17, `Decic-B5-search.md`): 14 of the 18 LMFDB $S_{10}$ fields with $\mathrm{rd}\le16$ are shown in $P$ by explicit $W_K(\mathbb Q)$ points `[exact]`. This is a per-field benchmark: the cost grows like $\mathrm{disc}^4$ and it says nothing about the row. **Paused** (§3 note). $V_3$ (nonreal, Witt index exact `S72.1`, $W(E_6)$ monodromy kills uniform Hilbert 3-planes `S72.3`) and $W_K$ (totally real, superrigidity/no maximal singularity on blow-ups `S108`). Over $P$: $V_4$ lines are all Laurent (`S93.2`), Engine S $(5,1)$ has no chain (`S94`). |
| **4. All-Degree: Trinomials, PRC & Auxiliaries** | [`FRONTS/trinomial-and-PRC.md`](FRONTS/trinomial-and-PRC.md) | **The only active front (2026-12-17); next session's plan: [`../PLAN-wall.md`](../PLAN-wall.md).** **Offset line (2026-12-19, Jason): next step is the general square certificate (`PLAN-wall.md` §0.3); the Chebyshev-family label sub-line is parked.** **2026-12-22 latest+15 (`../Wall-Engine-S-Conductor.md`), R5 line:** (ES-c) settled. The Engine S 3-fold has singular locus $\Sigma_0\cup\{\delta\ge4\}$ (Lemma D: $\gcd(F,F')$ divides an explicit quartic off $\Sigma_0$), conductor $\binom{p-2}2$ along $\Sigma_0$, two deeper strata resolved by one blow-up each, and ODPs elsewhere `[proof-review]`. Theorem K$_S$: cov.gon $\ge q_p+2\sim n^2/8>n$ for $n=2p\ge16$ (S118.4 Engine S row repaired). Theorem Ch$_S$: the one-step exclusion for Engine S (totally real included) up to $A_n$-stable surfaces, break point (ES-s). **2026-12-22 latest+14 (`../Wall-Chebyshev-Moment.md`), R5 line:** the TS engines cannot reach totally real targets (Rolle), so the first R5 exclusion that does is on the Chebyshev moment surface $\bar M_n$ (goal-equivalent by S43.1′): exact singularities (Lemma Q, Prop S), cov.gon $\ge\gamma_n\sim n^2/4$ (Thm K; S118.4 $M_{n,K}$ gap repaired), Thm Ch (one-step exclusion below $\gamma_n$, any signature), TS (GP$_0''$) clauses removed (Lemma 4′), Engine S model non-normal (Prop N, break point (ES-c)). **2026-12-22 latest+13 (`../Wall-Tschirnhaus-Adjoint.md`), R5 line:** Lemma A (Jac ⊆ adj) and Theorem D: $S_D$-stable surfaces in the Tschirnhaus 3-fold have cov.gon $\ge c_3+D-1$ whatever their singularities off the diagonal, given a diagonal condition $(\star)$ (holds at rational and transversal-product points) `[proof-review]`. Break point (c$'$) shrinks to (c$''$): chiral surfaces (totally tangent to the discriminant) or non-simple discriminant contact. **2026-12-22 latest+12 (`../Wall-Tschirnhaus-Stable.md`), R5 line:** the Tschirnhaus surface/3-fold are smooth ($K=\mathcal O(c_m)$, cov.gon $\ge c_m+2$ by BDELU). Theorem SR: Fact 0 acts on Hilbert points, so non-stable curves over $\mathfrak S_D$-fields reduce to stable ones or to covering families `[proof-review]`. For $x^D=$ quadratic ($D\ge8$) curve pencils of degree $<D$ are excluded outside finitely many targets per degree bound; for $x^D=$ cubic ($D\ge10$) the same except via non-canonical $A_D$-stable surfaces (break point (c$'$), strictly smaller than Loop3 (c)). **2026-12-19 latest+11 (`../Wall-Loop3.md`), R5 session 3, full toolkit:** Lemma O, Lemma A and Theorem F hold for the **section class** $\mathfrak S_D$ (no section $\cong A_D$), which contains every auxiliary the $P$-toolkit builds below $A_D$ and is sharp for one-step pencil arguments `[proof-review]`. Prop. B is replaced by Neftin–Zieve (arXiv 2403.17167 Thm 1.1): free primitive $\mathfrak S_D$-pencils have bounded degree, so branch (β) is closed. First-$A_D$-step lemma: every $P$-tower spends its first $A_D$ in an engine of degree $\ge D$ over an $\mathfrak S_D$-base. Lemma T: fixed-point-free branch cycles force rigidity. Theorem K$_\delta$ (Cremona) for $x^D=$ quadratic/cubic; the $P$-escape is non-$A_D$-stable curves in the Tschirnhaus 3-fold (general type for $D\ge8$ `[exact]`). Break point (GP$_0''$). **2026-12-19 latest+10 (`../Wall-Loop2.md`), R5 session 2:** (GP) shrunk by decided exclusions `[proof-review]`. Descending pencils are stable or free (Lemma O; the (GP$_6$) test is void), and arithmetic monodromy must be solvable. Theorem F: if the maximal free intermediate curve has genus $\ge1$, only finitely many targets over $\mathbb Q$ qualify. The stable segment is pullback type of degree $<42$ (module type excluded `[exact]`). The free step is a bounded-degree primitive affine pencil, and rigid ones serve finitely many targets. New break point (GP$_0'$): positive-dimensional families of free primitive affine pencils on fixed curves. **2026-12-19 latest+9 (`../Wall-Loop.md`), R5 session 1:** the W3 loop with exact degrees. Degree, $m$ and the 2-part are not decreasing measures; degree drops only at $D\le5$. Theorem K `[proof-review]`: for $D\ge6$, Galois-stable pencils on the Tschirnhaus curve have nonsolvable monodromy, and equivariant descent stops at genus $\ge1+D!/168$. So Bring–Jerrard (the $D=5$ stable icosahedral pencil) has no analogue for $D\ge6$. New break point (GP): non-stable solvable pencils. Next: the (GP$_6$) GAP test. **2026-12-19 latest+8 (`../Wall-Review-2026-12-19.md`):** review and audit. Theorem I, Theorem B and Cor. Y2 are sound `[proof-audited]` (same-model-family session). Gap: $\mathcal T_M(\mathbb Q)=M$ is unproved, so membership claims must use $\mathcal T_M^L$. Verdict: no truth-status change; 4 unconditional gains; reformulation drift since latest+3. The map is **frozen** (PLAN-wall §0.1). Next: the main line is R5, a direct attack on the arithmetic break point (B-ar) via a decreasing measure around the W3 loop; (B-ord) is only a methods node. Outreach is withdrawn (Jason). **2026-12-19 latest+7 (`../Wall-BaseChange.md`, `../Wall-RD.md`):** Theorem I may be applied after a reachable base change; adjoining the real roots makes the real parts of the nonreal roots of $S_n$ trinomials with $\ge8$ nonreal roots 4-real (Thm B: $(S_{2k},\text{fpf})$ is 4-real for $k\ge4$, `[exact]` $k\le6$). So one $\operatorname{Re}z$ of $Z^{10}-uZ+u$ in $\mathcal T_M(R(u))$ refutes (Y-av), and these targets are not silent (corrects `Wall-Twist` §4). RD-unbounded consequences catalogued; new Thm W: one construction working on a Zariski-dense set of rational polynomials gives $\mathrm{RD}(n)\le1$, so a true wall is Zariski-wild `[proof-review]`. Break point unchanged: (Y-av)$_{R(t)}$. **2026-12-18 latest+6 (`../Wall-Twist.md`):** decisive curves are constant twists of fixed dessin curves (isotrivial), so N1-key's "non-isotrivial" framing is corrected. The order-sensitive question becomes target-free: $\mathcal T_M(E)$ is 4-real-free $\iff$ no reachable field has a decisive point on the fixed curves $Y_\Pi$ over $\mathbb Q$ (Thm Y). This fails unconditionally over $k(Y_\Pi)$ (Cor. Y2), so N1 must use reachability from $R(t)$ and not an intrinsic property of curves; local and fixed-point invariants are void `[proof-review]`. Next: whether the real quadratic factorisation of $Z^{2q}-uZ+u$ is reachable over $R(u)$ (a silent target). **2026-12-18 latest+5 (`../Wall-Members.md`):** member selection is not a middle ground. The "infinitely many members" form of Wall-Sym S′(4) is equivalent to **one** member per family, and a non-real-closed $F$ misses some $S_d$-family over $\mathbb Q$ entirely (Thm S″). Every curve with a real oval is a family's root curve (Lemma R). So a member-selection proof that works over a generic base gives $\mathrm{RD}(n)\le1$ (Thm R) `[proof-review]`. Lead S's Next is closed; the live class is still L2-arithmetic; N1-key is unchanged. **2026-12-18 latest+4 (`../Wall-Sym.md`):** the target class shrinks. $F$ (closed under real trinomial roots) is real closed $\iff$ every totally real $S_d$-polynomial over $\mathbb Q$ has one root in $F$, and any threshold $d\ge m$ suffices (GJR17/JR18 PSC theorem for symmetric composita + Hilbert irreducibility + Lemma P + S98.3) `[proof-review]`. Non-symmetric rows of §2 ($A_n$, $\mathrm{PSL}_2(8)$, $\mathrm{PSp}_4(3)$) and number-field bases are off the wall's critical path, and the wall has no first open degree. No new membership; N1-key unchanged. **2026-12-18 latest+3 (`../Wall-Isaacs.md`):** four real embeddings force a decisive step. The decisive-curve theorem holds for every real target whose nonsolvable real subfields all have $\ge4$ real embeddings, not only totally real ones. $\mathrm{CRT}_5$ qualifies (5 real conjugates, $q\ge25$, decisive trinomial degree $\ge50$), so the real-descent half has the same break point (N1-key) as the totally real quintic. This corrects Wall-Complex Remark 4.2. **2026-12-18 latest+2 (`../Wall-Complex.md`):** the wall factors: $M=\mathbb R_{\rm alg}\iff W_\mathbb C\wedge\mathrm{CRT}(M)$. $W_\mathbb C$ (iterated complex trinomial closure of $\mathbb Q$ is $\overline{\mathbb Q}$) is order-free, implied by $\mathbb Q^{\rm solv}$ PAC, purely arithmetic, and first open at $A_6/S_6$ sextics. CRT ($M(i)$ closed under complex trinomial roots) carries the ordering, is not RD-excluded, and contains the totally real quintic case. A disproof must refute CRT unless it refutes $\mathbb Q^{\rm solv}$ PAC. **2026-12-18 latest+1 (`../Wall-Ladder.md`):** one-variable completeness is RD-strength. $A_\mathbb C(\mathbb C)$ (A2), **H**$(\mathbb R)$ and (TH) each imply $\mathrm{RD}\equiv1$, so they are false conditionally. Their algebraic-constant versions are bottom rungs of a transcendence-degree ladder and need arithmetic proofs, so no geometric node remains. Wall over a generic base of dim $n$ $\iff$ wall + $n$ one-variable rungs. **2026-12-18 latest (`../Wall-Arith.md`):** generic-point transfer. The wall over a transcendental base $F_0(c^0)$ gives a local uniform construction, hence $\mathrm{RD}(n)\le1$. So, conditionally on RD unbounded, every base-agnostic proof (first-order, archimedean, or L1) is excluded, and a proof must use number-field arithmetic (isolated real places, Belyi, global-field existence). New node N1 (real casus irreducibilis for trinomials over function fields) would make this unconditional. **2026-12-18 later (`../Wall-A5.md`):** A5 (radius) recast by compactness: radius $\iff$ $F$-points on tower-data sets (W3), and over real closed constants it is automatic from **H**$(\mathbb R)$. So L1 merges into path 1 (P-tame maps). **2026-12-18 (`../Wall-L1.md`):** A0 settled (no exceptional set; anchoring at the target is no easier than the target). $A_\mathbb C$ and $A_\mathbb R$ recast as henselianity of the trinomial closure. Break point: A5 radius; **H**$(F)$ + A5 $\Rightarrow$ wall. Theorem D: towers reaching an $F$-point specialise to constant towers of the same shape, so families never lower construction cost. Next: A5, then B1. **Highest-priority general direction (user decision, Codex turn [171]).** Equivalent forms `(MS-2)/(MS-C)/(MS-Sym)/P_k`; independent PRC field $U$ + sparse degrees (`sparse-degrees.md`); decisive curves $C_K$ (gonality $\ge 630$, $24217 \mid N(N-1)$); genus-5 Humbert exception; turn-[179]–[180] sparse auxiliaries $F(t,t^N)$ **recovered 2026-12-14** (`LeadA-sparse-auxiliaries.md`): $S_n$ lemma sound, relevance test **fails** (a root of $F(t,t^N)$ is a point of $\{F=0\}$). Lead F demoted 2026-12-14. **Lead B triaged 2026-12-15** (`LeadB-M8-benchmark.md`): every decisive step toward a totally real nonic in $M_8$ is a point on a curve of gonality $\ge 56{,}307$ (vs $\ge 6$ for quintics in $M$), so Lead B is the wall itself. **`sparse-degrees.md` §§2–5 audited 2026-12-15** (`Audit-sparse-degrees.md`): sound, three one-line repairs; sparse construction theorem now `[proof-audited]`. **Class-condition ideation 2026-12-15** (`Class-conditions-kummer.md`): Humbert square class = two-cover descent on $w^2=\pm f$; every admissible class comes from a degree-2 divisor (dP4 ambient, dense $L$-points), and over $M$ one point gives density (osculating degree-5 projection, numerical); the cube class of $A_9\ r=5$ has a general-type ambient. Same wall; no route. Next: audit `real-points.md` §§2–4. **Outreach and strategy 2026-12-15** (`notes/algebraic/Outreach-and-next-steps.md`): ideation sessions paused for single-deliverable tasks. Priorities: audit MO-214693, then answer that 11-year-old MO question; revise 518307 with the PRC form; new spin-off question ($F$ trinomial-closed with $F(i)$ PAC $\Rightarrow$ real closed? If yes, $\mathbb{Q}^{\mathrm{solv}}$ PAC $\Rightarrow M=\mathbb{R}_{\mathrm{alg}}$). **Spin-off triaged 2026-12-16** (`Triage-Fi-PAC.md`): same wall. The literature has no converse to "PRC $\Rightarrow K(i)$ PAC". $F(i)$ PAC gives only index 2. Pairs become points on genus $g$ at the price of $r=2$ roots in degree $\le g+1$ (`(MS-2)` again); Weil restrictions never dominate curves of genus $\ge 2$. Remaining: the trinomial-free expert question (Q-a) "$K\subset\mathbb{R}$, $K(i)$ PAC $\Rightarrow$ $K$ PRC?", whether to post it is Jason's call. |
| **5. Engines & PPT Primitives** | [`FRONTS/engines-and-ppt-primitives.md`](FRONTS/engines-and-ppt-primitives.md) | Authoritative toolkit rules (1)–(8), Facts 1–7 (`S102.1` $[-1,1]$ fix), T0–T7, Engine O, PH cubic offset; explicit **NOT-allowed** list (rational-function graphs, general graphs of degree above six, catenary, Serret curves, nodal eggs). |
| **6. Lean Ground Truth (formalization parked)** | [`FRONTS/lean-queue.md`](FRONTS/lean-queue.md) | Library sorry-free outside `Scratch/`. **Jason (2026-12-14): no new Lean formalization until there are real research results; do not propose or start any.** Reference list only: `a9` / `voight-nonics` concrete $A_9/S_9$ certificates (easiest!), `S48` ($r \le 3$ nonics over $P$), `C1` (Engine S all-degree $S_n$), `Nonic-five-cubic` ($\mathrm{PSp}_4(3)$), `Pptc/Algebraic/Trinomial` T4–T6. |

---

## 4. High-Leverage Cross-Agent References

- **[`CLAIMS.md`](CLAIMS.md):** Unified theorem/alias table + **Retractions Registry** (read before quoting any frozen session!).
- **[`PLAYBOOK.md`](PLAYBOOK.md):** Pre-flight checklist, trace-form/Hermite filters, Singular/msolve/PARI/GAP recipes, Krawczyk certification, and numerical convergence traps.
- **[`IDEAS.md`](IDEAS.md):** Active cross-agent bulletin (Lead A closed 2026-12-14), audit queue (Claude item 17 = `S104.2` + Codex geometry audits), and open questions for Jason.
- **[`LOG/2026-12.md`](LOG/2026-12.md):** Append-only session log.
- **[`digests/`](digests/):** 8 detailed extraction cards covering all three historical silos (`01`–`08`).
