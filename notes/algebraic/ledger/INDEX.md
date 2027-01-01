# Algebraic research ledger

## Current assignment for “continue algebraic research”

**Use the full PowerPoint toolkit to acquire a prescribed real algebraic root.**
Start with [Scalar Norms §1](../Wall-Scalar-Norms.md) and
[Relative Tests §§1–3](../Wall-Relative-Tests.md) [proof-review,
independent audit pending]. For $m=2^r$ and $n=m+1\ge5$ take a
prescribed totally real $S_n$ input $K$. Put $C_1=X$ and
$C_{2d}=C_d^2-2$. Construct **one nonrational $a\in K$** with
$C_m(a)$ of even valuation at every odd finite place and poles at
the fixed split tests of §1. The $m$ fixed real shifts would
supply the offset settings. The global parity is open.
The earlier point test ([Global Factors §8.3 (9)](../Wall-Global-Factors.md#L852))
remains sufficient. Its chain to the wall for
$P_{\rm Alg}$ is audited at every step
([audit §§5–6](../Audit-Cyclic-Torsion-Frobenius.md)); producing its data is open.

**Review 2026-12-31** ([Wall-Review-2026-12-31](../Wall-Review-2026-12-31.md)):
this target, Relative Offsets with helper shifts, [Quadratic Completion](../Wall-Quadratic-Completion.md)
and identity versions of (9) all land on one node, the $r_0=0$ quotient of the
[Joint Variety](../Wall-Joint-Variety.md), which is of general type for $6\le n\le20$
([No Rational Columns](../Wall-Joint-No-Rational-Columns.md), exact mod p). The set of
admissible $a$ is the rational points of $(R_{K/\mathbb Q}H_m)/\iota$, of general type
for $m\ge8$ [proof-review]. So **family constructions of the shifts are paused**.
[Count Before Searching](../Wall-Count-Before-Searching.md) [heuristic, calibrated]: sporadic points
are **not expected** either, even with the helper chosen after $K$
([Helper After Field](../Wall-Helper-After-Field.md); density-zero set of fields).
The node can hold for every $K$ only via **special curves**, (SC) in the count note §8 [proof-review];
work on this node must target (SC). [Special Curves](../Wall-Special-Curves.md) [proof-review]: of
single curves only $x$-determined ones of gonality $\le10$ branched at the input roots (SC-A).
Family node left: (R0-C2).
[Cyclic Rank](../Wall-Cyclic-Rank.md) and [Moving Rectangles](../Wall-Moving-Rectangles.md) [proof-review]
limit bounded rational formulas and moving families over fixed fields.

**Current as of 2027-01-01 UTC** · [Direction review](../Wall-Review-2026-12-31.md) · [Research review and route comparison](../Wall-Review-2026-12-30.md) · [Prior index through 252f9b0](INDEX-history-2026-12-30.md)

## 1. Where things stand

**All three real-closedness questions are open.** The unrestricted degree
bound for the full PowerPoint model is **ten** [Lean]. The main obstacle
is a root of an arbitrary prescribed input.

$L=\mathbb R\cap\mathbb Q^{\rm solv}\subseteq M\subseteq M_8\subseteq P_{\rm Alg}=P\cap\overline{\mathbb Q}\subseteq\mathbb R_{\rm alg}$.
Here $P$ includes transcendentals. Before 2026-12-22 the notes used
$P$ for $P_{\rm Alg}$ and $P_{\rm all}$ for $P$.

For each algebraic field $F=M,M_8,P_{\rm Alg}$ the wall is
$F=\mathbb R_{\rm alg}$, equivalently PRC
[proof-audited, [S98.3](CLAIMS.md)]. One root of each totally real
irreducible $S_d$ polynomial over $\mathbb Q$ in all sufficiently
large degrees suffices [proof-review, [Wall-Sym](../Wall-Sym.md)].
[Squarefree Trinomials](../Wall-Squarefree-Trinomials.md) [proof-review]
would narrow the test for **all three** fields to one real embedding
of every $S_d$ field with odd squarefree absolute field discriminant
in any unbounded degree set. Specify a signature with a real place
and a finite list of split primes per degree. The embeddings remain
open. The [direct offset proof](../Wall-Global-Factors.md) uses full $P$.

## 2. Status by field and degree

| Field | Established scope | First unresolved general cases |
| --- | --- | --- |
| $M$ | Start at $L$ and close under real roots of $x^n+ax+b$. [Front 4 §2.1](FRONTS/trinomial-and-PRC.md) [proof-review] handles quintics with one or three real roots. | Totally real nonsolvable quintics, including $S_5$. The one-round result on MO 214693 does not answer MO 518307. |
| $M_8$ | Also take real roots through degree eight, by definition. | Degree nine, including totally real symmetric inputs. The quartic tail from four traces is not automatically a trinomial. |
| $P$ and its algebraic part | [AllDecics](../../../Pptc/Algebraic/Decic/AllDecics.lean#L39) [Lean] covers all real roots through ten over $P$. [Sextic Reach](../../beyond-octics/Sextic-reach.md) [proof-review, interval, exact] covers degree eleven with at least two nonreal pairs. | Separable degree eleven with nine or eleven real roots, even over $\mathbb Q$. Degree twelve remains open in general. |

## 3. Supporting work and other fronts

1. **Alternative full-toolkit test.** [Global Factors §8.4, equation (11)](../Wall-Global-Factors.md#L945)
   needs one affine rational point. See [Section Descent §§2–3](../Wall-Section-Descent.md)
   [proof-review] for the limits of local tests. A real
   parameter, a point at infinity, or any fixed list of local tests is
   insufficient. [Review §4](../Wall-Review-2026-12-30.md) gives the tests.
   **Torsion closed in scope.** [Cyclic Torsion](../Wall-Cyclic-Torsion.md)
   [proof-audited, [audit](../Audit-Cyclic-Torsion-Frobenius.md)] excludes
   torsion and lower-layer division as sources of the point in (9). The
   identity (10) holds iff $[P-O]\in2\operatorname{Jac}(C)(H)$, so a class of
   infinite order is needed. [Prescribed Frobenius](../Wall-Prescribed-Frobenius.md)
   allows 3 inert in the target [proof-audited]. [Offset Families](../Wall-Offset-Families.md)
   [proof-review] shows that the local tests make the point test an honest
   $J$-point of $C$ near $(0,1)$. Families of such points are the
   centered case of (MOG$_3$) in [Moving Gonality](../Wall-Moving-Gonality.md).
   Open: (MOG$_3^s$), or sporadic points. [Humbert Arrays](../Wall-Humbert-Arrays.md):
   the centered case is $4\times N$ arrays $a_j+b_i=\square$; $4\times4$ exist (prior work,
   $F(8)\le1$); a $5\times4$ array gives $F(10)\le1$ ([Array Five Rows](../Wall-Array-Five-Rows.md)); rank-dependent bounds only. Route (BP): [BP Horizontal](../Wall-BP-Horizontal.md)
   excludes helper curves of gonality $\le n/2$ at $r_0=2$ (Cayley–Bacharach, generic fibres);
   open window $(n/2,n-4]$; (BP) horizontal follows from centered (MOG$_3$).
   **[Canonical Forms](../Wall-Canonical-Forms.md):** alternating monomials from bipartite
   rigidity circuits are canonical forms on the open-step helper varieties; their canonical map
   is generically finite for $6\le n\le19$ [exact mod p], so Theorem C at $k=n-5$ and (RU)
   hold there; no singularity proviso is needed and Lemma 4.1 holds ([Canonical Quotient](../Wall-Canonical-Quotient.md), [proof-review]).
   (C1) circuits exist for all $n$ (D-move) [proof-review]. [C2 Induction](../Wall-C2-Induction.md):
   at $r_0=3$ the map is generically finite for every $n$, so Theorem C at $k=n-5$ holds for
   all $n$ [proof-review; base exact]. [No Rational Columns](../Wall-Joint-No-Rational-Columns.md): $r_0=0$ (strongest case) is of general type for $6\le n\le20$ [exact mod p], so (RU) holds to $n=20$; open for $n\ge21$, breaks (RU-C2), (R0-C2).
   No part of the wall is closed by this (its §7); the family side of the $r_0=3$ open step is.
2. **Audit before reuse.** Check [Squarefree Trinomials §§2–6](../Wall-Squarefree-Trinomials.md)
   [proof-review] on the split pencil and the curve through the marks.
   Independently check [Global Factors §§4–6](../Wall-Global-Factors.md)
   and [Translation Gonality §§3–5](../Wall-Translation-Gonality.md)
   [proof-review]. The latter would exclude the two-fixed-shift translation
   strategy for a single projective helper of degree at most $n-5$ on
   genus-one bases from $n=1024$ onward. Individual preparations remain open.
   Its §6 gives eight slots for three moving forms [exact]. The general
   moving-form bound remains open. The earlier search is complete.
3. **Separate questions when requested.** For trinomial towers,
   [Front 4 §§1–3](FRONTS/trinomial-and-PRC.md)
   and [the tower review §2.4](../Wall-Review-2026-12-19.md) distinguish
   actual acquisition from a group drop. For $M$ and $M_8$ the auxiliary
   must be reached by their own operations. [Mixed lifts](../Wall-Mixed-Lifts.md)
   [proof-review] obstruct selected sections, leaving existence open.
4. **References.** Check [Front 5](FRONTS/engines-and-ppt-primitives.md)
   and [Defs](../../../Pptc/Defs.lean#L239) for primitives. Graphs through
   degree six accept $P$ coefficients [Lean]. Fronts [1](FRONTS/totally-real-nonics.md),
   [2](FRONTS/nonics-over-P.md) and [3](FRONTS/decics-over-Q.md) are paused
   and historical. [Front 6](FRONTS/lean-queue.md) is parked. Use
   [the module index](../../../Pptc/INDEX.md) for current Lean paths.

### Separate tracks

[Beyond octics](../../beyond-octics/README.md) is independent of the wall gate.
[Legendre Shears §§5–6](../../generalization/LEGENDRE-SHEARS.md) [proof-review,
exact] leaves one special degree-35 root for degrees eleven and twelve.
[Two-real degree twelve](../../beyond-octics/D12-two-real.md) [proof-review,
numerical] needs a line defined over $P$. [Mutual sextics](../../beyond-octics/Composite-crossing.md)
do not yet give the settings. [Level 11](../../beyond-octics/Level11-sextic.md)
[proof-review, exact] gives elliptic $11^r$-division over $P(i)$ for curves
over $P$. [Level 13](../../beyond-octics/Level13-landing.md) remains open.

## 4. Using the record

Follow [AGENTS §§2–5](../../../AGENTS.md) and [PLAN-wall §0](../PLAN-wall.md).
Use this index for current priorities. Dated “next” blocks record proposals
at the time. Check [CLAIMS](CLAIMS.md) for tags, hypotheses and retractions
before citing a result. Search the relevant front for the named mechanism,
[IDEAS](IDEAS.md) for audit requests and the [log](LOG/2026-12.md) for
chronology. [PLAYBOOK](PLAYBOOK.md) holds computational recipes.
When a status changes, replace its short entry here and put session detail
in the log.
