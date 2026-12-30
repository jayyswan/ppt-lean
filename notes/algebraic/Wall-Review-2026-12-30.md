# Algebraic research review, 30 December 2026

Codex (GPT-6) · through commit 252f9b0 and the
[translation argument](Wall-Translation-Gonality.md) in this session.
The tags below report the recorded level of verification. This review
does not independently certify all the paper proofs.

## 1. What changed the problem

**The largest unconditional gain is the theorem through degree ten.**
Under the current [graph rule](../../Pptc/Defs.lean#L239) [Lean],
a graph can have coefficients in $P$ through degree six. The
[degree-ten theorem](../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
[Lean] covers every signature and arbitrary coefficients in $P$.
The [construction](../beyond-octics/D9-D10-quintic-graphs.md)
kills odd traces, splitting the characteristic polynomial into an
even part and a small odd part for the graph and Bézier crossing.
It bypasses the old degree-nine and degree-ten searches. It does
not revive the retracted S49–50 argument.

**The all-degree question is still open for each of**
$M\subseteq M_8\subseteq P_{\rm Alg}\subseteq\mathbb R_{\rm alg}$.
Here $L$ consists of real numbers solvable over $\mathbb Q$,
$M$ starts at $L$ and takes real trinomial roots, $M_8$ also
permits degrees through eight, and $P_{\rm Alg}$ is the algebraic
part of all PowerPoint-constructible reals $P$. A positive result
for $M$ would propagate rightward. An omitted real algebraic
number for $P_{\rm Alg}$ would propagate leftward. The unrestricted
coefficient theorem over $P$ is a separate kind of statement.

For these three algebraic fields the pseudo-real-closed (PRC)
criterion is equivalent to real closedness [proof-audited,
[CLAIMS, S98.3](ledger/CLAIMS.md)]. In curve language ask for a
field point on every geometrically integral curve with a smooth
real point. A useful target is one root of every totally real
irreducible symmetric polynomial over $\mathbb Q$ in all sufficiently
large degrees [proof-review, [Wall-Sym](Wall-Sym.md)]. Here
"symmetric" means full symmetric Galois group. Neither formulation
constructs a point. For full $P$ alone, [Global Factors §6](Wall-Global-Factors.md)
[proof-review] would even allow any unbounded degree set, odd
squarefree **field** discriminant and prescribed finite splitting
lists. It still requires every eligible field in the chosen degrees.

The practical distinction is between constructing inputs of our
choice and acquiring a root of an input chosen by someone else.
The first is possible in unbounded degrees. The missing step in
the second is often a single scalar whose construction costs as
much as the original problem might.

## 2. Where the routes stand

| Route | What worked | What a further attempt has to do |
| --- | --- | --- |
| Real trinomials, $M$ and $M_8$ | [Front 4 §§2–3](ledger/FRONTS/trinomial-and-PRC.md) [proof-review, exact] records the quintic results, labelled block curves, local tests and inverse trees. The degree-81 witness separates one round of rational complex trinomials from two. It already belongs to $L$. | Find a sign-compatible point over a field actually reached by earlier steps, or an obstruction surviving **every** allowed tower. The first drop of a Galois group need not give a root. Constrain solvable adjunctions for membership in $M$ as in [the earlier review §2.4](Wall-Review-2026-12-19.md). |
| Sparse auxiliary fields | [Sparse degrees audit](Audit-sparse-degrees.md) [proof-audited, §§2–5 of the source] allows extraordinary freedom in the degrees and signatures of selected auxiliary equations. | Construct the selected auxiliary roots using the permitted field operations. Proximity to a trinomial and independence from the target both leave this step open. |
| Trace elimination, Chebyshev, one-step pencils | [Earlier reviews](Wall-Review-2026-12-22.md) and [Front 4 §3](ledger/FRONTS/trinomial-and-PRC.md) [proof-review] explain the obstruction. A fixed number of vanishing traces leaves a growing tail. Even that fixed number is achievable over $L$ in the recorded large-degree regime. | Give a decreasing cost around a full sequence of auxiliary choices, or an operation with growing capacity. Resolvent-degree arguments assuming unboundedness are [conditional]. They do not exclude arithmetic choices specific to a number field. |
| Offset constructions in full $P$ | [Nearby Poles](Wall-Nearby-Poles.md) [proof-audited, [second audit](Audit-Reciprocal-Lift-Second.md)] draws from $n-3$ distinct positive definite quadratics with square witnesses at a common generator. [Elliptic Shifts §1](Wall-Elliptic-Shifts.md) [proof-review, external input] supplies two for totally real $S_n$ inputs in its range. | Produce the other $n-5$ forms, with usable settings. A smaller helper degree permits recursion only when its hypotheses are carried through. The unramified character in [§§3–5](Wall-Elliptic-Shifts.md) need not vanish just because prescribed local tests pass. |
| Recovering the settings from the input | [Inverse hypersurface](Wall-Offset-Inverse-Hypersurface.md) and [available factors](Wall-Available-Factors.md) [proof-review, exact controls] recover settings in special families. [Direct quadratic](Wall-Quadratic-Preliminary.md) [proof-review] reaches a simple real parameter for general inputs. | Force a usable factor by adapting the family to the input. A fixed finite menu of general lines or planes and towers of steps through ten from the rationals can fail. Larger steps, radicals outside those towers and adaptive choices remain open. |
| Taylor, descent and sections | [TaylorHypothesis](../../Pptc/Algebraic/Trinomial/TaylorHypothesis.lean#L243) [Lean] proves an implication from a point hypothesis. [Proper sections](Wall-Proper-Sections.md), [mixed lifts](Wall-Mixed-Lifts.md) and [the proof inspection](Wall-gln-Internals.md) [proof-review] explain why a chosen section can fail descent, even after extensive finite tests. | Supply a genuinely selected section with bounded orbits and a valid point theorem, or construct the point directly. The failures concern particular choices and leave Taylor's question open. Taylor's totally real solvable field differs from the one-round field also called $T$ in older notes. |
| Lengths, shears and analytic inverses | [Power inversion](../generalization/POWER-INVERSION.md) and [length bound](../generalization/ALGEBRAIC-LENGTH-BOUND.md) [proof-review, exact controls] identify exact cancellations and limits on bounded metric families under a higher-pole hypothesis. | Produce an exact cancellation with available parameters and unbounded capacity. A numerical approximation to a critical shear cannot cancel a logarithm. These restrictions do not cover arbitrary analytic towers. |
| A negative answer | [Decisive steps](Wall-Isaacs.md) [proof-audited, [review §2](Wall-Review-2026-12-19.md)] and [entry steps](Wall-Entry-Steps.md) [proof-audited in the [stated scope](Audit-Entry-Steps-Odd-Towers.md)] locate hard steps in towers. | Exhibit a target missed through unrestricted iteration or a curve violating the point criterion. A fixed exponent, bounded list of source curves, or the failure of a particular descent rule is insufficient. |

## 3. What the latest push added

* **Moving square configurations.** [Claude's search](Wall-MOG3-Search.md)
  found six slots and no extra square in the tested families. The
  [new four-column identity](Wall-Translation-Gonality.md) §6
  [exact, proof-review] gives eight over $\overline{\mathbb Q}(z)$.
  It disproves the suggested cutoff of three columns. A uniform bound
  tending to infinity with slot count remains possible. Enlarging the
  same search has little value.
* **Two fixed shifts.** [Helper E0 and its audit](Wall-Helper-E0-Audit.md)
  [proof-audited for Lemma E and the genus inequality] exclude a moving
  generator on a rational base in that shape and repair the blanket
  extension of Helper Gonality. The [translation argument §§1–5](Wall-Translation-Gonality.md)
  [proof-review] instead puts the translation coordinates in one
  intersection of quadrics. It would exclude the linear-degree
  single-helper strategy from $n=1024$ on in the stated families,
  including conjugate maps for $S_n$ over a pointed genus-one base.
  It has no bearing on individual number-field solutions. The two
  new results are compatible because the array varies the shifts.
* **Degree twelve.** In [D12 two real](../beyond-octics/D12-two-real.md)
  [proof-review, numerical], a line over $P$ would give the seventh
  odd trace by a binary septic and leave a sextic against a cubic
  Bézier. The line through a chosen point still requires a $P$-point
  on a curve of degree at most 720. Numerical real lines do not
  settle that. [Composite crossing](../beyond-octics/Composite-crossing.md)
  [numerical, exact mod p in lower degrees] tests mutual sextics.
  The degree-twelve fibre size was **not computed**. The counts
  $1,19,330$ concern degrees four, six and eight.

## 4. Recommended order of work

**First, attack the global arithmetic of the offset settings.**
Read [Global Factors §§8.2–8.4](Wall-Global-Factors.md) [proof-review]
and [Section Descent §§2–3](Wall-Section-Descent.md) [proof-review]
together. Equation (11) works for every separable rational input
with a real root. For its $k$ metrics the curve has genus $nk-1$.
The two known points at infinity give no drawing. For a fixed
generator and any fixed finite list of totally real fields, at most
$O(\sqrt X)$ eligible multipliers up to $X$ even give an affine point
over the list. This rules out treating a typical multiplier as a
solution. The generator and multiplier can still vary together.

My first choice is **equation (9) before imposing the denominator
in (13)**. In the odd-degree symmetric case the curve
$$
             V^2=N_{K/\mathbb Q}(1+U t^2)
$$
has genus $(n-1)/2$. One usable primitive $u$ in a prescribed kind of
real cyclic field of degree at least $n+1$ supplies the needed metrics
by conjugation. The helper field itself is solvable. The less flexible
genus-$n$ version (13) absorbs the local and sign conditions at the
cost of a coordinate of degree at least $2(n+1)$. These are sufficient
tests. Low genus relative to (11) does not guarantee any such point.

**A concrete test for the next attempt.** Vary the integral generator
$t$ in the presented input algebra together with $u$ in the cyclic
helper. Try to enforce the square identity in (9) by constructing
$w$ in the compositum with $w^2-1=u t^2$. Require the quotient
$(w^2-1)/t^2$ to lie in the helper, to have the full conjugate orbit
and to be totally positive. A direct identity gives the witnesses
without the local descent. If using only the norm, retain the
local conditions of §8.3. Reject a construction if it forces $u$
into a proper subfield too small to provide enough distinct conjugates,
requires target roots as coefficients, or only solves finitely many
local conditions. A useful negative must exclude a defined family
of constructions uniformly. The point problem itself remains open.

**Before building further on the reductions**, audit [Global Factors
§§4–6](Wall-Global-Factors.md) on the local divisor and two-section
arguments and [translation gonality §§3–5](Wall-Translation-Gonality.md)
on even contacts and interpolation. This checks both the proposed
target restriction and the reason to deprioritize translation families.

**Separate track.** For a near-term degree result, prioritize the
common degree-eleven and degree-twelve reduction over additional
real-line searches. [Legendre Shears §§5–6](../generalization/LEGENDRE-SHEARS.md)
[proof-review, exact] leaves a special degree-35 auxiliary with
one real root. That root still needs a construction. The normal
group can be $S_{35}$. [Sextic Reach](../beyond-octics/Sextic-reach.md)
[proof-review, interval, exact] already treats two or more nonreal
pairs in degree eleven. The open separable signatures have nine
or eleven real roots. [Elliptic 11-division](../beyond-octics/Level11-sextic.md)
[proof-review, exact] is a genuine higher-degree family, with
[modular consequences](../generalization/MODULAR-VALUES.md)
[proof-review]. [Level 13](../beyond-octics/Level13-landing.md)
[proof-review, exact] needs a different idea from the tested
low-weight landing. Neither level settles arbitrary inputs.

## 5. Keeping the ledger usable

The research record is valuable. Finding the current decision was
needlessly difficult. Before this review the index was about 64 KB,
the plan 115 KB and Front 4 another 127 KB. The old headline stopped
at degree eight, the same index's table labelled nine and ten
paper proofs, and its separate track already linked the Lean theorem.
Dated next steps in several files pointed to different sessions.
These are coordination errors with mathematical consequences.

Use [INDEX](ledger/INDEX.md) for the current state and suggested
order. Keep the reason for a verdict and the scope in the relevant
front and [CLAIMS](ledger/CLAIMS.md). Put the chronological account
in the [monthly log](ledger/LOG/2026-12.md). Keep audit requests in
[IDEAS](ledger/IDEAS.md). On a status change, replace the short
current entry and retain the previous evidence in the log. A long
series of dated summaries in the index recreates the original problem.
