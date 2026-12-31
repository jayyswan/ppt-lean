# External check: OpenAI, "The arithmetic tensor curve" (Dec 30, 2026)

2026-12-31 UTC · Claude Code (Opus 5.5) · Front 4 · full $P$ · relevance check of an external release (Arya's request)

Source: [openai/math, preprints/The-arithmetic-tensor-curve-December-30-2026](https://github.com/openai/math/tree/main/preprints/The-arithmetic-tensor-curve-December-30-2026),
29 papers and 10 companions (about 16,000 pages), read at commit `a2bbc6fd`. Only the READMEs, the guide's table of contents and
the statement sections of Paper XII were read. **No proof was checked.** Everything below that uses the series is an
**unrefereed input**, at best `[proof-review]` by the repo's rule for the Dec 11 and Dec 19 OpenAI preprints.

## 1. What the series claims (headline statements)

- II, VII: GRH for Hecke $L$-functions and for all unitary cuspidal $\mathrm{GL}_n$ (and Ramanujan).
- VI: Hasse–Weil continuation and functional equation for smooth proper varieties over number fields.
- VIII: global Langlands group for $\mathrm{GL}_n$, functoriality, strong Artin.
- XII Thm "Central order formula" and Cor. "abelian": for every abelian variety $A/F$ and Galois $H/F$ with group $\Delta$,
  $m_\tau=\operatorname{ord}_{s=1}L(A,\tau,s)=\dim\operatorname{Hom}_\Delta(\tau,A(H)\otimes E)+\dim\operatorname{Hom}_\Delta(\tau,V_\ell Ш(A/H)\otimes E)$.
  With Ш finite (Dec 19 preprint, already used by [Elliptic Shifts](Wall-Elliptic-Shifts.md)), the second term is zero.
  So: **BSD rank formula, Galois-equivariantly, for all abelian varieties over all number fields.**
- XIII Bloch–Kato order conjecture; XIV Néron–Tate pairing as a cup product; XVII Fontaine–Mazur for HT weights $\{0,1\}$;
  XXIX $\gamma$ and $\log 2\pi$ algebraically independent over the field of periods of the curve.
- openai/math `lean/ComparatorChallenges/` has statement files `BSD`, `EquivariantBSDRank`, `BlochKato`,
  `GrandRiemannHypothesis`, `StrongArtin` with named solution modules under `lean/OAI/NumberTheory/`. Not built or
  audited here.

## 2. Relevance gate against the current node

The node ([INDEX](ledger/INDEX.md), [Review 2026-12-31](Wall-Review-2026-12-31.md)) needs **one sporadic point per input
field**: a rational point of the $r_0=0$ Joint Variety quotient, equivalently of $(R_{K/\mathbb Q}H_m)/\iota$, or a point $P$ on
the curve (9) of [Global Factors](Wall-Global-Factors.md#L852) with $[P-O]\in2\operatorname{Jac}(C)(H)$
([Cyclic Torsion](Wall-Cyclic-Torsion.md)). The Review asks for an arithmetic source such as Mordell–Weil growth.

**(R1) Mordell–Weil growth is now available on demand [input: unrefereed].** Let $C_{c'}:\ c'y^2=F(x)$ be a twist as in
[Quadratic Completion §2](Wall-Quadratic-Completion.md), $n=\deg F$ odd, so $\infty$ is a rational Weierstrass point.
For a quadratic character $\chi_e$ with $w(\operatorname{Jac}C_{c}\otimes\chi_e)=-1$, the functional equation (VI) makes
the central order odd, and XII + finite Ш give $\operatorname{rank}\operatorname{Jac}(C_{ce})(\mathbb Q)\ge1$. Before this,
root number $\Rightarrow$ rank parity was known only for special abelian varieties (2-parity results for elliptic curves with
an isogeny, as in the [Elliptic Shifts audit §2.3](Audit-Elliptic-Shifts.md)), not for hyperelliptic Jacobians of genus
$(n-1)/2$. Every rational class has a reduced Mumford pair over $\mathbb Q$, so a class of full degree gives a layer-1
solution of Quadratic Completion. **But layer 1 was already free** (the $\deg g=2n+2$ case, §2 there), so this is not progress.

**(R2) Where the requirement actually fails.** Quadratic Completion §6.4 and the Review need classes that **land on a thin
set**: on $W_2-2\infty$ (quadratic points over the next tower layer), or the specific class $[P-O]$ for a point $P$ of a
curve of genus $\ge2$ to be 2-divisible. The equivariant rank formula says how big $A(H)\otimes\mathbb Q$ is in each
isotypic part. It says nothing about which lattice points lie on $W_2$ or on the curve, and [Governing Field](Wall-Governing-Field.md)
GF3 already makes Mordell–Weil coset rules thin. [Rank Growth](Wall-Rank-Growth.md) Cor. MW (rank and root number play no
role in row-separated families) is unchanged. A degree-$g$ effective representative of a class is defined over a field of
degree $\le g$ that one does not control, so it does not give a point over a prescribed 2-tower $J$.

**(R3) GRH (II, VII).** PARI `bnfinit` class groups become unconditional modulo the preprint. This affects only the
per-instance checks marked "GRH-conditional" ([Odd Narrow](Wall-Odd-Narrow.md) check,
`scripts/WALL_odd_helpers_genus.gp`, `scripts/WALL_odd_helpers_shifts.gp`). No node changes.

**(R4) No use.** No repo claim depends on strong Artin, functoriality or Fontaine–Mazur. Heegner/CM sources stay blocked
by [Ampleness Ladder](Wall-Ampleness-Ladder.md) Prop. SP (no modular or Shimura parametrisation of $C_f$). XXIX does not
give André's period conjecture for 1-motives, which [Toolkit Escape](Wall-Toolkit-Escape.md) (C) assumes.

## 3. Verdict on the current node

**The wall did not move.** The one genuinely new tool for this project is (R1): positive rank of hyperelliptic Jacobians
over tower fields whenever a root number is $-1$, so "find Mordell–Weil growth" is no longer the missing step of the Review's
lead. What is missing is the **landing condition** (R2): a lattice point of the Jacobian that lies on $W_2-2\infty$ or
comes from the curve with the right 2-divisibility. A proposal that cites (R1) must say how it hits that thin set.
If (R1) is used, cite XII Cor. "abelian" + Dec 19 Ш finiteness as unrefereed inputs and check the root-number formula for
the twist family.

## 4. Every route on the wall map (added same day, at Arya's request)

The table checks each live route, conditional result and named missing input in the ledger against the release.
"Release item" names the paper whose claim would bear on it.

| Route or missing input | Where | Release item | Effect |
|---|---|---|---|
| Point test (9)/(10), (11), shift routes, Quadratic Completion | [Global Factors §8](Wall-Global-Factors.md), [Review 12-31](Wall-Review-2026-12-31.md) | XII (rank) | §2: rank on demand, landing condition untouched. See the uniform reason below. |
| Elliptic Shifts (two shifts) and its inductive form (CV$_K$) | [Elliptic Shifts](Wall-Elliptic-Shifts.md), [Ampleness Ladder](Wall-Ampleness-Ladder.md) | XII, VI | Rank forcing by root numbers now works for abelian varieties of any dimension, not only elliptic curves with an isogeny. Three or more fixed shifts live on a curve of genus $\ge5$ ([Lemma F](Wall-Odd-Towers-General.md), Solvable Points Lemma 3.4), so this still caps at two. Moving forms along Mordell–Weil also cap at two ([Rank Growth](Wall-Rank-Growth.md) Cor. MW, whose hypothesis "$E(K)$ not in the division hull of $E(B)$" XII lets one force). (CV$_K$) is a 2-torsion class-group question; GRH does not decide 2-ranks. |
| Genus $\le1$ families: (F-mix), (MOG$_3^s$), Humbert arrays, (T-E0) | [Offset Families §4](Wall-Offset-Families.md), [Moving Gonality](Wall-Moving-Gonality.md), [Humbert Arrays](Wall-Humbert-Arrays.md) | XII, VI | If an elliptic curve is ever found on these solution varieties, the release would settle its "positive rank" sub-step by a root-number computation. Finding the curve is the open part. Joint Variety B / Joint Families E already exclude covering genus-$\le1$ families in their ranges. |
| Taylor's Question 5.5, $\mathbb Q^{\rm solv}$ PAC or ample | [Solvable Points §§1.4, 5](Wall-Solvable-Points.md), `Pptc/Taylor/` | none | Not claimed anywhere in the series. Taylor's own motivation (modularity by solvable base change) is bypassed by VIII, but the question about points is untouched. |
| Genus-one solvable points (Pál's question, (CW$_{\rm TR}$)) | [Solvable Points](Wall-Solvable-Points.md) | VIII, XII + Dec 19 Ш | Plausibly easier: modularity over number fields (VIII), rank = order and finite Ш are the inputs Çiperiani–Wiles lacked outside $\mathbb Q$. Heegner points and Kolyvagin over general fields are still missing; not checked. Even a full answer acts only through genus-$\le4$ curves, which Solvable Points Thm 3.7 confines to the high-weight stratum (GC$^{\rm hw}$). |
| Section conjecture route | [Taylor Sections](Wall-Taylor-Sections.md), [Section Descent](Wall-Section-Descent.md) | none | Nothing anabelian in the series. |
| Bombieri–Lang finiteness | [Joint Variety Cor. 5.2](Wall-Joint-Variety.md), CLAIMS "Scalar-norm target" | none (Dec 11 preprint) | Not this release. It limits how many points exist; it never produces one. |
| Colliot-Thélène for RC varieties (B5-CT, nonics) | CLAIMS B5-CT | none | Brauer–Manin is not treated. |
| RD meta-walls, N1, CRT, H($F$), the ladder | [Wall-Arith](Wall-Arith.md), [Wall-Ladder](Wall-Ladder.md), [Wall-Complex](Wall-Complex.md) | none | Function-field and geometric statements; no L-function input applies. |
| Transcendental tools in $P$ (arc length, periods) | [Toolkit Escape](Wall-Toolkit-Escape.md) (C) | XXIX | (C) assumes André's period conjecture for 1-motives and Schanuel. XXIX proves particular independence results ($\gamma$, $\log2\pi$), not those. Its general result (Prop. `arithmetic:points`, Thm `intro:shared`) makes period matrices generic for the tensor group of *its own* category, which it explicitly does not identify with the motivic Galois group ("We do not identify our Betti group with that group"), and the independent coordinates it selects come mostly from extensions of 2-dimensional modular systems. It never treats 1-motives or elliptic logarithms of algebraic points, which is what GPC1 is about. (C) is an obstruction, so proving it would close a door, not open one. |
| Class numbers, Chebotarev primes | [Odd Narrow](Wall-Odd-Narrow.md), Global Factors §§8.2–8.3 | II, VII (GRH) | Existence arguments are already unconditional. Only per-instance PARI checks become rigorous. |
| Beyond octics (degree-35 root, D12 line, Level 13) | [Beyond octics](../beyond-octics/README.md) | none | Geometric constructions over $P$; no arithmetic input is missing there. |
| Disproof side | PLAN-wall §3.C | none | No invariant of $P$ is expressed through L-functions, so nothing gives an obstruction either. |

**Uniform reason why rank alone cannot close any of these.** Every remaining demand is a point on a subvariety $X$ of an
abelian variety $A$ that contains no translate of a positive-dimensional abelian subvariety: a curve of genus $\ge2$ in its
Jacobian, $W_k$ with $k<g$ (Joint Families' window), or $W_2-2\infty$. By Faltings' theorem on subvarieties of abelian
varieties, $X(H)=X\cap A(H)$ is finite for every number field $H$, however large the rank of $A(H)$. So the size of $A(H)$,
which is all the release controls, does not decide whether $X(H)$ is empty. The needed input is an existence theorem for
points on such $X$, and the series contains none.

**Lean status.** openai/math has `OAI.NumberTheory.BirchSwinnertonDyer.EquivariantBSDRank` (about 20,800 files under that
folder) for the challenge `equivariant_bsd_rank`: order at $s=1$ of each Artin-twisted $L$-function equals the multiplicity
of $\tau$ in $A(F)\otimes\mathbb C$. The statement has no functional equation, so "root number $-1$ forces rank" still needs
Paper VI. Not built or audited here.

## 5. Toward a theory of where the points land (Arya's question, same day)

Question: can the release's results or methods predict *where* the needed points lie, not only how many Jacobian points
there are? Three layers, from solid to speculative. Running example: the INDEX target, $a\in K\setminus\mathbb Q$ with
$C_m(a)\in\delta K^{\times2}$, i.e. a point $P=(a,\cdot)\in H_\delta(K)$, $H_\delta:\ \delta y^2=C_m(x)$, genus $g=m/2-1$.
Write $\rho$ for the standard $(n-1)$-dimensional representation of $S_n$ attached to $K$, so that
$\operatorname{Ind}_{S_{n-1}}^{S_n}1=1\oplus\rho$.

### 5.1 A necessary L-function criterion [proof-review; inputs XII, VI, Dec 19 Ш, unrefereed]

$\operatorname{Jac}(H_\delta)(K)\otimes\mathbb C=\operatorname{Jac}(H_\delta)(\mathbb Q)\otimes\mathbb C\ \oplus\ \mathbb C^{m_\rho}$, with
$m_\rho=\operatorname{ord}_{s=1}L(\operatorname{Jac}H_\delta\otimes\rho,s)$ by XII Cor. "abelian" and finite Ш.

**Proposition N.** Let $P\in H_\delta(K)$ with $x(P)$ generating $K$, and let $P_1,\dots,P_n$ be its conjugates. If
$m_\rho=0$, then $n[P_1]-\sum_i[P_i]$ is torsion in $\operatorname{Jac}(H_\delta)$. Applying $\sigma\in S_n$ and subtracting,
every difference $[P_i-P_j]$ is then torsion. For $g\ge2$ the points of $H_\delta$ pairwise differing by torsion form finitely
many torsion packets (Raynaud applied to the surface $H_\delta-H_\delta\subset\operatorname{Jac}$), so only finitely many $a$ arise this way, uniformly for all $K$. **Caveat:** this needs $H_\delta-H_\delta$ to contain no translate of an elliptic curve. $\operatorname{Jac}(H_m)$ is likely split (Chebyshev symmetry), so check this before relying on it. Hence:

> outside a finite exceptional set depending only on $(m,\delta)$, an admissible $a$ for $K$ with multiplier $\delta$ exists
> **only if** $L(\operatorname{Jac}H_\delta\otimes\rho,s)$ vanishes at the centre.

$V_\ell\operatorname{Jac}\otimes\rho$ is symplectic ⊗ orthogonal, hence symplectic, so it has a root number $w_\delta(K)=\pm1$,
computable from local data. When $w_\delta(K)=-1$ the centre is a zero automatically (VI). When $w_\delta(K)=+1$, vanishing
is "accidental" (the minimalist expectation is that it is rare; this is a heuristic, not a theorem).

**Prediction (falsifiable).** Admissible $a$ land in the twists $\delta$ with $w_\delta(K)=-1$, apart from the finite torsion
exceptions and rare accidental zeros. The same argument applies to the point test (9) (curve $C$, helper field $J$ in place
of $\mathbb Q$, the relevant isotypic piece in place of $\rho$) and to each column of the Joint Variety.

In genus one ($m=4$) Proposition N is an **equivalence**: a new point of $E_\delta(K)$ has $x$ generating $K$, so points exist
iff $m_\rho\ge1$. This is the Elliptic Shifts mechanism, now with no isogeny or parity hypothesis.

### 5.2 Where on the Jacobian: Chabauty–Kim [cited; implication not re-proved here]

[Kim, Publ. RIMS 45 (2009)](https://arxiv.org/abs/math/0510441) shows that his Conjecture 2 on Selmer dimensions implies
finiteness of the depth-$n$ Chabauty–Kim loci, which contain the rational points of a curve of genus $\ge2$ as zeros of
explicit $p$-adic iterated integrals. His Observation 1 says that a fragment of Bloch–Kato implies Conjecture 2. XIII claims
Bloch–Kato, so the release would make this "landing locus" theory unconditional for every such curve over $\mathbb Q$.
For hyperelliptic curves over $\mathbb Q$ this was already known unconditionally
([Ellenberg–Hast](https://arxiv.org/abs/1706.00525), solvable covers of $\mathbb P^1$). The new part would be curves that are
not solvable covers, and points over number fields through restriction of scalars (not checked). This locates points
inside a finite $p$-adic set. It is an upper bound, not an existence theorem.

### 5.3 A dimension heuristic for whether points exist [heuristic, untested]

$K$-points of $H_\delta$ are $\mathbb Q$-points of the $n$-dimensional $R_{K/\mathbb Q}H_\delta$ inside the $ng$-dimensional
$R_{K/\mathbb Q}\operatorname{Jac}$, whose $\mathbb Q$-points have rank $r=r_{\mathbb Q}+m_\rho$. Restriction-of-scalars Chabauty
(Siksek) applies when $r\le n(g-1)$, and the $p$-adic expected dimension $r+n-ng$ of the intersection is negative there.
Typical $m_\rho$ is 0 or 1 (minimalist), while $n(g-1)\approx n^2/2$. So the heuristic predicts that **for typical $K$ and
any single $\delta$, no admissible $a$ exists**. Points can occur only for $K,\delta$ with abnormally high central vanishing,
or through the infinitely many choices of $\delta$ and helper fields $J$, whose combined count this heuristic does not
settle. This sharpens the Review's "sporadic point" into a statement about where to look: twists with $w=-1$ and
large analytic rank.

### 5.4 What this does and does not give

- It gives a **filter**: a computable necessary condition (central vanishing) and a sign test that predicts which twists can
  carry points. A search for the INDEX target or for (9) can be restricted to $w=-1$ twists.
- It gives **no existence**. Proposition N is one-directional for $g\ge2$, and §5.3 is negative for typical inputs.
- First test if this is pursued (AGENTS §5.2(a), one hour): on any curve family where points have been found (the QC
  degree-7 hits, Humbert arrays, Elliptic Shifts data), compute $w$ for the relevant twisted $L$-function and check that
  every genuine point sits at a central zero. A point at a nonzero central value would refute Proposition N.
  Arya's decision (2026-12-31): take the release's claims as true; do not test them. Use the series as an accepted input and tag uses `[input: OpenAI Dec 30, accepted by Arya]`.
