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
