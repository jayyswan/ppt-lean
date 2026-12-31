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

## 3. Verdict

**The wall did not move.** The one genuinely new tool for this project is (R1): positive rank of hyperelliptic Jacobians
over tower fields whenever a root number is $-1$, so "find Mordell–Weil growth" is no longer the missing step of the Review's
lead. What is missing is the **landing condition** (R2): a lattice point of the Jacobian that lies on $W_2-2\infty$ or
comes from the curve with the right 2-divisibility. A proposal that cites (R1) must say how it hits that thin set.
If (R1) is used, cite XII Cor. "abelian" + Dec 19 Ш finiteness as unrefereed inputs and check the root-number formula for
the twist family.
