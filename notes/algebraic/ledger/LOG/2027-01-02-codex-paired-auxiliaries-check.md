# 2027-01-02 · Claude (Opus 5.5) · Front 5 · Check of Codex commit cf5bf5e (disjoint entries, paired auxiliaries)

- Scope: spot checks of [Paired Auxiliaries](../../Wall-Paired-Auxiliaries.md), [Disjoint Entry](../../Wall-Disjoint-Entry.md), [Paired Heights](../../Wall-Paired-Heights.md). Not a line-by-line audit.
- [exact] GAP: maximal subgroups of $S_9$, $S_{10}$ have indices $2,n$ and then $\ge\binom n2$; the $\mathbb F_2$ permutation modules of $A_{10}$, $A_{11}$ have nontrivial factors of dimension 8 and 10. Both agree with Disjoint Entry (1) and §5.1. Script [CHECK_disjoint_entry.g](../../scripts/CHECK_disjoint_entry.g).
- [proof-audited] Disjoint Entry §3 block lemma and §5.1 small-index argument (Bochert bound checked at $n=9,10,11$) read correctly.
- Codex's script reruns and passes. `ledger.py check` ok.
- Ledger gap fixed: Disjoint Entry and Paired Heights had no ledger entries. Added [disjoint-entry-degrees](../CLAIMS/disjoint-entry-degrees.md) and [paired-height-gap](../CLAIMS/paired-height-gap.md).
- Not checked: Paired Auxiliaries (A)–(E), §§2–7; Paired Heights §§2–3; Disjoint Entry §4.2 and §6.
- Wall unchanged: all new results are obstructions to specific paired mechanisms; dense quadratic pairs remain open.
