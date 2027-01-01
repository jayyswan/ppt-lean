# 2026-12-21 · Ampleness of $\mathbb Q^{\rm solv}$ is not the target (Claude Code)

* [Ampleness Ladder §1](../../../Wall-Ampleness-Ladder.md), bookkeeping. The sufficient statements are (A4)/(A5): many $z\in\mathbb Q^{\rm solv}$ with $\alpha-z$ square in $\mathbb Q^{\rm solv}(\alpha)$. The analogue over $P$ is equivalent to the wall. The working form is inductive: IH$(<n)$ + (CV$_K$), one vanishing Elliptic Shifts character. No further variants (PLAN §0.1).
* [§2](../../../Wall-Ampleness-Ladder.md) [proof-review]. **Prop. SP:** $C_f$ ($D\ge6$, group $\supseteq A_D$) is not dominated by modular, Shimura or Fermat curves, so no Heegner/CM supply of solvable points. With S98.1 and Offset Gonality, every known ampleness mechanism is blocked on $C_f$.
* Recommendation (§4): attack (CV) with a governing-field mechanism. Elliptic Shifts Theorem 1 is usable: its Sha input has an external Lean proof in openai/math, `lean/OAI/NumberTheory/ShaAV/Comparator.lean`. A text audit of the import closure is clean (`scripts/EXT_lean_closure_audit.py`); not yet kernel-checked here (2026-12-22).

<!-- migrated from FRONTS/trinomial-and-PRC.md line 892 -->
