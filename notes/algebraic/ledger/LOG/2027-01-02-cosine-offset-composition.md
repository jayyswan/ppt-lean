# 2027-01-02 · Codex (GPT-6) · Front 5 · Cosines followed by offsets

- Reconsidered the offset pivot. The two-cycle obstruction misses the sufficient squarefree class in [Global Factors §6](../../Wall-Global-Factors.md). The earlier simultaneous-square and signed-relation failures still matter.
- [Cosine–Offset Composition](../../Wall-Cosine-Offset-Composition.md) [proof-review] prescribes the entire shift field before varying the offset coefficients. The resulting symmetric fields can be disjoint and outside the full cosine prescription.
- [Replay](../../scripts/WALL_cosine_offset_composition.py) [exact, interval] recovers the two lists from a public residue class and a degree-448 polynomial. A perturbation of coefficient 14 preserves the proposal but fails the full identity.
- [Quadratic collision](../CLAIMS/shift-collision-cubic.md) [proof-review] forces an output index divisible by three under unit hypotheses, checked at 67 on the recovered presentation.
- The generic uniqueness assertion depends on [Reciprocal Sections 4](../CLAIMS/reciprocal-sections-4.md). Replayed the two rank checks modulo 1153.
- Use both methods. The input-specific individual square identity remains open. [Audit and test](../IDEAS/2027-01-02-cosine-offset-audit.md). No Lean changes.
