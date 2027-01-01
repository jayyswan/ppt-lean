# 2026-12-30 UTC · Claude Code (Opus 5.6) · Front 4, audit of Cyclic Torsion and Prescribed Frobenius

- Picked up two Codex drafts from `2d3bc95` that had no ledger entries or controls. Mechanism under test: torsion and lower-layer division as sources of the (9) point. Falsifiable step checks were run before the claims were accepted.
- [Audit](../../Audit-Cyclic-Torsion-Frobenius.md): Cyclic Torsion §§1–5 sound in their scopes [proof-audited]. Prescribed Frobenius §§2.1 and 4 [proof-audited], §§2.2–3 [proof-review] with two steps left.
- [Controls](../../scripts/WALL_cyclic_torsion_controls.gp), [output](../../scripts/WALL_cyclic_torsion_controls_out.txt) [exact]: formal 5-torsion on 11a1 (valuation 1/4, chi action), colliding branches with 3 inert, the counts 3 and 18, worst-case ramification e = 4m dividing 2(q-1) for q = 17, 41, 73, the Chevalley–Warning orbit in F_{p^44} for p = 2, 3, and the endpoint frame identities. All passed.
- Exact form of the remaining condition: (10) holds iff [P-O] is in 2 Jac(C)(H), by injectivity of the x-T map for odd degree [proof-review, standard descent]. The point problem itself is unchanged.
- Updated CLAIMS, Front 4, INDEX and IDEAS. No Lean changes.

<!-- migrated from LOG/2026-12.md line 1360 -->
