# 2026-12-14 — Claude Code (Opus 5.5) — Triage of Leads F and D(2)

- **Fronts:** `FRONTS/trinomial-and-PRC.md` (Lead F), `FRONTS/totally-real-nonics.md` (Lead D option 2)
- **Lead F (Humbert exception):** Shown to be circular as a disproof route. The exception requires a totally real quintic $K/M$. A curve over a number field is exceptional over $M$ iff $\theta_0\notin M$. The norm is no obstruction, and the deck module $(\mathbb Z/2)^4$ is irreducible for $A_5/S_5$, so there are no rational quotients `[proof-review]`. Demoted to an intermediate density question. Surviving sub-question: $L$-points on Humbert curves of rational $S_5$ quintics.
- **Lead D(2) (B5 search on PSL(2,8)):** The LMFDB has exactly two totally real 9T27 and two totally real 9T32 fields, all with $|D|\sim10^{37}$–$10^{45}$ and root disc $\ge 1.36\cdot10^4$. PARI confirms the groups, signatures and discriminants `[exact]`. Reduced-basis scale $a\approx66$–$194$ vs $2.2$ for the `9T33` success. The heuristic B5 count $\asymp R/a^8$ needs a radius of about $5\cdot10^{13}$ `[numerical]`. The search route is closed; M-P0 needs structure or a moving family.
- **Artifacts:** `notes/algebraic/LeadDF-triage.md`, `notes/algebraic/scripts/D2_psl28_b5_scale.gp`, `notes/algebraic/scripts/D2_psl28_b5_scale_out.txt`.

<!-- migrated from LOG/2026-12.md line 50 -->
