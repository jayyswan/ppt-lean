# 2026-12-22 · Claude Code · R-d audit (Entry Steps, Odd Towers General) and R-c (quadratic layer)

- Relevance gate: R-d audits the results Arena B/E build on; R-c asks whether shifts from $\mathbb Q(\sqrt q)$, $q$ free, give $\ge n-3$ honest forms at one generator for every $K$ (would settle the wall via Nearby Poles + (MS-Sym/Q)). Outcomes pre-registered in Wall-Review-2026-12-22 R-c.
- [proof-audited, same model family] notes/algebraic/Audit-Entry-Steps-Odd-Towers.md: Entry Steps Thm A, Lemma A1, Cor A2, Ex 2.3, Thm C, Prop 3.2, Cor 4.1–4.3; Odd Towers General Thm C′, Cor C′1, Prop E, Lemma F all pass. Dixon–Mortimer 5.2B citation replaced by a Bochert argument (§2). Scope note S1: C′ needs an $n$-cycle in $G$ (vacuous for $A_n$, $n$ even).
- [exact] reruns: scripts/WALL_entry_degrees.g (GAP 4.12, identical output), scripts/WALL_entangled_example.gp (PARI 2.15, identical), scripts/WALL_odd_towers_general.py (pass). GAP and PARI installed this session at Jason's suggestion.
- [proof-review] notes/algebraic/Wall-Quadratic-Layer.md Lemma Q1: both roots of $x^2+px+r$ honest at $s$ iff $(2ws)^2=\Delta w^4+2pw^2+1$, $w\in K^\times$ (ES Thm 1 = split fibre, Odd Towers Prop E = non-split fibre). [exact] scripts/WALL_quadratic_layer.py.
- R-c outcome: neither (i) nor (ii). Finite per generator (Audit-RL-4 Prop B), family-free at ES generators (Joint Families U/E through the finite map forgetting the pairing), no uniform bound with known tools (uniform Mordell–Lang depends on rank), no many-pairs mechanism (Lemma F). Line stopped; recorded as sporadic (B-ar)-type demand.
- Explored, not written as results: the "Galois group over $P$ of a minimal counterexample is primitive" observation (already in substance S82.1/S83, (RG_S)); a trinomial $m$-cycle exclusion for root-free entries (left in IDEAS as an unchecked lead, exception-shaving caveat).
- Next: Arena E, Entry-Steps §5 Next 1, positive side first. Wall status unchanged; no root acquired. Pushed directly to main.

<!-- migrated from LOG/2026-12.md line 872 -->
