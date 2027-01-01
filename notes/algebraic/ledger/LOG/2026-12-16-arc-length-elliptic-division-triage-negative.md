# 2026-12-16 - Claude Code (Opus 5.5) - Arc-length elliptic division: triage, negative

- **Front:** `FRONTS/trinomial-and-PRC.md` / `FRONTS/engines-and-ppt-primitives.md` (G1 / (T))
- **Decision (Jason):** the MO-214693 audit was dropped as off the main track. Arc-length division was picked instead.
- **Outcome:** the route stays parked. No drawable curve has a pure first-kind arc length on a non-CM curve (`H4` §1.2, `FIRST-KIND-IDEAS` §§4, 7, `R4` §3). New `[proof]` lemma: on a curve with `ds = c·ω + dB` (the `FIRST-KIND` §2.3 near-miss), one `arc_of_length` step reaches a real ℓ-torsion point only if `B(P_ℓ) ∈ P` already, so the step is a disguised algebraic one. Even success caps at `PSL(2,ℓ)` (`H4` §0.4): (T) and genus one only, never `A_n`. The only way to reopen it is a new primitive (`cosh x = c cos y`, or a Serret curve).
- **Artifacts:** `notes/algebraic/Triage-arc-length-division.md`; outreach note §4/§5 amended.

<!-- migrated from LOG/2026-12.md line 174 -->
