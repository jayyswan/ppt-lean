# 2026-12-17 - Claude Code (Opus 5.5) - P8 checkpoint (a): F(Q_{5,K}), no structured route

- **Front:** `FRONTS/totally-real-nonics.md` (P8 Session-124 checkpoint, option (a); `S122.4`)
- **Why (a):** the queued `real-points.md` audit could not run in this cloud session. `notes/imports/codex-2026-12/` and RA sessions S73–S123 were never pushed (no branch or PR has them), and no local folder was shared. Raised for Jason in `IDEAS.md` §3.
- **Mechanism tested:** a structured source of P-lines on Q_{5,K} (rational vertex, a low-degree cone of lines, an excess component, or an invariant subvariety), with Q_4 changing sign on the line.
- **Outcome `[exact]`:**
  - Sing Q5 = Sing Q4 = 280 block lines (patterns (3,3,3) and (6,3); all 18 patterns solved over Q).
  - Along them the singularity is a transversal A1, and the lines through a point form a cone of degree 120.
  - Plücker degree of F is 46,625, with Schubert controls 27 and 2875.
- **Outcome `[exact mod p]` + `[proof]`:**
  - F has pure dimension 6, so it is lci with omega_F = O(7). This replaces the "[Recalled]" in `Cubic-type-rows.md` §5.
  - Lemma 1: an F-point of P(K^0) with K/F primitive has 9 distinct coordinates, so it is never on a block line. No vertex descends.
  - Sec_4: the free form L can force one rational double point on X_L = {Q5 + L Q4 = 0}, but the cone of lines there still has degree 120.
- **Verdict:** (a) is the per-member wall again. Of the checkpoint options only (c), re-targeting, is left.
- **Not checked:** canonical singularities of F; PSL(2,8)-invariant complete intersections in Q5.
- **Artifacts:** `notes/algebraic/Q5-fano-scheme.md`; `scripts/Q5F_{sing_partitions,cone,conegen,puredim}.sing`, `scripts/Q5F_{schubert,identities}.py` (+ `_out.txt`).

<!-- migrated from LOG/2026-12.md line 261 -->
