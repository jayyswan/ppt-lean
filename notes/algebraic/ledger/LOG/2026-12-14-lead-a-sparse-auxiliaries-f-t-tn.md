# 2026-12-14 — Claude Code (Opus 5.5) — Lead A: sparse auxiliaries $F(t,t^N)$

- **Front:** `FRONTS/trinomial-and-PRC.md` (IDEAS Lead A)
- **Mechanism tested:** Reconstructed the lost Codex turn [179]–[180] (the transcript has only three one-line progress messages): a fixed plane curve $F=0$ meets the monomial curve $s=t^N$, and $S_n$ is forced by three primes (Newton-polygon $q$-cycle, Eisenstein, slope-$\tfrac12$ transposition) plus Jordan's theorem.
- **Outcome:** Lemma proved `[proof-review]`. PARI certifies $t^n+30t^6+18t^2+90$ (one real root) and $t^n+30t^3+18t^2+90$ as $S_n$ in infinitely many degrees `[exact]`; the predicted set equals the computed set for $n\le200$; `polgalois` S8/S10, Frobenius cross-checks, and four controls all pass. **Relevance test fails:** obtaining the auxiliary root is the same as obtaining a point on $\{F=0\}$, and the shapes we can solve (lines; $as^k=p(t)$, Lean `powerLaw_root_Pconstructible`) lie on curves whose points are already dense. Lead A closed.
- **Artifacts:** `notes/algebraic/LeadA-sparse-auxiliaries.md`, `notes/algebraic/scripts/A_sparse_aux.gp`, `notes/algebraic/scripts/A_sparse_aux_out.txt`.

<!-- migrated from LOG/2026-12.md line 44 -->
