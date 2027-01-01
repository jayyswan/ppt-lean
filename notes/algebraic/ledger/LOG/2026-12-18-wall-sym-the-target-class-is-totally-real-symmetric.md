# 2026-12-18 - Claude Code (Opus 5.5) - Wall-Sym: the target class is totally real symmetric polynomials over Q

- **Front:** `FRONTS/trinomial-and-PRC.md`, inventory item L2 of `Wall-Arith.md` §6 (which global-field existence theorems apply). Write-first. No computation.
- **Uniform statement:** the target class of the wall: which real algebraic numbers must $F$ contain to be real closed?
- **Mechanism:** Geyer–Jarden–Razon: a field $M$ that is "weakly symmetrically $K$-stably PSC" is PSC (GJR17 Props 12.4/13.3; JR18 Lemma 3.3). Check the hypothesis for $\mathbb Q^{\rm tr}_{\rm symm}$ via Hilbert irreducibility with archimedean density. Pass to $F$ via Lemma P (algebraic extensions of PRC fields are PRC) and S98.3.
- **Outcome:**
  - Thm S, Thm S′ `[proof-review]` on cited theorems: $F=\mathbb R_{\rm alg}\iff$ one root of every totally real $S_d$-polynomial over $\mathbb Q$ lies in $F$.
  - Lemma P `[proof-review]`, previously "recalled" in `Triage-Fi-PAC.md` §4.
  - Cor S3 `[proof-review]`, source-reading of GJR17's quantifiers: any degree threshold works, so there is no first open degree.
  - Cor S2: the same holds for $W_\mathbb C$, using $\mathbb Q_{\rm symm}$ PAC (Fried–Jarden 18.10.4).
- **Verdict:** a real node change (target class), not a membership result. Non-symmetric targets are off the critical path. N1-key remains the break point.
- **Literature:** GJR17 (NYJM 23, 2017), JR18 (Glasgow Math J 61, 2019), GJR18 preprint "Composita of symmetric extensions of $\mathbb Q$", read from fetched PDFs (not stored in the repo).
- **Artifacts:** `notes/algebraic/Wall-Sym.md`; CLAIMS row Wall-Sym; FRONT §1 item 8a and §4; PLAN-wall §3 status and log; INDEX front 4; IDEAS Lead S.

<!-- migrated from LOG/2026-12.md line 390 -->
