# 2026-12-18 - Claude Code (Opus 5.5) - Wall-Isaacs: four real embeddings force a decisive step

- **Front:** `FRONTS/trinomial-and-PRC.md`, following `Wall-Complex.md` §6.1 ($\mathrm{CRT}_5$ attempted directly). Write-first. One exact finite-group check, used to verify a proof step.
- **Uniform statement:** do Isaacs/decisive-curve arguments apply to real targets that are not totally real, in particular to $\mathrm{CRT}_5$, which `Wall-Complex.md` Remark 4.2 called free of them?
- **Mechanism:** count the fixed points of complex conjugation on cosets: the real embeddings of each real subfield of the Galois closure. A trinomial has $\le3$ real roots, so a meeting field with $\ge4$ real embeddings cannot be a whole trinomial root field.
- **Outcome:**
  - Theorem I `[proof-review]`: $m(\theta)\ge4$ forces a labelled-block trinomial step in every tower, over every real base. It generalises the decisive "first change of group" theorem.
  - Lemma 2 `[proof-review]`: complex trinomial data has $m\ge5$, $q_{\min}=n^2$.
  - Group data `[exact]`: $n=5$, 319 $c$-stable subgroups, min fix 5 at index 25. The $m\le3$ cases are quintics with $r=1,3$ and sextics with $r=0,2,4$. Controls: 59 subgroups of $A_5$, 501 of $A_6$.
- **Verdict:** Remark 4.2 is corrected. $\mathrm{CRT}_5$ is decisive-hard ($n\ge50$), with the same N1-key break point as the totally real quintic. Nothing is proved about membership in $M$.
- **Literature:** two web searches ("real resolvent degree"; casus irreducibilis for trinomials) found no source.
- **Artifacts:** `notes/algebraic/Wall-Isaacs.md`; `scripts/WALL_isaacs_fixedpoints.py` and `_out.txt`; CLAIMS row Wall-Isaacs; PLAN-wall §3 status and log; FRONT §4; INDEX; IDEAS Lead I (Lead Z(a) corrected).

<!-- migrated from LOG/2026-12.md line 378 -->
