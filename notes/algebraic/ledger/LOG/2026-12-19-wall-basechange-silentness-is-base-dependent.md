# 2026-12-19 - Claude Code (Opus 5.5) - Wall-BaseChange (silentness is base-dependent) and Wall-RD (Jason's RD question)

- **Front:** `FRONTS/trinomial-and-PRC.md`, following `Wall-Twist.md` §6 Next 1 / IDEAS Lead I, plus Jason's question "what can be proved conditional on RD unbounded?".
- **Uniform statements:** (a) is $(S_{2k},c)$ with $c$ fixed-point-free 4-real for all $k\ge4$, so that targets built from nonreal roots become Isaacs-structured after the reachable base change that adjoins the real roots? (b) Does any RD hypothesis decide or constrain the wall?
- **Outcome (a):** yes. Thm B: $k=4,5,6$ `[exact]` (GAP 4, `notes/algebraic/scripts/WALL_basechange_fpf.g`, output `.out`, about 2 min; $m=4$ and $q_{\min}=15$ at $k=4$; $m=2$ at $k=3$). $k\ge7$ is a paper proof (centraliser index, $A_k$-submodules, block analysis, 3-cycle and Jordan) `[proof-review]`. Lemma 1 (base-change form of Thm I) `[proof-review]`.
- **Consequence:** one $\operatorname{Re}z_k$ of $Z^{10}-uZ+u$ in $\mathcal T_M(R(u))$ refutes (Y-av)$_{R(u)}$. Real-data CRT for $S_n$ trinomials with $\ge8$ nonreal roots is decisive-hard. This corrects the `Wall-Twist.md` §4 label "silent, RD type".
- **Outcome (b):** RD cannot decide the wall (it vanishes on number fields, and specialisation is one-way). New Thm W `[proof-review]`: a single template producing real roots of $f_c$ on a Zariski-dense set of $c\in\mathbb Q^n$ gives $\mathrm{RD}(n)\le1$ (unconditional). So, if RD is unbounded, a true wall is Zariski-wild, with library complexity at least linear in the height. Other RD-conditional results catalogued with scope.
- **Verdict:** a node change (silent classification corrected; (Y-av)'s first instance needs only one real part), plus a scoped answer to the RD question. No membership result. Break point unchanged: (Y-av)$_{R(t)}$.
- **Artifacts:** `notes/algebraic/Wall-BaseChange.md`, `notes/algebraic/Wall-RD.md`, the GAP script and its output; CLAIMS rows Wall-BaseChange and Wall-RD; PLAN-wall status latest+7 and log; FRONT §4; INDEX front 4; IDEAS Leads I and Y; MO draft checklist item 7.

<!-- migrated from LOG/2026-12.md line 429 -->
