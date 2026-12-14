# AGENTS.md — Coordinated Research Contract (`pptc`)

This repository is the **single shared workspace** for all agents (OpenCode, Codex, Claude Code) working on PowerPoint-constructible numbers (`Pptc/` in Lean 4 and mathematical research in `notes/`). Do not create siloed working directories outside this repository for research notes or scripts.

## 1. Where to Start (Algebraic World)

Read these two files first (~15 KB total), **not** the raw archives:

1. `notes/algebraic/ledger/INDEX.md` — current frontier, status table across $M / M_8 / P$, active fronts, and cross-agent notes.
2. One relevant front file in `notes/algebraic/ledger/FRONTS/`:
   - `totally-real-nonics.md` — $A_9, S_9, \mathrm{PSL}(2,8), \mathrm{P\Gamma L}(2,8)$ totally real nonics (B5, Voight, $A_9$, P8, offsets, levels, two-squares)
   - `nonics-over-P.md` — $A_9\ r=5$ ($\mathrm{PSp}_4(3)$, conics/$\Sigma$), $S_9\ r=7$ ($y^3=x^4$, M2), certified $r \le 3$
   - `decics-over-Q.md` — decics over $\mathbb{Q}$ ($V_3$, $W_K$) and over $P$ ($A_{10}$, $S_{10}$, $V_4$ Laurent lines)
   - `trinomial-and-PRC.md` — all-degree frontier: $M$ (MO 518307), $M_8$, $P$, `(MS-2)/(MS-C)/(MS-Sym)/(RG_S)`, decisive curves, G1, independent auxiliaries, sparse degrees, inverse trees, trace ladder
   - `engines-and-ppt-primitives.md` — verified `Pptc/Defs.lean` toolkit rules, allowed/disallowed primitives, degree ladder
   - `lean-queue.md` — exact Lean ground truth (`Pptc/*.lean`) vs formalization backlog (parked: no new formalization until there are real research results)

Consult on demand:
- `notes/algebraic/ledger/CLAIMS.md` — authoritative theorem, alias, and **retraction** registry (check before citing any older archive!).
- `notes/algebraic/ledger/PLAYBOOK.md` — mathematical filters, CAS recipes (Singular/msolve/PARI/GAP), Krawczyk certification, and numerical traps.
- `notes/algebraic/ledger/IDEAS.md` — cross-agent scratchpad, audit queue, and open questions for Jason.
- `notes/algebraic/ledger/digests/` — detailed per-source extraction cards; raw provenance stays immutable under `notes/algebraic/`, `notes/imports/RealAlgebraicsProject/`, and `notes/imports/codex-2026-12/`.

## 2. Core Research Rules

1. **Always distinguish the four fields:**
   - $L = \mathbb{R} \cap \mathbb{Q}^{\mathrm{solv}}$ (real solvable numbers; Lean-proved $\subseteq P$).
   - $M$ = closure of $L$ under real roots of trinomials $x^n + ax + b$ (MathOverflow 518307).
   - $M_8$ = closure of $L$ under real trinomial roots and real roots of polynomials of degree $\le 8$.
   - $P = P_{\mathrm{all}} \cap \overline{\mathbb{Q}}$ = full PowerPoint toolkit of `Pptc/Defs.lean`.
   Never cite a full-toolkit ($P$) construction as solving $M$ or $M_8$, and never assume a primitive is drawable without checking `FRONTS/engines-and-ppt-primitives.md` and `Pptc/Defs.lean`.
2. **Name a mechanism + falsifiable test before computing.** Every research session must name a candidate mechanism that would *acquire an actual missing root* (or prove a rigorous obstruction to a named mechanism) and run a test that can fail. Do not spend sessions producing more weak necessary conditions on restricted towers or reductions of unestablished difficulty unless explicitly requested.
3. **Only unconditional results move the frontier.** Conditional results (e.g. Colliot–Thélène, Taylor's question) are logged as conditional reductions, never as closures.
4. **Charpoly-endpoint check:** Before claiming a chain closes a case, print/verify the actual nonzero charpoly degrees of the endpoint and match it against a verified toolkit engine (in degree $n$, $V_k = \{p_1 = \dots = p_k = 0\}$ feeds $x^n = (\text{deg } n - k - 1)$).
5. **Mandatory epistemic tags** on every claim, with repo-relative source path:
   - `[Lean]` — machine-checked sorry-free in `Pptc/*.lean`.
   - `[exact]` — exact symbolic / integer / PARI / SymPy / GAP verification (script named).
   - `[exact mod p]` — exact Gröbner/elimination over $\mathbb{F}_p$ (Singular/msolve) with squarefree + multi-prime irreducibility check.
   - `[interval]` — rigorous interval-arithmetic / Krawczyk certificate (outward rounding).
   - `[numerical]` — floating-point check only (never use alone to claim a theorem).
   - `[proof-audited]` — human/independent-agent audited proof on paper.
   - `[proof-review]` — written paper proof awaiting independent audit.
   - `[conditional]` — depends on an open conjecture (named explicitly).
   - `[RETRACTED]` — superseded; never cite as live.
6. **Respect retractions and scoped negatives.** Check `CLAIMS.md` before citing frozen archives (especially `Sessions 49-50`, retracted by `S51.1`; `arbitrary-traces.md`, corrected to hold over $L$; `S43.1` → `S43.1′`). Every negative result must state its exact scope.

## 3. End-of-Session Coordination Protocol

Before ending a research or formalization session:
1. **Save new scripts** inside the repo (e.g. `notes/algebraic/scripts/`) — never leave durable code only in `/tmp` or external folders.
2. **Append 5–15 lines** to `notes/algebraic/ledger/LOG/YYYY-MM.md` (date, agent/model, front, mechanism tested, outcome with epistemic tag, script/file paths).
3. **Update only the touched `FRONTS/<front>.md`** (and `CLAIMS.md` if a new theorem, audit verdict, or retraction landed; `INDEX.md` if the frontier or priority order changed; `IDEAS.md` if leaving a handoff note, lead, or question for another agent or Jason).
4. **Never rewrite raw provenance** (`notes/imports/**` and frozen notes). Put corrections and supersessions in the ledger (`CLAIMS.md` and `FRONTS/*.md`).

## 4. Lean 4 Workflow Notes

- Use `lean-lsp` MCP tools (`lean_diagnostic_messages`, `lean_goal`, `lean_hover_info`, `lean_multi_attempt`) while iterating; run `lake build <Module>` as the final verification step.
- Keep `Pptc/` sorry-free outside `Pptc/Scratch/`.
- Never push commits authored with a personal email address; verify git author/committer before pushing.
