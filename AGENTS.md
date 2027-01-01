# AGENTS.md — Coordinated Research Contract (`pptc`)

This repository is the **single shared workspace** for all agents (OpenCode, Codex, Claude Code) working on PowerPoint-constructible numbers (`Pptc/` in Lean 4 and mathematical research in `notes/`). Do not create siloed working directories outside this repository for research notes or scripts.

## 1. Where to Start (Algebraic World)

**Default for “continue algebraic research” and similar requests.** Work on $P_{\rm Alg}=\mathbb R_{\rm alg}$ using the **full PowerPoint toolkit $P$**, including for auxiliary steps. Start with the [current assignment](notes/algebraic/ledger/INDEX/10-assignment.md) in the [index](notes/algebraic/ledger/INDEX.md). The user's explicit choice of a different task takes precedence.

1. Read the index first and follow the assignment's source links. Before choosing a mechanism, state the missing construction in $P$ and how success would acquire the prescribed root or settle an obstruction to that construction.
2. For wall research, read [PLAN-wall §0](notes/algebraic/PLAN-wall.md) and §5 below. Use the plan for methodology and the wall map. Dated “next session” blocks, the latest log entry and the audit queue do not set priorities.
3. For the default assignment check [Front 5](notes/algebraic/ledger/FRONTS/engines-and-ppt-primitives.md) and [Defs](Pptc/Defs.lean) for available operations. Consult [Front 4](notes/algebraic/ledger/FRONTS/trinomial-and-PRC.md) by topic for supporting results. For the separate degree track start at [Beyond octics](notes/beyond-octics/README.md).
4. Fronts 1–3 are paused historical references (§5.6). The formalization queue in Front 6 is parked. Use [the Lean module index](Pptc/INDEX.md) to locate actual declarations.

Consult on demand:
- `notes/algebraic/ledger/CLAIMS/` — authoritative theorem registry, one file per claim, with **retractions** in `CLAIMS/retractions/` (check before citing any older archive!). `CLAIMS.md` holds the alias table.
- `notes/algebraic/ledger/PLAYBOOK.md` — mathematical filters, CAS recipes (Singular/msolve/PARI/GAP), Krawczyk certification, and numerical traps.
- `notes/algebraic/ledger/IDEAS/` — cross-agent scratchpad, audit queue, and open questions for Jason, one file each.
- `notes/algebraic/scripts/ledger.py` — lists, searches and joins the one-file-per-entry directories (§3.2).
- `notes/algebraic/ledger/digests/` — detailed per-source extraction cards; raw provenance stays immutable under `notes/algebraic/`, `notes/imports/RealAlgebraicsProject/`, and `notes/imports/codex-2026-12/`.

## 2. Core Research Rules

1. **Always distinguish the five fields:**
   - $L = \mathbb{R} \cap \mathbb{Q}^{\mathrm{solv}}$ (real solvable numbers; Lean-proved $\subseteq P_{\mathrm{Alg}}$).
   - $M$ = closure of $L$ under real roots of trinomials $x^n + ax + b$ (MathOverflow 518307).
   - $M_8$ = closure of $L$ under real trinomial roots and real roots of polynomials of degree $\le 8$.
   - $P$ = the set of all PowerPoint-constructible reals, i.e. all $x$ with `PConstructible x` in `Pptc/Defs.lean` (contains transcendentals such as $\pi$; a field).
   - $P_{\mathrm{Alg}} = P \cap \overline{\mathbb{Q}}$ = the algebraic numbers in $P$.
   Never cite a full-toolkit ($P_{\mathrm{Alg}}$) construction as solving $M$ or $M_8$, and never assume a primitive is drawable without checking `FRONTS/engines-and-ppt-primitives.md` and `Pptc/Defs.lean`.

   **Notation change (2026-12-22, at the user's direction).** Before this date the repo wrote $P$ for what is now $P_{\mathrm{Alg}}$, and $P_{\mathrm{all}}$ (or $P_{\rm all}$) for what is now $P$. Read every note, ledger line and archive dated before 2026-12-22 with the old names; new writing uses the new names. Frozen notes are not rewritten (§3.4). Lean is unaffected: a closure theorem with `PConstructible` hypotheses on the coefficients is a statement over the new $P$ (e.g. `root_Pconstructible_deg8_coeffs`: real roots of polynomials of degree $\le 8$ over $P$ lie in $P$).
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
6. **Respect retractions and scoped negatives.** Check `CLAIMS/` and `CLAIMS/retractions/` before citing frozen archives (especially `Sessions 49-50`, retracted by `S51.1`; `arbitrary-traces.md`, corrected to hold over $L$; `S43.1` → `S43.1′`). Every negative result must state its exact scope.

## 3. End-of-Session Coordination Protocol

Before ending a research or formalization session:
1. **Save new scripts** inside the repo (e.g. `notes/algebraic/scripts/`) — never leave durable code only in `/tmp` or external folders.
2. **Write a log entry of 5–15 lines** as a new file `notes/algebraic/ledger/LOG/YYYY-MM-DD-slug.md` (date, agent/model, front, mechanism tested, outcome with epistemic tag, script/file paths).
3. **Update only affected entries.** Keep the mathematical status and precise break point in the relevant `FRONTS/<front>.md`; for Front 4 add a dated file to `FRONTS/trinomial-and-PRC/`. Record new theorems, audit verdicts and retractions in `CLAIMS/` first. Use `IDEAS/` for unresolved leads, audit requests and questions. Update the matching topic file in `INDEX/` when the frontier, blocker or priority changes.
4. **Never rewrite raw provenance** (`notes/imports/**` and frozen notes). Put corrections and supersessions in the ledger (`CLAIMS/` and `FRONTS/`).

### 3.1. Ledger maintenance

- **Keep the index short.** Aim for under 10 KB in UTF-8 across `INDEX/`. Replace obsolete entries in place. Keep the current result, its scope and tag, the next unresolved step and a link to the evidence. Put proofs in research notes and chronological session summaries only in `LOG/`. Link to the index from other documents instead of maintaining parallel priority lists.
- **Mark changes of status.** Label a direction **completed**, **paused**, **abandoned** or **superseded** where it was proposed in the live ledger. Give the reason and link to the result or replacement. Remove stale tasks from the active list. Reserve `[RETRACTED]` for withdrawn claims. Distinguish abandoning a strategy from proving it impossible.
- **Check consistency before finishing.** Compare affected index, front and claim entries against each other and the cited sources. For Lean claims inspect the declaration and its hypotheses in `Pptc/`, including coefficient field, degree and signature. Check primitives against `Pptc/Defs.lean`. Resolve discrepancies or flag the exact uncertainty and withhold the stronger claim. Check changed links and the index size.
- **Limit unaudited dependencies.** Identify the `[proof-review]` steps a proposed result relies on. Prioritize independent audit of the earliest step whose failure would invalidate the chain before extending it further. Record the specific lemma and risk in `IDEAS/` while pending. Keep downstream claims visibly qualified until those dependencies are checked.
- **Review direction periodically.** When choosing a new priority or returning to the same blocker, compare recent log entries with the last substantive result. State what was decided, what became strictly easier and what still blocks the goal. If several sessions only restate the same gap, pause that approach and choose a different mechanism or audit. Record the decision in the log and update the current priority in the index.

### 3.2. One file per entry (2027-01-01, at the user's direction)

Separate branches used to conflict because each one added text at the same place in the same files. Every entry now has its own file under `notes/algebraic/ledger/`:

| What | New file | Title and content |
| --- | --- | --- |
| Session log | `LOG/YYYY-MM-DD-slug.md` | `# date · agent (model) · front · topic`, then 5–15 lines |
| Claim | `CLAIMS/slug.md`, named after its label | Field / scope, tag and source as a list, then the precise statement |
| Retraction or correction | `CLAIMS/retractions/YYYY-MM-DD-slug.md` | What is withdrawn, what replaces it, exact impact |
| Lead, idea or audit request | `IDEAS/YYYY-MM-DD-slug.md` | Front, note, what to check |
| Question for Jason | `IDEAS/questions/slug.md` | The question, later its answer |
| Front 4 result | `FRONTS/trinomial-and-PRC/YYYY-MM-DD-slug.md` | Mathematical status and break point |
| Current status and priorities | edit the topic file in `INDEX/` | See [INDEX](notes/algebraic/ledger/INDEX.md) |

- **Never add entries to the pages** `INDEX.md`, `CLAIMS.md`, `IDEAS.md`, `LOG/YYYY-MM.md` or §4 of `FRONTS/trinomial-and-PRC.md`. They only point to the directories. Do not keep a hand-written list of entries anywhere.
- **Name files** with lower-case words joined by hyphens, specific enough that two branches will not choose the same name.
- **Change an entry in its own file.** When a claim's tag changes or an idea is settled, edit that file. Log entries stay as written.
- **Read** with `py notes/algebraic/scripts/ledger.py list claims offset` (titles of the entries that contain a word), `show log 2027-01` (entries joined), or `grep -ril` on the directory. `build` writes combined views to `ledger/_combined/`, which git ignores. Never commit them.
- **Check** with `py notes/algebraic/scripts/ledger.py check` before finishing. It tests names, links, stray entries and the index size.
- **A branch from before this change** that still edits an old page: keep the pointer page when merging, and move the branch's own additions into new files.

## 4. Lean 4 Workflow Notes

- Use `lean-lsp` MCP tools (`lean_diagnostic_messages`, `lean_goal`, `lean_hover_info`, `lean_multi_attempt`) while iterating; run `lake build <Module>` as the final verification step.
- `Pptc/INDEX.md` lists every module with its headline result. After adding or renaming one, run `py notes/refactor/make_index.py`, and add a module that nothing imports to `Pptc.lean`.
- Keep `Pptc/` sorry-free. Experiments go in `Scratch/`, at the package root; check one with `lake env lean Scratch/Foo.lean`.
- Never push commits authored with a personal email address; verify git author/committer before pushing.

## 5. Wall Discipline (Relevance Gate) — added 2026-12-17 at the user's direction

**Scope (2026-12-22, user):** this section governs wall research only. Separate research tracks that the user has opened are not subject to it; they are listed in `notes/algebraic/ledger/INDEX/70-separate-tracks.md`. Current: `notes/beyond-octics/` (polynomials of degree $\ge 9$ over $P$).

The default **main wall** asks whether $P_{\mathrm{Alg}}$ is real closed, equivalently PRC ([Front 4 §1](notes/algebraic/ledger/FRONTS/trinomial-and-PRC.md)). $M$ and $M_8$ are separate, more restrictive questions. Trinomials are valid operations in $P$. Pursue a trinomial subproblem in a default session only when you can identify the specific missing step it would supply in the active full-toolkit construction. Extending a known $P$ reduction to $M$ or $M_8$ alone does not meet this test. If a method stalls, keep the full toolkit available when choosing the next method.

1. **Relevance gate.** Before any computation, write down (i) the *uniform* statement it bears on, meaning one about all fields, all curves or all degrees, or a theorem about a class of constructions, and (ii) what happens to that statement's status under each outcome. If no outcome changes a node on the wall map (`PLAN-wall.md` §3), do not run it. For the purposes in rule 2(a)–(c), the statement may instead be the heuristic, proof chain or family named there.
2. **Per-instance work is a tool, not a result.** One more field, degree or row, or one more conditional reduction for one degree, is not progress, and benchmarks, censuses and "the next field / degree" stay banned. Per-instance computations are allowed (refined 2026-12-22 at the user's direction):
   - as a counterexample search for a stated uniform claim, or as a check of a step in a written proof;
   - **(a) heuristic test:** to test a heuristic ("heuristically finite", "negative expected dimension", ...) that a recorded break point or route decision rests on. An untested heuristic is not a closure;
   - **(b) end-to-end validation:** to run one example through a chain of [proof-review] steps (e.g. Elliptic Shifts → Nearby Poles → drawing) to catch errors that step-by-step audits miss. The value is the check of the chain, not the instance;
   - **(c) exploratory data:** on a family, where a pattern would point to a uniform structure (e.g. unexpected small Galois groups in specializations).

   For (a)–(c), before running: name the heuristic, chain or family; state what each outcome would change; set a time box (default one hour of compute). Report the result as evidence about that heuristic, chain or family, never as progress on the instance.
3. **Write first.** A session's main output is a written argument (an attempted proof with its exact break point, a no-go theorem with scope, or a settled node). Computation probes the break point; it does not replace the argument.
4. **Check the scope of a meta-wall before calling a route dead** (`PLAN-wall.md` §2.1). Most closures hold only for single steps, bounded data, or constructions uniform over moduli.
5. **Drift stop.** If the next step after an attempt is "the next field / degree / bigger search", stop and record what the attempt showed about the uniform claim.
6. Degree-specific fronts (`totally-real-nonics`, `nonics-over-P`, `decics-over-Q`) are **paused** as of 2026-12-17. Reopen one only when a uniform claim on the wall map needs it as a test.
7. **Reformulation stop** (added 2026-12-19, `notes/algebraic/Wall-Review-2026-12-19.md`). An equivalent restatement of a known break point, or a new exclusion conditional on "RD unbounded", is not a session result. A session at a break point must end with a written attempt whose break is at a strictly smaller point, or with a decided unconditional statement weaker than the wall (`PLAN-wall.md` §0.1).
8. **Exception-shaving stop** (added 2026-12-22, `notes/algebraic/Wall-Review-2026-12-22.md` R-a). A smaller break point counts under rule 7 only if a complete proof at that point would settle a node of the wall map or a uniform statement about towers. Shrinking the exceptional set of a one-step (single-engine, single-step) no-go does not count; such work is allowed only as a labelled repair of an existing claim.
