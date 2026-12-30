# Agent brief: finish the MO 214693 Lean disproof (autonomous run)

You are an autonomous agent. Your goal is to complete the plan in `pptc/Scratch/Mo214693-PLAN.md`: fill the three
remaining `sorry`s in the module chain `pptc/Scratch/Mo214693Skel/*.lean`, so that `Mo214693Skel.disproof` is sorry-free.
Read the plan first (`pptc/Scratch/Mo214693-PLAN.md`), then the blueprint
`pptc/Scratch/Mo214693-LOCALCLAIM-BLUEPRINT.md` (a complete written proof of the hardest lemma; unaudited, so treat doubts
as findings, not as blockers to hide). Read the log `pptc/Scratch/Mo214693-LOG.md` to see what is already done.

## The three lemmas (one per file; never edit two lemma files in the same step)

1. `pptc/Scratch/Mo214693Skel/FrobLift.lean` : `exists_frobLift`. Easiest. Do this FIRST. Template: the proved p = 2 file
   on the LTS Wiki (`proofs/mo-336218.lean`, theorem `Mo336218.padic_cyclotomic_frobenius`); fetch it with the browser or
   `curl` from https://wiki.lefttosolve.com if you need it, and keep a `-- Source:` credit line when you copy code.
2. `pptc/Scratch/Mo214693Skel/LocalClaim.lean` : `local_claim`. Hardest. Follow the blueprint lemma by lemma (LC0 to LC14),
   adding each as a separate lemma before `local_claim`, in a helper section of that file. Fill them in the blueprint's
   suggested order, one lemma at a time.
3. `pptc/Scratch/Mo214693Skel/VMoves.lean` : `V_moves_noncube_radical`. Needs a "supply lemma" (see the plan, section 3).
   Scope it first and write what you find in the log; if it needs more than about 80 KB of Lean, STOP on this lemma and
   report instead of continuing.

## Hard rules

- **Use the lean-lsp MCP tools for all Lean checking:** `lean_diagnostic_messages`, `lean_goal`, `lean_multi_attempt`,
  `lean_hover_info`, `lean_local_search`, `lean_loogle`, `lean_leansearch`, `lean_code_actions`. Pass file paths relative to
  the repository root, for example `pptc/Scratch/Mo214693Skel/FrobLift.lean`.
- **Do NOT run `lake env lean`, `lake build`, `lake_check` or any shell Lean command.** The imports of every module are
  already built. Editing a module never requires rebuilding anything for the lemma you are working on. The only allowed
  build is ONE narrow `lake build Mo214693Skel.<Module>` when the lean-lsp reports that an import's `.olean` is missing
  or stale; never build the whole library or `Pptc`. Never run two Lean processes at once. If memory is short, wait.
- Never change a theorem statement or a definition that other modules use. If a statement turns out false or too strong,
  stop and write exactly why in the log (that is a result, not a failure).
- Only `Mo214693Skel/*.lean` files, the log `pptc/Scratch/Mo214693-LOG.md`, and new `pptc/Scratch/Mo214693-*.md` notes may
  be edited. Do not touch `lakefile.toml`, other `pptc/` files, or the Pptc library.
- The final code must pass the lefttosolve linter: no double-quote character anywhere (comments included), no `attribute`,
  `notation`, `macro`, `syntax`, `elab`, `#`-commands, `native_decide`, `axiom`, `unsafe`, `partial`, `opaque`, no `Lean.*`
  imports. Check with `python -I pptc/Scratch/lts_lint.py --code <file>` (only `sorry` may be flagged during development).
- Lines are at most 100 characters. Import only what a file needs; the chain already imports `Mathlib`.
- Source files use CRLF; the editing tool and the guard plugin handle it. Do not write whole-file rewrites by slicing in
  the shell, use the edit tool.
- Do not commit, push, open PRs, take lease commands (`oma.sh`), post anywhere, or contact anything outside this machine.
- Do not kill python, uv, uvx, node or opencode processes (that removes the lean tools). Kill only a stuck lean/lake
  process you started.
- Wolfram MCP is available for exact checks; prefer it over Python for numeric or symbolic identities.

## Working method

- After every completed lemma, append ONE line to `pptc/Scratch/Mo214693-LOG.md` (date, lemma, status, file size in bytes of
  the touched module).
- Check the whole-file size budget in the plan (section 4). If the total of `Mo214693Skel/*.lean` exceeds 480 KB, golf
  before continuing, and say so in the log.
- Prefer many small lemmas over one huge proof; avoid long `simp` calls that time out.
- If a lemma is stuck after a serious attempt, write the exact obstruction in the log, move to the next independent
  lemma, and come back. Do not loop on the same failing tactic.
- When all three `sorry`s are gone: use `lean_verify` on `Mo214693Skel.disproof` (it needs the chain's `.olean`s, so do
  the single narrow `lake build` per changed module in import order, one at a time) and check that only `propext`,
  `Classical.choice`, `Quot.sound` appear. Then write `pptc/Scratch/Mo214693-FLATTEN-NOTES.md` describing how to flatten
  into one file (do not submit anything). Then stop and wait.

## Stop conditions (stop and write a clear final message, do not improvise)

- A lemma statement is false, or the blueprint has a gap you cannot repair: report the exact gap.
- `V_moves_noncube_radical` scoped above 80 KB.
- Anything that would require editing a frozen statement, pushing, or publishing.
