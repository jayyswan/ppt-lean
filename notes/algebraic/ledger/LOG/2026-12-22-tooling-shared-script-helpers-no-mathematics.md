# 2026-12-22 · Claude Code · Tooling: shared script helpers (no mathematics)

- Requested by Jason: find duplicated code in notes/algebraic/scripts and build shared tooling. Not wall work; no claim changes.
- New notes/algebraic/scripts/pptlib (linalg F_p/Q/F_2, galois: Frobenius S_n certificate, primes, Sturm, rational reconstruction; perms; numeric; outputs) with tests `python3 -m pytest pptlib` checked against python-flint and sympy. Conventions and what is deliberately not shared (path trackers, F1_core.galois_certificate): pptlib/README.md.
- 29 scripts now call pptlib instead of private copies. D3P_degen/D3P_real and six D5 scripts no longer exec text-spliced source of other scripts; they import it. Paths are script-relative, so `py -I` works from any directory.
- D3P_monodromy (fresh runs), N5E_count/chart/finish/monodromy2/rebase, N5TC_count and F1_bring_run refuse to overwrite committed results without `--force` (a default D3P_monodromy run had replaced the 714 saved solutions with 168 in a scratch copy).
- [exact] check of the refactor: 41 before/after runs of the touched scripts with fixed arguments give identical output (CT_row_census2 differs only in an elapsed-time line); N5E .npy outputs bit-identical.
- Found, not fixed: tb_cplx_test.py is stale (Sys.F now takes 7 unknowns and the stored test point no longer satisfies the point equations). Merged to main.

<!-- migrated from LOG/2026-12.md line 888 -->
