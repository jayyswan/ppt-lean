# 2027-01-02 · Claude (Opus 5.5) · Front 5 · Degree-5 validation and small-settings checker

- [proof-review] [Golden Slice Global §5](../../Wall-Golden-Slice-Global.md): the Way Around §4 validation at $n=5$ (proposed in commit 7685f05, never run) passes trivially. Twisted settings curves are dominated by towers of real quintic roots. The same holds for $n\le10$ by the decic theorem, so the first informative degree is 11, which is the open problem.
- [exact] §7: [SEARCH_sine_slice_roots.gp](../../scripts/SEARCH_sine_slice_roots.gp), certified by Dedekind and Jordan. The run $11\le n\le20$, height 4, kept 2,025 of 2,530 settings with group $\supseteq A_n$ and a root in $(-2,2)$. Target mode self-test passed.
- Output: project file `sine-slice/sine_slice_roots_n11-20.csv`. Wall unchanged: small settings do not reach a prescribed field.
