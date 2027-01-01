# 2026-12-22 · Claude Code · Front 4, Governing Field §4.4 break point (PLAN-wall §4)

- Relevance gate: uniform statement = some family over a genus-$\le1$ base makes the GF classes vanish (the only door left for density methods on (CV$_K$)). Mechanism: Hodge index on the double cover in which the helper curve must split. Pre-registered failure for a second test (cup-product invariant): it vanishes on constant-generator families.
- [proof-review] notes/algebraic/Wall-Helper-Nodes.md §2, Lemma 1: helper curve is a member of the pencil $\{a-u^{2k}=c\}$; $\Gamma'\equiv k\infty_-+2kmF$, $\Gamma'^2=2k^2(2m-f)$; $k$ branches with contact $2e$ at each base point.
- [proof-review] §3, Prop. 2: $g(\tilde\Gamma')=1+k(\gamma-1)+km(n+p+k-3)-\delta_{\rm nb}$; node-free families dense.
- [proof-review] §4, Theorems H/H′: one difference class vanishing ⇒ $\delta_{\rm nb}\ge\frac12k^2m$; (T2) or (T1) ⇒ $\delta_{\rm nb}\ge(1-2^{1-2g})k^2m$. Cor. H1 (node-free families fail; reproves GF Lemma 1), Cor. H2 (dim $\ge2$ families need non-normal helper variety). Cup-product invariant void, as pre-registered.
- [exact] notes/algebraic/scripts/WALL_helper_nodes.py (python-flint 0.9, <1 s): base-point intersection numbers $4k^2e$ and $4k^2e+2k^2f$; six random families $(n,k,f,m)$ with $n=9$–$12$: $\deg\Delta=6k(k-1)m$, simple part $2km(n+p+k-3)$, square part $=\prod_j(a+2R_*(j))^2$, $G$ irreducible; (T2) failure certificates mod $q\le107$. One generator bug (two equal $s_i$) found and fixed before the final run. All passed.
- Heuristic (labelled): the required nodal stratum has expected dimension $\lesssim n-(k^2-n-2)m<0$ in every degree.
- Outcome: break point moved to a non-transverse nodal stratum. Recommendation: no numerical search; density route to (CV) closed in practice unless a structural node mechanism is named. Wall status unchanged; no root acquired. Updated front 4, CLAIMS, INDEX, IDEAS, PLAN-wall. Pushed directly to main.

<!-- migrated from LOG/2026-12.md line 768 -->
