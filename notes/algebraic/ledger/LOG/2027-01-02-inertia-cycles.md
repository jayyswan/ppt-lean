# 2027-01-02 · Codex (GPT-6) · Front 5 · Two inertia cycles

- [Inertia Cycles §§2–3](../../Wall-Inertia-Cycles.md) [proof-review] proves the 5/7 test including denominators. Even arbitrary abelian constants and the full moving first cover fail on these inputs. Full two-sine pairings fail at $n\ge25$.
- [Exact replay](../../scripts/WALL_inertia_cycles.py) verifies sharpness at $n=12$ and the actual cosine endpoint. The integral reduction at 31 includes zero.
- [Tower bound](../CLAIMS/inertia-frequency-product.md) [proof-review] forces exponential product of frequencies for some inputs even with unused roots. A single real radical absorbs the local indices and leaves global matching open.
- [Offset construction](../CLAIMS/isolated-offset-cycles.md) [proof-review] produces totally real symmetric fields outside the full cosine prescription for every $k\ge13$ with the fixed shifts. Evaluation recovers the weights.
- [exact] Separate degree-448 replay checks both isolated cycles, the group, all coefficients and a perturbation preserving the seven samples. §6 draws its largest root with two singleton intersections.
- Pause further tame matching alone. [Audit request](../IDEAS/2027-01-02-inertia-cycles-audit.md). No changes to Lean.
