# Independent Audit Queue (High-Value Unaudited Claims)

Prioritized across both Claude and Codex proofs:

| Priority | Source & Claim | What Must Be Checked | Scripts / Files |
| --- | --- | --- | --- |
| **1** | **Codex `nonic-b5.md` §6** (klt + trivial Brauer on $V_A$) | Inversion of adjunction across all 4 singularity cases + quasi-projective Lefschetz Brauer vanishing (sole link from unconditional local theorem to Colliot–Thélène) | `notes/imports/codex-2026-12/workspaces/2026-12-12_can/outputs/nonic-b5.md` |
| ~~**2**~~ | ~~**Codex `sparse-degrees.md` §§2–5**~~ **Done 2026-12-15:** holds, no gap affecting a statement; 3 one-line repairs (`notes/algebraic/Audit-sparse-degrees.md`). Still unaudited: source §6 (U closed under cyclic steps, $U \cap \mathbb{Q}^{\mathrm{tr}}$, trace formula) | Hilbert square real-component connectivity, $C^1$ support interpolation, Sylow index-lowering quotient, Weil restriction over Euclidean $B$, cyclic pair-twist Kummer points | `.../outputs/sparse-degrees.md`, `notes/algebraic/scripts/audit_sparse_degrees.wl` |
| **3** | **Claude item 17: `S104.2`** (gonality $\ge 14$ on $X_{\mathrm{P\Gamma L}(2,8)}$ along fact-7 pencil) | Admissible-cover limit $a \to 0$, Baker specialization, $\mathrm{tw} \le \mathrm{dgon}$, closedness of $\{\mathrm{gon} \le 13\}$ | `notes/imports/RealAlgebraicsProject/scripts/{deg104.g,cert104.py}` |
| **4** | **Codex `real-points.md` §§2–4** (genus 2–5 density, Humbert exception, 34 quadrics) | Plane quintic density, four-node adjugate argument for 5 conjugate real lines, degree-7 residual line, repeated-root projector | `.../outputs/real-points.md` |
| **5** | **Codex S04–S07 local wild-inertia & $Q_8$ proofs** (`trinomial-ramification`, `trinomial-rounds`, `five-prime-obstruction`) | Three valuation cases, breakpoint inequalities, cancellation giving exponent $\mid p$, mod-9 Kummer injectivity, $n=r=25$ quaternion $Q_8$ proof | `notes/imports/codex-2026-12/workspaces/2026-12-12_{cont,con-2}/outputs/` |
| **6** | **Codex `translated-offset.md` §4 & §6** (weight 1638, projective degree $\ge 2430$) | $(25200 - 12096)/8 = 1638$ infinity-block length mod 31 + pole order $d \ge 634$ | `.../outputs/{translated-offset.md,check_translation.py,check_pole.py}` |
| **7** | **Codex `quartic-descent.md` §1 & `real-octics.md` §§1–3** | Complex approximation lemma, isotropic 3-space & real ellipse deformation, tangent deformation for $\{1,P,Y,P^2,PY,Y^2\}$ | `.../outputs/{quartic-descent.md,real-octics.md}` |
| **8** | **Claude items 18–35** (`S106`–`S123`, incl. `S108` superrigidity, `S109` trinomial incidence, `S116` Macbeath rigid nonic, `S119` $R(S)$, `S122` $Z_{2/3}$ & $Q_4$-lines, `S123` line census) | See full checklists in `notes/imports/RealAlgebraicsProject/claude/Claims ledger.md` | `notes/imports/RealAlgebraicsProject/scripts/` |

<!-- migrated from IDEAS.md line 502 -->
