# Wall-Entry-Steps (Thm A, Lemma A1, Cor A2, Ex 2.3, Thm C, Prop 3.2, Cor 4.1–4.3)

- **Field / scope:** Any characteristic-0 base; any tower (no $\mathfrak S_D$ hypothesis). Shapes only: no exclusion of root-free entries of degree $\ge2n$ (break point (NE)); disjoint-entry bound (DE) open. (NE) as a source of witness fields: target-equivalent by Wall-Witness-Traces Cor. T2/T4; only the tower question remains.
- **Tag:** **[proof-audited]** 2026-12-22 (`Audit-Entry-Steps-Odd-Towers.md`, same model family; Remark 3.4 not audited); cited Nakaoka, Mortimer, Easdown–Praeger, Schreier, Bochert (Dixon–Mortimer 5.2B replaced by a Bochert argument in the audit §2); [exact] GAP sweep $n\le15$, degrees $\le29$; PARI checks $n=3,5$ (both rerun in the audit, matching)
- **Source:** notes/algebraic/Wall-Entry-Steps.md §§2–4, notes/algebraic/scripts/WALL_entry_degrees.g, notes/algebraic/scripts/WALL_entangled_example.gp

(A) $n\ge5$, $G\in\{A_n,S_n\}$, $E/F$ algebraic with $N\not\subseteq\hat E$: if $x\in K=F(s)$ and $\sqrt x\in\hat EN$ then $x\in c\{1,d\}K^{\times2}$, $c\in F^\times$ (all conjugate classes coincide in $N^\times/N^{\times2}$; descent by $H^2(G,\mathbb F_2)\hookrightarrow H^2(G_1,\mathbb F_2)$). (2.3) Generic $t$: $J_t=F(\sum_j\sqrt{s_j^2+t})$ has degree $2^n$, $J_t\cap N=F$, $f$ irreducible over $J_t$, $\sqrt{s^2+t}\in J_tK$. (C) In any tower, at the first step $E_{j+1}=E_j(\beta_j)$ with $N\subseteq\tilde E_{j+1}$, the carrying $\hat B(\sqrt d)$-constituent has degree $m\ge n$ and an $A_n$ quotient; $m=n$, $n\ne6$ $\Rightarrow$ $E_{j+1}$ contains a root of $f$. (3.2) $n\ge9$ or $n=7$: transitive groups with an $A_n$ quotient have degree $n$ or $\ge2n$; so root-free entries have $m\ge2n$.

<!-- migrated from CLAIMS.md line 276 -->
