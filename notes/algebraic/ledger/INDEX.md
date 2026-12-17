# Algebraic World — Coordinated Research Ledger (`INDEX`)

**Last synthesized:** 2026-12-14  
**Sources unified:**
1. Repo notes `notes/algebraic/` (through 2026-12-11 `Nonic-five-cubic.md`) + Lean ground truth `Pptc/`
2. Authoritative Claude Real Algebraics project `notes/imports/RealAlgebraicsProject/` (Sessions 25–123, through 2026-12-11)
3. Codex research chain `notes/imports/codex-2026-12/` (8 sessions + 31 curated writeups, 2026-12-11 to 2026-12-13)
4. Collaborator notes on Row E for nonics, `notes/imports/collaborator-2026-12-14/` (2 PDFs), checked in `notes/algebraic/Collab-nonic-rowE.md`. **Their $M$ is our $P$.**

---

## 1. Where Things Stand (Executive Summary)

We track **three nested questions** — keep them strictly separate:
- **(Q1) $M = \mathbb{R}_{\mathrm{alg}}$?** (MathOverflow 518307: closure of $L = \mathbb{R} \cap \mathbb{Q}^{\mathrm{solv}}$ under real roots of $x^n + ax + b$).
- **(Q2) $M_8 = \mathbb{R}_{\mathrm{alg}}$?** ($M$ plus real roots of all degree-$\le 8$ polynomials over $M_8$).
- **(Q3) $P = \mathbb{R}_{\mathrm{alg}}$?** (Full PowerPoint toolkit of `Pptc/Defs.lean`: $M_8$ + Engine S/Chebyshev + $\mathbb{Q}$-graphs $\deg \le 6$ + $P$-quartic graphs + cubic Béziers + power curves + offsets + eggs/warps + arc length + $\exp/\log/\text{trig}$).

**Headline status:**
- **Lean-verified (`Pptc/`, sorry-free outside `Scratch/`):** All real algebraic numbers of degree $\le 8$ over $P$; all real algebraic numbers with solvable Galois closure ($L \subseteq P$); all rational nonics with a nonreal root; conditional Taylor/trinomial closure (`Pptc/Taylor/` T0–T3).
- **Paper-proved (audited or verified, not yet in Lean):**
  - Over $M$: every irreducible quintic with 1 or 3 real roots lies in $M$ (so every irreducible quintic over $M$ is totally real) `[proof-review]`; MO 214693 (one-round complex rational trinomials) is **answered negatively** via explicit degree-81 $\beta = (1+\alpha)^{1/3}$, $\alpha^{27}+2\alpha^9-1=0$ `[proof-review][exact]`; genus 2–5 curves over $M$ have dense $M$-points with one explicit genus-5 Humbert exception `[proof-review]`.
  - Over $P$: all nonics over $P$ with $\le 3$ real roots (`S48`, `[proof-audited][interval]`); **every totally real number field with root discriminant $|D_K|^{1/[K:\mathbb Q]} \le 14$** (all 1,229 fields, incl. all 6 primitive $S_9$ nonics) `[exact]`; the **LMFDB `9.9.11729467378561.1` (`9T33`) totally real $A_9$ benchmark** `[exact]`; an infinite linearly disjoint family of totally real $S_9$ nonics via **PH cubic offset × conic** provably outside Möbius-B5 `[exact][proof-review]`; explicit totally real $S_n$ numbers in every degree (Engine S `C1`) and arbitrary-depth $A_9$-wreath inverse trees `[exact]`.
- **Every unconditional route has converged on the same wall:**
  - *For $M$ / $M_8$ / $P$ in general:* Real closedness $\iff$ PRC $\iff$ `(MS-2)` $\iff$ `(MS-C)` $\iff$ `(MS-Sym)` $\iff$ `(RG_S)` for all nonabelian simple $S$ with $m(S) \ge 9$. No soft field invariant (local, archimedean, height, cohomological, real-root-count, composition-factor) can disprove it; no uniform/bounded-dial/bounded-degree construction can prove it. Progress requires either **acquiring an actual missing root via a genuinely unbounded/per-field construction**, or proving **non-density on a curve of genus $\ge 6$ and $P$-gonality $\ge 9$**.
  - *For totally real nonics over $\mathbb{Q}$ in $P$:* B5 local solubility + trivial Brauer obstruction are now **completely proved** for all degree-9 fields (including wild ramification at $2,3,5,7$: 6,302 Hensel certificates) `[exact][proof-review]`, so Colliot–Thélène implies all primitive totally real nonics lie in $P$ `[conditional]`, while unconditionally finding a global $\mathbb{Q}$-point on $V_A = \{p_1=p_3=p_5=0\} \subset \mathbb{P}(K \times \mathbb{Q})$ (e.g. for $q_3$) or drawing the smooth cubic $y = \sqrt{x^3+x^2+\epsilon}$ remains open.

---

## 2. Unified Status Table by Degree & Signature

| Degree | Case | Over $M$ (MO 518307) | Over $M_8$ | Over $P$ (Full Toolkit) |
| --- | --- | --- | --- | --- |
| $\le 4$ | all | Closed (`L`) | Closed (`L`) | **Done `[Lean]`** |
| 5 | $r \in \{1, 3\}$ | Closed `[proof-review]` | Closed | **Done `[Lean]`** |
| 5 | $r = 5$ ($A_5/S_5$) | **OPEN** (first open case for $M$) | Closed | **Done `[Lean]`** |
| $6$–$8$ | all | Open (nonsolvable) | Closed | **Done `[Lean]`** (`Octic/Main`, `TotallyReal/Main`) |
| any | solvable Galois | Closed (`L`) | Closed (`L`) | **Done `[Lean]`** (`Solvable/Main`) |
| 9 | $\mathbb{Q}$, nonreal root | Open | Open ($r=5,7$); $r \le 3$ via 4-trace? (needs engine) | **Done `[Lean]`** (`Nonic/Nonic`) |
| 9 | base field, $r \le 3$ | Open | 4-trace killed (`real-octics`), tail deg 4 | **Closed `[proof-audited][interval]`** (`S48`, $V_4 \to x^9=\text{quartic}$) |
| 9 | base field, $A_9\ r = 5$ | Open | Open | **OPEN** — forces totally real $\mathrm{PSp}_4(3)$ deg 27 (`Nonic-five-cubic`) |
| 9 | base field, $S_9\ r = 7$ | Open | Open | **OPEN** — $y^3=x^4$ codim-3 rows, M2, $D_K$ (no $P$-point source) |
| 9 | $\mathbb{Q}$, totally real $A_9/S_9$ | Open | Open | **OPEN** — 6 Voight $S_9$ + 1 $A_9$ + $\infty$ offset $S_9$ in $P$; B5 local+Br done (`CT` conditional) |
| 9 | $\mathbb{Q}/P$, totally real $\mathrm{PSL}(2,8)/\mathrm{P\Gamma L}(2,8)$ | Open | Open | **OPEN** — Claude Line P8: explicit $\mathbb{P}^1_\mathbb{Q}$ family (`S119`), $Z_{2/3}$ over $\mathbb{Q}(\sqrt{169971})$ (`S122`), line census negative (`S123`) |
| 10 | $\mathbb{Q}$, nonreal root, $A_{10}/S_{10}$ | Open | Open | **OPEN** — reduces to $V_3(\mathbb{Q}) \ne \varnothing$ (smooth $(2,3)$ Fano 6-fold); 1 worked $S_{10}$ example |
| 10 | $\mathbb{Q}$, totally real, $A_{10}/S_{10}$ | Open | Open | **OPEN** — reduces to $W_K(\mathbb{Q}) \ne \varnothing$ (B5) or 1 $P$-line in $Y_0$ (Engine C). **14 $S_{10}$ fields with $\mathrm{rd}\le16$ closed by explicit $W_K(\mathbb Q)$ points (2026-12-17, `Decic-B5-search.md`) `[exact]`**; 4 such fields and all $A_{10}$ open |
| 10 | over $P$, all 5 cases ($A_{10}\ r=2,6,10$; $S_{10}\ r=4,8$) | Open | Open | **OPEN** (S49–50 closures **RETRACTED** by `S51.1`) |
| $\ge 11$ | general | Open | Open | **OPEN** — conditional on Taylor / `(SR)` / `(SR′)` / PRC; explicit totally real $S_n$ exist (`C1`) |

---

## 3. Active Research Fronts (Drill-Down Index)

| Front | File | Latest State & Immediate Next Move |
| --- | --- | --- |
| **1. Totally Real Nonics** | [`FRONTS/totally-real-nonics.md`](FRONTS/totally-real-nonics.md) | 7 explicit benchmark fields in $P$ (6 Voight $S_9$ + 1 $A_9$); B5 local+Br proved; PH-offset infinite family outside Möbius-B5; Claude P8 at **Session 124 checkpoint** after negative line census (`S123`). P8 checkpoint (c) taken 2026-12-17: re-targeted to totally real decics, where row B5 closes 14 of the 18 $S_{10}$ fields with $\mathrm{rd}\le16$ (`Decic-B5-search.md`, front 3). Next: test actual degree of $\mathcal{D}(f_u)$ on $q_3$; **Row E (2026-12-15, collaborator):** rational points on all 11 Voight nonics `[exact]` and no local obstruction for any nonic `[proof-review]`, but no new fields and $q_3$ still null; `S122.3` independently proved (`Collab-nonic-rowE.md`). **D5 closed negatively 2026-12-16** (`D5.md` §9). The surface of good lines has no pencil of Plücker degree $\le 8$. Proof: Hodge uniqueness, then $A_9$/$\mathrm{PSL}(2,8)$ symmetry. Numerics: $\deg S \ge 13{,}946$, $S$ irreducible. Three new component types of $F_1(X)$. **P8 checkpoint (b) closed 2026-12-16** (`Cubic-type-rows.md`): no toolkit crossing is cubic-type (Lemma T + 373-row census). The 4/2 rational graph × $y^2=x^5$ would give exactly $\{p_1=p_3=0\}$ and close every nonic over $P$, but rational graphs are disallowed. **Row census 2 (2026-12-16, `Row-census-2.md`): negative.** It added offsets (PH, parabola, Bézier, ellipse), $\mathbb Q$-quintic and $\mathbb Q$-sextic graphs, 81 power curves, circle readouts and marked-point rows: 1,092 rows, and no new row with $\dim\ge6$ has low weight. With the gap lemma and the bound $\dim R\le r+p-6$, the $P$-linear-space mechanism is closed toolkit-wide. **P8 checkpoint (a) closed 2026-12-17 (`Q5-fano-scheme.md`): no structured route.** $\operatorname{Sing}Q_5$ is 280 block lines, which never descend; $F(Q_5)$ is a pure 6-dim lci with $\omega=\mathcal O(7)$; every cone of lines has degree 120. Only (c), re-targeting, is left. Smooth cubic $y=\sqrt{x^3+x^2+\epsilon}$ **closed 2026-12-14** as subsumed by `D3` §5 (`LeadC-smooth-cubic.md`: ellipse offsets match $E_\epsilon$ abstractly iff $\epsilon<0$; the embedding is D3's partner condition). |
| **2. Nonics over $P$ ($r=5,7$)** | [`FRONTS/nonics-over-P.md`](FRONTS/nonics-over-P.md) | $r \le 3$ audited confirmed (`S48`); $A_9\ r=5$ reduced to $\mathrm{PSp}_4(3)$ / 27 real lines on $S_{x,L}$ (`Nonic-five-cubic`) or singular-surface $(2,2,3,4)$ in $\mathbb{P}^6$. **2026-12-15 (`Nonic-five-twisted-cubic.md`):** line-first form, no rank-2 pencil member `[proof]`, and a new real-feasible twisted-cubic locus $Z'$ (cube-class normal form $gf_g'(g)\in F^\times K^{\times3}$), whose fibre is 2916 with orbits $\ge200$ `[numerical]`, so it is the same wall. **Eckardt divisor (2026-12-15, `Nonic-five-eckardt.md`):** an $F$-Eckardt point gives an $F$-line directly, but the Eckardt locus is an irreducible degree-150 surface in the spinor $\mathbb P^3$, with line monodromy $S_{150}$ `[numerical]` and good real points, so it is the same wall again. Only "coplanar four" is untested (not recommended). $S_9\ r=7$ has $y^3=x^4$ codim-3 rows with no $P$-point source. |
| **3. Decics ($\mathbb{Q}$ and $P$)** | [`FRONTS/decics-over-Q.md`](FRONTS/decics-over-Q.md) | Over $\mathbb{Q}$: **Totally real (2026-12-17, `Decic-B5-search.md`): 14 of the 18 $S_{10}$ fields in LMFDB with $\mathrm{rd}\le16$ are in $P$ via explicit $W_K(\mathbb Q)$ points `[exact]`; with the 18 imprimitive ones, 32 of the 36 totally real decics with $\mathrm{rd}\le16$. Next: local solubility of $W_K$ (decic `B5-Local`).** $V_3$ (nonreal, Witt index exact `S72.1`, $W(E_6)$ monodromy kills uniform Hilbert 3-planes `S72.3`) and $W_K$ (totally real, superrigidity/no maximal singularity on blow-ups `S108`). Over $P$: $V_4$ lines are all Laurent (`S93.2`), Engine S $(5,1)$ has no chain (`S94`). |
| **4. All-Degree: Trinomials, PRC & Auxiliaries** | [`FRONTS/trinomial-and-PRC.md`](FRONTS/trinomial-and-PRC.md) | **Highest-priority general direction (user decision, Codex turn [171]).** Equivalent forms `(MS-2)/(MS-C)/(MS-Sym)/P_k`; independent PRC field $U$ + sparse degrees (`sparse-degrees.md`); decisive curves $C_K$ (gonality $\ge 630$, $24217 \mid N(N-1)$); genus-5 Humbert exception; turn-[179]–[180] sparse auxiliaries $F(t,t^N)$ **recovered 2026-12-14** (`LeadA-sparse-auxiliaries.md`): $S_n$ lemma sound, relevance test **fails** (a root of $F(t,t^N)$ is a point of $\{F=0\}$). Lead F demoted 2026-12-14. **Lead B triaged 2026-12-15** (`LeadB-M8-benchmark.md`): every decisive step toward a totally real nonic in $M_8$ is a point on a curve of gonality $\ge 56{,}307$ (vs $\ge 6$ for quintics in $M$), so Lead B is the wall itself. **`sparse-degrees.md` §§2–5 audited 2026-12-15** (`Audit-sparse-degrees.md`): sound, three one-line repairs; sparse construction theorem now `[proof-audited]`. **Class-condition ideation 2026-12-15** (`Class-conditions-kummer.md`): Humbert square class = two-cover descent on $w^2=\pm f$; every admissible class comes from a degree-2 divisor (dP4 ambient, dense $L$-points), and over $M$ one point gives density (osculating degree-5 projection, numerical); the cube class of $A_9\ r=5$ has a general-type ambient. Same wall; no route. Next: audit `real-points.md` §§2–4. **Outreach and strategy 2026-12-15** (`notes/algebraic/Outreach-and-next-steps.md`): ideation sessions paused for single-deliverable tasks. Priorities: audit MO-214693, then answer that 11-year-old MO question; revise 518307 with the PRC form; new spin-off question ($F$ trinomial-closed with $F(i)$ PAC $\Rightarrow$ real closed? If yes, $\mathbb{Q}^{\mathrm{solv}}$ PAC $\Rightarrow M=\mathbb{R}_{\mathrm{alg}}$). **Spin-off triaged 2026-12-16** (`Triage-Fi-PAC.md`): same wall. The literature has no converse to "PRC $\Rightarrow K(i)$ PAC". $F(i)$ PAC gives only index 2. Pairs become points on genus $g$ at the price of $r=2$ roots in degree $\le g+1$ (`(MS-2)` again); Weil restrictions never dominate curves of genus $\ge 2$. Remaining: the trinomial-free expert question (Q-a) "$K\subset\mathbb{R}$, $K(i)$ PAC $\Rightarrow$ $K$ PRC?", whether to post it is Jason's call. |
| **5. Engines & PPT Primitives** | [`FRONTS/engines-and-ppt-primitives.md`](FRONTS/engines-and-ppt-primitives.md) | Authoritative toolkit rules (1)–(8), Facts 1–7 (`S102.1` $[-1,1]$ fix), T0–T7, Engine O, PH cubic offset; explicit **NOT-allowed** list (rational-function graphs, $P$-quintics, catenary, Serret curves, nodal eggs). |
| **6. Lean Ground Truth (formalization parked)** | [`FRONTS/lean-queue.md`](FRONTS/lean-queue.md) | Library sorry-free outside `Scratch/`. **Jason (2026-12-14): no new Lean formalization until there are real research results; do not propose or start any.** Reference list only: `a9` / `voight-nonics` concrete $A_9/S_9$ certificates (easiest!), `S48` ($r \le 3$ nonics over $P$), `C1` (Engine S all-degree $S_n$), `Nonic-five-cubic` ($\mathrm{PSp}_4(3)$), `Pptc/Taylor` T4–T6. |

---

## 4. High-Leverage Cross-Agent References

- **[`CLAIMS.md`](CLAIMS.md):** Unified theorem/alias table + **Retractions Registry** (read before quoting any frozen session!).
- **[`PLAYBOOK.md`](PLAYBOOK.md):** Pre-flight checklist, trace-form/Hermite filters, Singular/msolve/PARI/GAP recipes, Krawczyk certification, and numerical convergence traps.
- **[`IDEAS.md`](IDEAS.md):** Active cross-agent bulletin (Lead A closed 2026-12-14), audit queue (Claude item 17 = `S104.2` + Codex geometry audits), and open questions for Jason.
- **[`LOG/2026-12.md`](LOG/2026-12.md):** Append-only session log.
- **[`digests/`](digests/):** 8 detailed extraction cards covering all three historical silos (`01`–`08`).
