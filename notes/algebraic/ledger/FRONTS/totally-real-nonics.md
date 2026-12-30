# Front 1 · Totally real nonics (historical, paused)

> **Current status.** [AllDecics](../../../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
> [Lean] covers every signature through degree ten over $P$. This front
> records earlier methods. Its open cases and next steps predate that theorem.
> See [INDEX](../INDEX.md) for the distinct $M$ and $M_8$ questions.

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

**Scope:** Totally real degree-9 fields ($r = 9$, $s = 0$) over $\mathbb{Q}$ and over $P$. Imprimitive nonics (cubic subfield) and solvable primitive nonics are already closed ($L \subseteq P$, `[Lean]` in `Pptc/Algebraic/Solvable/RealRoots.lean`); nonics over $\mathbb{Q}$ with any nonreal root are closed (`[Lean]` in `Pptc/Algebraic/Nonic/NonrealRationalNonics.lean`). The remaining groups are $A_9, S_9, \mathrm{PSL}(2,8), \mathrm{P\Gamma L}(2,8)$ — equivalent over $P$ to `(\mathrm{RG}_{A_9})` and `(\mathrm{RG}_{\mathrm{PSL}(2,8)})` (`S82.4`).

**Field distinction:** Every positive benchmark below (`voight-nonics`, `a9`, `offset-nonics`, `Engine O`, `Engine S`) uses the **full PowerPoint toolkit $P$** (rational quintic graphs, cubic Béziers, PH cubic offsets, sine curves). **Zero** totally real $A_9$ or $S_9$ fields are yet known in $M_8$ alone.

---

## 1. Benchmark Test Fields

- **$q_3$ (dense totally real $S_9$):**
  $$q_3(X) = X^9 - 4X^8 - 148X^7 + 461X^6 + 6268X^5 - 13296X^4 - 81715X^3 + 88440X^2 + 151202X + 1$$
  (57-digit discriminant; non-degenerate for row E/B5, unlike $\prod(x-a_i)+c$ which is degenerate for all top-coefficient routes, `notes/algebraic/D0.md` §0.4). **Open in $P$.**
- **$\mathrm{PSL}(2,8)$ primary test polynomial (`Start here.md` §8, LMFDB `9.9.163...809.1`):**
  $$x^9 - 3x^8 - 12000x^7 - 295072x^6 + 27805575x^5 + 1157871573x^4 + 7683210630x^3 - 82305140040x^2 - 848281897593x - 1186350537195.$$
  **Open in $P$.**
- **Two $\mathrm{P\Gamma L}(2,8)$ test fields at $S = 2/3$ (`S119.5`, `S122.2` `[exact]`):** explicit rational members of the $\mathbb{P}^1_\mathbb{Q}$ family $\mu = R(S)$ (`notes/imports/RealAlgebraicsProject/scripts/cert122.gp`). **Open in $P$.**

---

## 2. Unconditional Positive Results (in Full $P$)

1. **Every totally real field with $|D_K|^{1/[K:\mathbb Q]} \le 14$ lies in $P$** `[exact][proof-review]` (`notes/imports/codex-2026-12/workspaces/2026-12-12_can/outputs/voight-nonics.md`, `check_voight.py`).
   - Voight's table contains 1,229 fields, all of degree $\le 9$: 11 nonics (5 cubic towers, 6 primitive $S_9$).
   - All 6 primitive $S_9$ nonics ($D_K \in \{9685993193, 11779563529, 16898785417, 18625670317, 18756753353, 20370652633\}$) have explicit **rational B5 witnesses** ($y = E(x)$ rational quintic graph × rational cubic Bézier $(t^2, a t^3 + b t)$), recovering all 54 conjugates. Their polynomial discriminants are pairwise coprime, giving 6 linearly disjoint $S_9$ splitting fields ($S_9^6$).
2. **Totally real $A_9$ benchmark solved in $P$** `[exact]` (`.../outputs/a9.md`, `check_a9.py`, `a9-drawings.txt`).
   - LMFDB `9.9.11729467378561.1` (Klüners–Malle `9T33`): $f(X) = X^9 - 16X^7 - 8X^6 + 69X^5 + 57X^4 - 61X^3 - 61X^2 - 8X + 1$, $\operatorname{disc} = (5^5\cdot 37\cdot 151\cdot 613)^2$.
   - Exact rational B5 identity: $(T-18)H(T) = E(T^2) - 11639538 T^3 + 4041291835 T$ (found after searching $1.98\times 10^9$ trace-zero directions). Linearly disjoint from the 6 Voight $S_9$ fields even over arbitrary solvable + degree-$\le 8$ towers `[proof-review]`.
3. **Infinite linearly disjoint $S_9$ family via PH cubic Bézier offset × conic (outside Möbius-B5)** `[exact][proof-review]` (`.../outputs/offset-nonics.md`, `check_offset.py`).
   - Offset of Pythagorean-hodograph cubic $(u^3 - 3u, 3u^2)$ gives rational degree-5 curve $x = t(s - 3r + 3c/z)$, $y = s + c/z$ ($s = t^2$, $z = s + r$) crossed with conic $x^2 + (Ay + B + rA)x + Q(y) = 0$.
   - Proved inverse over $P$: real existence suffices; parameters recovered by a **sextic + cubic** (exceptional pencil $4AE = 9C^2$: a **septic**).
   - Explicit full-rank totally real $S_9$ seed $f_*(t)$ ($r = 1, c = 10$), deforming to an infinite linearly disjoint $S_9$ family.
   - **Genuine separation from Möbius-B5:** for every monic rational nonic $\equiv f_* \pmod{31}$, no simultaneous fractional-linear transformation of the 9 roots plus any free 10th padding entry yields a rational B5 invariant ($\deg M = 78$, $\gcd(M, I^{31}-I) = 1$) `[exact]`. (Does not exclude higher-degree generator changes.)
4. **Engine O & Engine S families:**
   - **Engine O** (`S37`–`S40`, `scripts/EngineO.gp`) `[exact]`: rational 2-parameter family $G(x; U, a, b)$ on $\mathbb{P}(1,2,3)$ giving $S_{\mathrm{ord}}$ lines in $L_{135}$ and explicit totally real $S_9$ members over $\mathbb{Q}$ (`S38.3`), not a pullback of any trinomial (`S40.3`).
   - **Engine S / Theorem C1** (`notes/algebraic/C1.md`) `[proof-review][exact]`: totally real $S_n$ numbers in $P$ for every $n$ (e.g., $\cos\theta$ with $\cos n\theta = -\frac{1}{3}\cos\theta - \frac{1}{7}$).
   - **All-real iterated $A_9$-wreath inverse tree** (`inverse-trees.md`) `[exact]`: $f(X) = 16X^9 - 576X^7 + 6264X^5 - 20496X^3 + 16641X$, $t_f = 1036/229$, all $9^m$ roots real and in $P$ via rational quartic × $u^{-1/2}$; lies outside real octics + all trinomials of exponent $\le 17$.

---

## 3. Active Reductions & Conditional Results

### 3.1 Row B5 (`V_A = {p_1 = p_3 = p_5 = 0} ⊂ P(K × Q)`)
- **Reduction:** Any rational point $y = (u, -\operatorname{Tr} u) \in V_A(\mathbb{Q})$ with $u \notin \mathbb{Q}$ (i.e. $\operatorname{Tr}(u^3) = (\operatorname{Tr} u)^3$, $\operatorname{Tr}(u^5) = (\operatorname{Tr} u)^5$) gives $(T+\operatorname{Tr} u)\chi_u(T) = E(T^2) + aT^3 + bT$ over $\mathbb{Q}$, closing $K$ in one rational quintic graph × cubic Bézier crossing (`S63.3`, `nonic-b5.md` §1).
- **Local theorem (COMPLETELY CLOSED)** `[proof-review][exact]` (`nonic-b5.md` §§2–4, `check_b5_local.py`): For **every** degree-9 number field $K$ (no Galois or discriminant restriction; wild ramification included), $V_A$ has a smooth $\mathbb{Q}_v$-point at **every** place $v$ (all 9 partition types exhausted for $p = 2, 3, 5, 7$ via PARI `padicfields`, **6,302 exact Hensel certificates**; tame proof for $p \ge 11$).
- **Geometry & Conditional Closure** `[proof-review][conditional]` (`S65.3`, `nonic-b5.md` §6): $V_A$ is a normal, integral, klt Fano 6-fold of index 1 (hence rationally connected) with $\mathrm{Br}(X)/\mathrm{im}\,\mathrm{Br}(\mathbb{Q}) = 0$. Therefore **Colliot–Thélène's conjecture** for rationally connected varieties implies every primitive totally real nonic lies in $P$. *(Conditional — not an unconditional milestone; §6 klt/Brauer needs independent audit.)*
- **Obstructions to unconditional $V_A(\mathbb{Q})$:**
  - `S70.2–S70.3`: $V_A$ fails over a valued 3-field where Hooley's cubic $X_A$ has smooth points — **no field-independent transfer** $X_A(\mathbb{Q}) \to V_A(\mathbb{Q})$.
  - `S108.2–S108.4` `[exact mod p]`: No rationally connected fibration of $V_A$ itself via hyperplane pencils (Calabi–Yau fibres) or ordinary blow-ups of the 126 nodes / singular lines (no maximal singularity). General $(3,5)$ Fano 6-folds are birationally superrigid (Pukhlikov).
  - With $P$-dials instead of $\mathbb{Q}$-points, B5 leaves one degree-30 rational invariant $I = B_2^2/B_3^3$ on the $P$-dense CY 5-fold $L_{135}$ (`S62`); offsets do not free $I$ (`S71.1`).

### 3.2 Translated PH-Offset Determinant (`translated-offset.md`)
- **Local theorem** `[proof-review][exact]` (`check_translation.py`, `check_pole.py`): An explicit $888 \times 888$ integer determinant $\mathcal{D}(f)$ of **intrinsic weight 1638** (`(25200 - 12096)/8`) cuts out the translated offset+conic locus with a simple zero at $f_*$ transverse to the projective orbit $f_u$ (roots $t_i/(1-ut_i)$). On a neighbourhood of $f_*$, $\mathcal{D}(f) = 0$ gives **rational** recovery of all curve data.
- **Scalar reduction:** For any totally real nonic $K$, approximate $f_*$ in a rational basis; $\mathcal{D}(f_u) = 0$ has a unique nearby real root $u$. If $u \in P$, then $K \subset P$.
- **Obstruction:** Generic projective degree of $\mathcal{D}(f_u)$ in $u$ is **$\ge 2430$** (from single-root degree $d \ge 634$) `[exact]`, so it cannot be solved directly as an octic.

### 3.3 Nonic Levels & the Single Missing Primitive (`nonic-levels.md`)
- **Theorem** `[proof-review][exact]` (`check_nonic_levels.py`): Any totally real nonic $K$ has a generator $f$ with 8 distinct real solvable levels $r_1 < \dots < r_8$ (4 totally real, joint splitting group $S_9^8 \rtimes (C_2^4 \rtimes S_4)$, disjoint from $K$ if desired) all constructible in $P$ via two cubic Béziers.
- **Single missing primitive:** Crossing a cubic Bézier with $d y^2 = x^3 + x^2 + \epsilon$ ($d > 0$, arbitrarily small nonzero $\epsilon$ of either sign, all data in one totally real solvable octic $\mathbb{Q}(\epsilon)$ with conjugate $-4/27-\epsilon$) closes **every** totally real nonic. At $\epsilon = 0$ the curve is a legal Bézier $(m^2-1, m(m^2-1))$, but no limiting argument works and smooth cubics are not a primitive.

### 3.4 Claude Main Line P8: Totally Real $\mathrm{PSL}(2,8)$ / $\mathrm{P\Gamma L}(2,8)$ Nonics (`S116`–`S123`)
- **Milestones:** `M-P0` (one totally real exotic nonic over $\mathbb{Q}$ in $P$) → `M-P1` (test polynomial) → `M-P2` (all over $\mathbb{Q}$) → `M-P3` ($r=9$ over $P$). **None reached as of Session 123; Session 124 is the checkpoint.**
- **Constructed explicit rational family (`S117`–`S122`):**
  - Rigid 3-point $\mathrm{PSL}(2,8)$ carriers are dead: Macbeath $(2,3,7)$ rigid nonic has exactly 1 real root per real fibre (`S116.4` `[exact]`), and no 3-point $\mathrm{PSL}(2,8)$ family is totally real (`S90.1`, `S117.1`).
  - Allowing an outer order-3 complex-conjugate pair gives signature $(2^41, 3^21^3_{\mathrm{out}}, 2^41, 3^21^3_{\mathrm{out}})$: reduced Hurwitz curve $H' \cong \mathbb{P}^1_\mathbb{Q}$ with explicit degree-24 Belyi map $\mu = R(S)$ (`S119.2` `[exact]`), totally real on $S \in (0, S^*)$, $S^* \approx 0.8590658$, base conic $X^2 + 3Y^2 = 6/(1+\mu)$.
  - At $S = 2/3$: two explicit totally real $\mathrm{P\Gamma L}(2,8)$ nonics over $\mathbb{Q}$ (`S119.5` `[exact]`), with real normal form $Z_{2/3}: \ell' = X \tilde B(X)^2 / \tilde A(X)^2$ certified **exact** over $F = \mathbb{Q}(\sqrt{169971})$ (`S122.2` `[exact]`, correcting `S121.2`'s double-precision float slip).
- **Containment kills (`S120`–`S123`):**
  - Direct crossing $y = \tilde A/\tilde B$ vs $x = \lambda y^2$ (`S120.2`) **closed** by Jason (Dec 10): rational-function graphs of degree $> 1/1$ are not drawable.
  - Polynomial-curve pencils (`S120.4`), uniform containment in $D_K$ / fact 5 (`S121.4`), $Q_4$-lines (`S122.3`: forced imprimitive $\chi_z = g(x^3)$ by Cauchy–Schwarz; now `[proof-review]`, with an independent proof in `Collab-nonic-rowE.md` §4), and **all closing-row linear-space / cubic-type mechanisms** (`S123.2`–`S123.3` `[exact mod p]`: $\deg G3_{T_6} > 43$, $D_K$ weights $4,5$) are **closed**.
  - **Row census 2 (2026-12-16, `Row-census-2.md`):** the families the cubic-type census omitted (offsets, $\mathbb Q$-graphs, conic readouts, marked points) are negative too. With the gap lemma and $\dim R\le r+p-6$, the linear-space mechanism is closed for every one-readout toolkit crossing.
  - **Checkpoint (a), $F(Q_{5,K})$ (2026-12-17, `Q5-fano-scheme.md`): no structured route.**
    - $\operatorname{Sing}Q_5=\operatorname{Sing}Q_4$ is 280 block lines, transversal $A_1$ `[exact]`; none descends for primitive $K$ (Lemma 1).
    - $F$ has pure dimension 6: lci, $\omega_F=\mathcal O(7)$, $\deg F=46{,}625$ `[exact mod p]`+`[proof]`.
    - Every cone of lines has degree 120. $\mathrm{Sec}_4$ forces one double point on $Q_5+LQ_4$, also degree 120.
    - Only option (c) is left.
  - **Checkpoint (c), re-target (2026-12-17, `Decic-B5-search.md`): spent on a per-field decic benchmark.** Row B5 for decics gives explicit $W_K(\mathbb Q)$ points for 14 of the 18 totally real $S_{10}$ LMFDB fields with $\mathrm{rd}\le16$ `[exact]`. That closes those fields individually and nothing else: the cost grows like $\mathrm{disc}^4$, and there is no uniform consequence. PSL(2,8) and $A_9$ are untouched. **P8 and this front are paused (2026-12-17, INDEX §3 note).**
  - **What survives in Phase C2:** $P$-lines on $Q_{5,K}$ (6-dim family, $Q_4|_\ell$ real-rooted on ~92%) or 4-secant $P$-lines of $D_K$ (8-dim family, `S122.4`), or trying **B5 / PH-offset** on small-discriminant $\mathrm{PSL}(2,8)$ fields!

### 3.5 Simultaneous Squares (`two-squares.md` + `R1`–`R3`)
- Repo `Q3`/`R2` established $J_{\min}(9) = 7$ simultaneous squares via purely linear dials (general type, pencil genus 321 `Y1b`).
- Codex `two-squares.md` `[proof-review][exact]` improved this to **6 simultaneous squares** + 2 open rank tests (spending one real octic on the line parameter) and constructed **2 fixed positive-definite forms with dense simultaneous squares** over a degree-$\le 3$ field $B$ for **every** totally real nonic (via $q = r^2 - (t-1)f(t)$ elliptic curve + Kronecker density). **Gap: 4 forms missing** (a 3rd fixed form jumps to genus 5).

### 3.6 Other Classic Nonic Targets (Status Summary)
- **Row E (`D1E.md`, `Collab-nonic-rowE.md`):** Centred $25 p_3 p_7 = 21 p_5^2$ (degree 10 hypersurface, normal form $\sigma(t)E(t^2) + r(t)$). The height-2 box search on $q_3$ was null (195k directions), and so was the collaborator's search. **2026-12-15 (collaborator notes):**
  - rational Row E generators for all 11 Voight nonics `[exact]`: the first non-planted points, but no new fields;
  - no local obstruction for **any** nonic étale algebra `[proof-review]`, which closes `D1E` §6's kill test. This mostly follows from B5-Local already, since B5 points are the zeros with $c_1=c_2=0$;
  - infinitely many $S_9$ fields in $P$ with prescribed local completions `[proof-review]`.

  Still **open** (versality, global). Row E is general type, so B5 stays the preferred conditional route.
- **Surface $S$ of good lines in $L_{135}$ (`D5.md`, `Z8`, `B3`):** One $P$-line off pairing $\mathbb{P}^3$'s closes totally real nonics via T2 (septic cut $p_7$). `D5.md` found $\deg S \ge 1466$ `[numerical, 45 digits]` and corrected $K_S = 13H - 3R$ (`S` meets all 945 pairing components along curves $J'_\pi$, $\deg J'_\pi \ge 52$), reopening whether a pencil of degree $d \le 8$ with $R \cdot D \ge d(16-d)/3$ exists. **Closed negatively 2026-12-16 (`D5.md` §9):**
  - **Uniqueness `[proof]`.** Hodge index allows at most one fibration with fibre degree $\le 8$ once $\deg > 128$, because $D_1\cdot D_2 \le 128/h < 1$. So any such fibration is $S_9$-invariant.
  - **Fibres `[proof]`.** An $A_9$- or $\mathrm{PSL}(2,8)$-invariant curve of degree $\le 8$ cannot exist (Hurwitz, or span plus Castelnuovo). So no such pencil exists, with no $\mathrm{NS}(S)$ needed.
  - **Numerics.** $S$ is irreducible, with $\deg S \ge 13{,}946$ (clean monodromy).
  - **New components of $F_1(X)$ `[proof]`.** 12,960 $\zeta_7$-planes; a non-reduced Laurent component $\langle t, t^{-1}\rangle$ of degree $\ge 4222$; 36 three-dimensional cones through $e_i - e_j$.
  - **Gap.** Serrano on a possibly singular $S$.
  - **Open on this route.** F-curves of gonality $\le 8$ that are not in $|mH|$.
- **Degree-20 auxiliary (`independent-auxiliaries.md` §3):** For any totally real nonic $K$, an irreducible degree-20 $S_{20}$ polynomial with 2 real roots (explicit for $q_3$ in `q3-auxiliary20.txt` `[exact]`), either real root giving $K \subset P$ via $D_K$ (`Bézier × y = x^3`). **Gap:** obtaining either root of the degree-20 auxiliary.

---

## 4. Scoped Obstructions (Do Not Retry)

- **Uniform constructions on $M_{9,K}$ (`S87`–`S89`, audited `S113`–`S115`):** $\mathrm{cov.gon}(M_9) \ge 12$, $\pi_1^{\text{ét}}(\hat M_9) = 1$, uniform 1-param engines dead, uniform multi-param engines restate the problem over $k(M_9/S)$.
- **One-cut / linear-space chains:** Row G via lines ($\deg 180$ `D0-G`), Row D4 ($\deg \ge 36$), $Z_{EQ}$ ($\deg 144$), $Z_K$ ($\deg 108$), `S123` closing-row line census, $Q_4$-lines (`S122.3`), `Y1b` rank-one square pencil (genus 321), `S117.4` unstructured 71.8M $D_K$ search, `S105.3` 12.5M fact-7 search.
- **No direct 4-trace reduction inside $K$:** $p_2 > 0$ on totally real $K$ (Hermite). Passing to degree-18 quadratic extension kills 6 traces (`quartic-descent.md`), leaving $X^{11}\dots X^2$.

---

## 5. Next Concrete Tests

1. **P8 Session 124 checkpoint:** The cheap B5 search for M-P0 is **closed as infeasible** (2026-12-14, `notes/algebraic/LeadDF-triage.md` §2: the smallest totally real 9T27/9T32 fields have root disc $\ge 1.36\cdot10^4$; the expected search radius is about $5\cdot10^{13}$). Decide between $F(Q_{5,K})$, a moving-family B5 on the `S119` family, or pivoting P8 to all-degree methods. **Option (c) spent 2026-12-17** (`notes/algebraic/Decic-B5-search.md`) on a decic row-B5 point search: 14 individual $S_{10}$ fields with $\mathrm{rd}\le16$, a per-field benchmark with no uniform consequence. **Front paused; see `PLAN-wall.md`.** **Option (a), $F(Q_{5,K})$, closed 2026-12-17** (`notes/algebraic/Q5-fano-scheme.md`): no structured source of $P$-lines (singular lines don't descend, cones have degree 120, $F$ is lci with $\omega_F=\mathcal O(7)$). **Checkpoint option (b), a cubic-type row search, closed negatively 2026-12-16** (`notes/algebraic/Cubic-type-rows.md`):
   - Lemma T `[proof]`: relative translation moves $a_3$ in every cubic-parameter row;
   - census of 373 degree-9 power-curve, Bézier and quartic-graph rows `[exact mod p]`: every row with $\dim R \ge 6$ has $a_3$ free, and every row with a weight-3 generator has codimension $\ge 4$;
   - nearest miss: $y^2=x^5$ × rational graph $y=-A_4/B_2$ realises exactly $\{p_1=p_3=0\}$ in the chart $1/t$, which would close every nonic over $P$. It is blocked only by the Dec 10 rational-graph ruling.
2. ~~**Smooth cubic vs ellipse offset**~~ — **DONE 2026-12-14, subsumed by `D3.md` §5** (`notes/algebraic/LeadC-smooth-cubic.md`): $E_\epsilon$ is $F$-isomorphic to an ellipse offset iff $\epsilon<0$ ($j\ge1728$, both real forms occur; $\epsilon>0$ has $j<0$) `[exact]`, but the isomorphism does not carry $B$, so what is left is D3's partner condition: Bézier partner codim 3 vs 2 free $(T,d)$; affine ellipse-offset partner codim 1 `[count]`; no forcing mechanism. Original item: Test whether a drawable genus-1 curve (ellipse offset, parabola offset) can cross a cubic Bézier or conic with the exact degree-9 incidence of `nonic-levels.md` §5–§6 ($dy^2 = x^3 + x^2 + \epsilon$).
3. **Audit `nonic-b5.md` §6** (klt + Brauer) before citing the Colliot–Thélène conditional reduction externally.
