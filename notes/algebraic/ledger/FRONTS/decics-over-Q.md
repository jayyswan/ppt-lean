# Front 3 · Decics (historical, paused)

> **Current status.** [AllDecics](../../../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
> [Lean] covers every signature through degree ten over $P$. This front
> records earlier methods. Its open cases and next steps predate that theorem.
> See [INDEX](../INDEX.md) for the distinct $M$ and $M_8$ questions.

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

**Scope:** Degree-10 algebraic numbers over $\mathbb{Q}$ (Scope (i)) and over $P$ (Scope (ii)).
- **Closed:** Imprimitive decics and primitive decics with $G \notin \{A_{10}, S_{10}\}$ close via towers of degree $\le 6$ steps (`notes/algebraic/H5.md`, group list from memory; needs verification if formalized).
- **Open over $\mathbb{Q}$:** Nonreal-root $A_{10}/S_{10}$ decics (target $V_3$) and totally real $A_{10}/S_{10}$ decics (target $W_K$ or Engine C). On 2026-12-17 a $W_K(\mathbb Q)$ point search put 14 individual $S_{10}$ fields with $\mathrm{rd}\le16$ in $P$ (`Decic-B5-search.md`). That is a per-field benchmark: the row is exactly as open as before.
- **Open over $P$:** All five cases with a real place (`S49.1`): **$A_{10}\ r \in \{2, 6, 10\}$** and **$S_{10}\ r \in \{4, 8\}$**. **Warning (`S51.1`):** All degree-$\ge 10$ closures in frozen `Sessions 49-50` are **RETRACTED** ($V_4$ feeds $x^{10} = \text{quintic}$, not quartic).

---

## 1. Decics over $\mathbb{Q}$ with a Nonreal Root: Target $V_3$ (`MI-1`)

- **Engine (`H5.md`, `S71.4`):** `power_law 10` $\times$ rational sextic `poly_graph`. Any $\mathbb{Q}$-point $u \notin \mathbb{Q}$ of the smooth $(2,3)$ Fano 6-fold of index 4
  $$V_3 = \{p_1 = p_2 = p_3 = 0\} \subset \mathbb{P}(K_0) \cong \mathbb{P}^8$$
  gives $\chi_u(y) = y^{10} + (\deg \le 6)$ over $\mathbb{Q}$; recovery has degree $\le 8$ (uses only `[Lean]` octic theorem, not degree 9!).
- **Worked $S_{10}$ example (`H5.md`, `SUMMARY.md` §2 `[exact]`):**
  $q = x^{10} - 10x^8 + 35x^6 - 50x^4 + 25x^2 - x - 3$ ($r = 8$, $s = 1$, $\mathrm{Gal} = S_{10}$) has explicit rational $\tau$ with $\chi_\tau = y^{10} - 6557y^6 + \dots + 9839$, so **every real root of this $S_{10}$ decic is in $P$** (found by LLL on trace-zero lattice + box search to $\pm 3$; searches succeeded for $s = 1, 3, 5$, failed up to height 4 at $s = 4$).
- **Local & geometric facts (`S72.1`–`S72.2` `[proof-review][exact]`):**
  - $V_3$ is smooth, has smooth real points iff $r \le 8$ ($s \ge 1$), and has $\mathbb{Q}_p$-points at every unramified $p \ge 11$ (Chevalley–Warning + Hensel). Bad primes $p \in \{2, 3, 5, 7\}$ and ramified primes remain open.
  - **Exact Witt index of $\operatorname{Tr}(u^2)$ on $K_0$ over $\mathbb{Q}$ (`S72.1`, `witt72.py`):** **exactly $s$ for $s \le 3$**, and **$3$ or $4$ for $s \in \{4, 5\}$** (equals 4 iff the residual ternary form is isotropic at every prime; both dense $S_{10}$ test fields with $s \ge 4$ have Witt index 3, anisotropic at $367$ and $17$!). Thus $\mathbb{Q}$-lines in $Q$ need $s \ge 2$, $\mathbb{Q}$-planes need $s \ge 3$, $\mathbb{Q}$-$\mathbb{P}^3$'s need $s \ge 4$ + local condition; Lorentzian $s = 1$ ($r = 8$) holds no $\mathbb{Q}$-line.
- **Ruled-out mechanisms on $V_3$ (`S71`–`S72`):**
  - **Field-independent transfer $X_A(\mathbb{Q}) \to V_3(\mathbb{Q})$:** Dead (`S71.4` `[exact]` — fails over the `S70.2` valued 3-field where $Z_{123}$ is one irreducible degree-6 closed point $p^6 + 88p^3 - 80$).
  - **Uniform Hilbert 3-planes ($\Lambda \subset Q$, cubic surface $S_\Lambda = \Lambda \cap \{p_3 = 0\}$):** Dead (`S72.3` `[numerical]`, `we6_72.py` — 4,000 $\mathbb{F}_p$ surfaces match full $W(E_6)$ monodromy, so Galois-stable skew line sets live on a thin cover of degree $\ge 216$ of $\mathrm{OG}(4,9)$, and Witt index 4 isn't even guaranteed).
  - **Secant / tangent / quadratic-point descents:** Equivalent to $V_3(\mathbb{Q}) \ne \varnothing$ (`S72.4`).
  - **Heath-Brown cubic forms linearly into $V_3$:** Inapplicable ($\dim \Lambda \le 3$; rational parametrisation of $Q$ turns $p_3$ into a sextic in 8 variables, `S72.4`).
  - **Circle method / Theorem H:** 9 variables vs ~30–37 needed (`Q2.md`).
  - **With $P$-dials instead of $\mathbb{Q}$-points:** Leaves **two** rational invariants $J_1, J_2$ of degrees 30 and 20 on the $P$-dense $V_3$ (`S72.5`, `X1` + `Z8`).

---

## 2. Totally Real Decics over $\mathbb{Q}$: Target $W_K$ and Engine C

- **Row B5 for decics (`S63.4`, `S73.2`):** Any $\mathbb{Q}$-point $u \notin \mathbb{Q}$ of the twisted $(1,3,5)$ Fano 6-fold of index 1 $W_K = \{\operatorname{Tr} u = \operatorname{Tr} u^3 = \operatorname{Tr} u^5 = 0\} \subset \mathbb{P}^9$ closes $K$ in one crossing with a $\mathbb{Q}$-quintic graph.
  - Same `S108` superrigidity / no-maximal-singularity obstruction as $V_K$ for fibrations of $W_K$ itself.
  - **Point search, 2026-12-17 (`notes/algebraic/Decic-B5-search.md`): per-field benchmark, not a route.** *Scope:* each hit closes one field and nothing else. The search cost grows like $\mathrm{disc}^4$ (heuristic count $\propto R/\sqrt{\mathrm{disc}}$ at radius $R$, and the work per unit $R$ grows), so it cannot reach a positive proportion of fields. No uniform statement follows from it, and the only uniform continuation is conditional (Colliot-Thélène) and degree-specific. Front paused (INDEX §3 note). *Data:* of the 18 totally real $S_{10}$ decics in LMFDB with $\mathrm{rd}\le16$, 14 have an exact point of $W_K(\mathbb Q)$, so they lie in $P$ `[exact]`; for `10.10.653113904957.1`, $\operatorname{Tr}u^2=64$ and $\chi_u=E(T^2)+T^3-4T$. 4 have no point up to the search bounds (cylinder radius 80) (not a negative; $p$-adic densities at 2, 3, 5, 7 look normal). The other 18 totally real decics with $\mathrm{rd}\le16$ are imprimitive, hence in $P$ by the octic theorem `[Lean]`. Method: Fincke–Pohst on the trace-zero lattice, cubic solved exactly along lines; $3\mid\operatorname{Tr}u^3$ and $5\mid\operatorname{Tr}u^5$ automatically. $A_{10}$ not reached (smallest LMFDB field has covolume $\approx114\times$ larger).
  - With $P$-dials: one rational invariant on $W_K$ (`S73.2`).
- **Engine C (`notes/algebraic/B2.md`, `B3.md`):** Affine image of a rational quintic graph $\times$ axis-aligned $P$-conic reduces totally real $A_{10}/S_{10}$ decics to **one $P$-line** in $Y_0 = \{p_1 = p_3 = 0, S_6 = 0\}$. The line family $T$ is a 3-fold of general type ($K_T = O(18)$, `B3.md`).

---

## 3. Decics over $P$ ($A_{10}\ r = 2, 6, 10$; $S_{10}\ r = 4, 8$)

Note that **$A_{10}\ r = 2$** is the very first open case of the minimal-signature frontier `(MS-2)` (`S91.1`) — at $r = 2$, $s = 4$, **every real-signature / Hermite obstruction is void**!

### 3.1 Ranked Gap-Free Decic Targets at $r = 2$ (`S93.3`)
1. **$H_A$ (Row EQ: egg $\times$ $\mathbb{Q}$-quintic, codim 2, `S73.3`–`S73.5`):** $X_A \cap H$, weighted degree 48, **real reach 10 with genuine eggs `[exact]`** (refuting the repo's earlier $\le 8$ cap). $P$-lines cut by $H$ have degree 48 with factors up to 40 `[exact mod p]`. Egg locus $E_K$ is general type ($K = O(10)$, degree 315, `S76.2`).
2. **$V_C$ (Row CQ: conic $\times$ $\mathbb{Q}$-quintic, codim 3, `S74.2`, `S83`–`S84`):** $\{p_1 = p_3 = 0, p_2^3 - 12p_2p_4 + 32p_6 = 0, 20p_7 = 7p_2p_5\}$, real reach 10 `[exact]`. $\mathbb{P}^3$-sections have degree 126 (max real reached: 86); plane-through-line sections have degree 42 (max real reached: 40/42, `S84`).
3. **Engine S $(5, 1)$ (codim 4, `S94`):** Target $Z_K = \{\zeta \in T_K : \operatorname{Tr} \zeta = \operatorname{Tr} \zeta^2 = \operatorname{Tr} \zeta^3 = 0\}$ (`[exact]`). **Closed for chains (`S94.2`–`S94.3`):** rotation preserves all 3 equations, Hermitian-isotropic lines are rotation orbits, and $\langle 1, \tau^*\rangle$ absorbs $\operatorname{Tr} \zeta = 0$ at **degree 36 irreducible** before exhausting the family.
4. **$V_5$ ($x^{10} = \text{quartic}$, codim 5, `S51.2`, `S93`):**
   - **Coupled isotropy kill (`S93.1`–`S93.2`, audited confirmed `S117.5`):** Every $P$-line in $V_4(K)$ is a split or unitary **Laurent line** (or trinomial line), so a decic field over $P$ has a $P$-line in $V_4$ **only if** $r = 2$ and $K$ is already in a 2-dial Laurent/trinomial subfamily of `T1`/`F2`! Thus the $V_4 \to V_5$ line chain is **dead**.
   - **Chain-stall (`S95.4`, audited gap-clarified `S119.7`):** $V_4$ is Calabi–Yau ($K = O(0)$), so power-sum chains along rational curves through points off the rational-curve locus $R(V_4)$ stall at $V_4$ (only rational curves of degree $\ge 2$ on $R(V_4)$ remain untested).
5. **Row Q10 (`x^{10} × P-affine Q-quintic`, `S73.1`):** Good locus $V_4$ + one rational invariant $J$ (`[exact]`), reach $r \le 6$ (one invariant short of $A_{10}\ r = 2, 6$ and $S_{10}\ r = 4$).

### 3.2 Structural Takeaway on Degree 10
- **Cut budget (`S77.3`):** No $P$-coefficient decic row passes the one-cut chain budget $K \le O(6)$.
- **Canonical-class census (`S94.4`, audited `S118.4`):** Degree 10 ($V_5, Y_K, V_C$) and degree 12 (Engine S $(6,1)$) are the **only** degrees where the one-step covering-gonality bound $\mathrm{cov.gon} \ge m+2$ fails to reach $n$ — yet every concrete chain attempt in degree 10 (`V_4` lines, Engine S $(5,1)$, `V_C` slices, `H_A` lines) still hit irreducible high-degree walls!
- **Note on sparse test fields (`S72.1`):** Never test $V_k$ on $x^{10} + x^3 - 2x + 1$ — it already sits in $V_6$! Use dense $S_{10}$ test fields (`pick72.py`).

---

## 4. Next Concrete Moves

- **Worked example (not a formalization target; formalization is parked):** The $S_{10}$ decic $q = x^{10} - 10x^8 + 35x^6 - 50x^4 + 25x^2 - x - 3$ (`H5.md`) is a degree-10 Galois-generic number in $P$ via `Pptc/Algebraic/AllOctics.lean` + `power_law 10` × rational sextic.
- **Over $\mathbb{Q}$:** Look for an auxiliary variety $Y \dashrightarrow V_A$ or $Y \dashrightarrow V_3$ carrying an RC fibration with cubic-type fibres (`S108` survivor), or test whether `V_3` has special ℚ-planes where the plane cubic discriminant is forced to vanish (`S71.5`).
- **Over $P$:** Rational curves of degree $\ge 2$ inside the rational-curve locus $R(V_4)$ (`S95.4`), or treat $A_{10}\ r = 2$ as the testbed for all-degree `(MS-2)` / unrestricted-trinomial ideas (`FRONTS/trinomial-and-PRC.md`).
