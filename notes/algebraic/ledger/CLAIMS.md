# Claims, Aliases & Retractions Registry

**Check this file before citing any frozen session archive or older note.**  
When a claim is audited, superseded, or retracted, record it here **first**, then update the affected `FRONTS/*.md` file.

---

## 1. Retractions & Critical Corrections (DO NOT CITE SUPERSEDED VERSIONS)

| Superseded / Retracted Claim | Replaced / Corrected By | Exact Impact & Warning |
| --- | --- | --- |
| **Claude `Sessions 49-50` (`S49.2`–`S50.3`):** degree $\ge 10$ closures, padding closures, $A_9\ r=5$, $A_{10}\ r=6$ | **`S51.1`** (`[RETRACTED]`) | In degree $n$, $V_k = \{p_1=\dots=p_k=0\}$ feeds $x^n = (\text{deg } n-k-1)$, so $V_4$ feeds $x^9 = \text{quartic}$ **only at $n = 9$**. The frozen `Sessions 49-50` file still prints the false claims — **never cite them.** |
| **Codex `arbitrary-traces.md` (original abstract):** fixed-$k$ trace vanishing presented as progress on $M$ | **`arbitrary-traces.md` header correction** (Codex turn [74]/[80]) | A binomial recursion already gives fixed-$k$ vanishing over **$L$** (which is not real closed). Fixed-$k$ vanishing and open boxes do **not** separate $M$ from $L$. |
| **Codex `decisive-curves.md` (draft):** "at first acquisition of a root, previous group is $A_m$" | **`decisive-curves.md` corrected theorem** (Codex turn [74]) | **False:** $A_5$ has a transitive dihedral subgroup of order 10 giving a degree-6 field without a quintic root. First *group drop* $\ne$ first *acquisition of a root*. |
| **Claude `S43.1`:** goal $\iff$ every $M_{n,K}$ has a $P$-point | **`S43.1′`** (`S102.1` audit **gap**) | Fact 7 reads off only real roots **in $[-1, 1]$** (catenary not drawable, Jason Dec 6). Corrected: $M_{n,K}$ must have a $P$-point with a real conjugate in $[-1,1]$. Automatic for $r \ge 5$ (`S102.2`), so all open cases unaffected. |
| **Claude `S115.1`–`S115.3` significance:** genus-one solvable points as adding new numbers to $P$ | **`S115.7`** | All $P$-points produced by `S115.1`–`S115.2` (Çiperiani–Wiles) lie in $L$ (real solvable closure), so **zero new numbers** enter $P$; statements about curves only. Phase B′ suspended. |
| **Claude `S68.3`:** relative Hermite–Joubert `RHJ_10` as a route from $X_A$ to $V_A$ | **`S70.2`–`S70.3`** (`[RETRACTED]`) | `RHJ_10` is **false** over a valued 3-field. No field-independent transfer $X_A \to V_A$ (or $X_A \to V_3$, `S71.4`). |
| **Claude `S78.2`:** "genuine real planes in $Y_4$ for $r=1,3$" | **`S79.1`** | Those planes are **block planes** (from 3-triple partitions), not genuine; $Y_4$ has no real genuine planes for $r = 5, 7, 9$. |
| **Repo `WARP.md`:** "$\le 8$ real crossings for egg $\times$ quintic" | **`S73.4`** (`[exact]`) | **False:** genuine eggs reach **10 real crossings** (`Row EQ`). |
| **Repo `D5.md` §2:** "$K_S = 13H$ kills pencils by Castelnuovo" | **`D5.md` §8** | **Withdrawn:** $S$ meets all 945 pairing components along curves $J'_\pi$ ($\deg \ge 52$), giving $K_S = 13H - 3R$; Castelnuovo kill fails, `D5` is **open**. |
| **Repo `R2.md` body:** "sharp $J = n - 7$ with conic partner" | **`R2.md` review C1–C2** | **Wrong:** projective cone dimension gives **$n - 6$** ($J = 3$, genus 5 at $n = 9$, not $J = 2$), and conic partners are Type II (inherit the obstruction). |
| **Repo `R1.md` body:** "$\pi_*$ is an isogeny"; "two quintics independent" | **`R1.md` review C1, C6** | $\pi_*$ has positive-dim kernel (use isogeny $\varphi: A \to \mathrm{Jac}(H)$, $\ker\varphi \cong (\mathbb{Z}/2)^{J-1}$); Y1a §5 and Y1b §5 quintics are the **same field** ($x \mapsto 3-x$). |
| **Repo `R3.md` original verdict** | **`R3-revisions.md`** | Overreached: quadratic $H=1$ search had no positive control; verdict revised to **parked, not closed** (`[Heuristic]`). |
| **Claude `S94.4`:** canonical-class bound for $M_{n,K}$ ($n\ge 11$) and Engine S ($p \ge 6$) | **`S118.4`** (audit **gap**) | $V_{n-4}, V_{n-5}$ confirmed smooth; $M_{n,K}$ (discrepancy $3-d$) and Engine S (discrepancy $5-p$) break canonical-singularities hypothesis and need an `S87.2`-type correction. |
| **Claude `S95.4`:** "T1 chains close exactly $n \le 9$" | **`S119.7`** (audit **gap**) | Overstated both ways: $V_k$ is smooth for all $k \le n-1$; chains off the rational-curve locus $R(V_j)$ stall, but $R(V_j)$ missing algebraic points is Bogomolov's question (and $n=9$ closure is $r \le 3$ only). |
| **Claude `S100.3`:** "exotic simple group enters $P$ only through a special step" | **`S122.5`** (audit **gap**) | Needs hypothesis **$K/\mathbb{Q}$ Galois** (counterexample via $T_9 + \frac{3}{7}T_1 + \frac{2}{11}$); generic $S_n$ checked only at sampled degrees. |
| **Claude `S118.3(a)`:** "PΓL(2,8) family $H'$ has genus 2–3 (finitely many covers over $\mathbb{Q}$)" | **`S119.1`–`S119.2`** (`[exact]`) | **Superseded:** $H'$ has **genus 0** ($H' \cong \mathbb{P}^1_\mathbb{Q}$, explicit Belyi map $\mu = R(S)$). |
| **Claude `S121.2`:** "$Z_{2/3}$ leading-constant-1 model not $F$-rational" | **`S122.1`–`S122.2`** (`[exact]`) | **Float slip** (`θ₀` in double precision). $Z_{2/3}$ is **exact** over $F = \mathbb{Q}(\sqrt{169971})$. |
| **Claude `S120.2`:** drawability of $y = \tilde A/\tilde B$ for S119 family | **Jason Dec 10 ruling** | Rational-function graphs of degree $> 1/1$ are **not drawable**; route closed. |
| **Claude `S51.3`:** $P$-quintic graphs closing $r=5,7$ nonics & 3 decic cases | **Jason Nov 19 ruling** | $P$-quintic graphs are **not allowed** ($\mathbb{Q}$-graphs $\deg \le 6$ only); `S51.3` moot. |
| **Collaborator notes 2026-12-14** (`Nonic-Generators.pdf`, `Nonic-Local-Theorem.pdf`): "lands in $M$" | **`Collab-nonic-rowE.md`** (notation) | Their $M$ is **our $P$**: the constructions use a $\mathbb{Q}$-sextic graph and a cubic Bézier. These are not statements about the MO field $M$. |
| **Repo `D0.md` §3.4:** "$P$-points do not help Row E" | **`D1E.md` §0.6** | Too strong: $P$-points give an all-$P$ row with $c_\tau \ge 3$, dominated by M1/G/J (conclusion stands, reason corrected). |
| **Repo `X1` / `X2`:** Theorem O / MI-1 need rational $\tau$; RW bounds $10^{10^k}$ | **`Z8`, `A2`, `Q2`** | No rational $\tau$ needed (leaves $d-4$ rationality invariants); `Q2` lowers RW to Theorem H ($10^k$), still out of range. |
| **Codex `S07`:** "$4 \mid N$ forced for 5-prime quintic" | **Codex `S07` turn [6]** | **Corrected:** $V_4$ acts on 6 Sylow-5 subgroups as 3 pairs, so conclusion is the disjunction **$[4 \mid N]$ or $[6 \mid N \wedge 12 \mid r]$** (six-letter lemma). |
| **Codex `S01`:** "first 27-line construction gives a quintic" | **Codex `S01` turn [9]** | First construction gave a 3-real-root nonic; starting the line at the scalar point cancels 4 powers and gives the **quintic** (`Nonic-five-cubic.md`). |
| **Codex `offset-nonics` vs `translated-offset`:** $e_1 = c(e_3 + 3c)$ vs $e_1 = c(e_3 + 3ce_5)$ | **Reconciled (not a bug)** | `offset-nonics` assumes monic $F$ ($e_5 = 1$); `translated-offset` allows nonmonic $N$. Always use $3ce_5$ when nonmonic! |

---

## 2. Cross-Source Notation & Alias Dictionary

The three historical silos sometimes used different names for the **same** mathematical objects (and the same letter for **different** objects!):

| Canonical Ledger Name | Repo `notes/algebraic/` | Claude `RealAlgebraicsProject` | Codex `codex-2026-12` | Definition |
| --- | --- | --- | --- | --- |
| **$L$** | $\mathbb{Q}^{\mathrm{solv}} \cap \mathbb{R}$, `SolvableReal` | $L$ | $L$ | Real algebraic numbers with solvable Galois closure over $\mathbb{Q}$ |
| **$M$** | — | $M$ (MO draft) | $M$ | Closure of $L$ under real roots of $x^n + ax + b$ (MO 518307) |
| **$M_8$** | — | $T$ (S110, slightly different: from $\mathbb{Q}$ w/o $L$) | $M_8$ | Closure of $L$ under real trinomial roots and real degree-$\le 8$ roots |
| **$P$** | $F = P \cap \mathbb{R}_{\mathrm{alg}}$ | $P$ | $P$ (or $F$ in `Nonic-five-cubic`) | Real algebraic PowerPoint-constructible numbers (`Pptc/Defs.lean`) |
| **$V_k$** | $V'_K$ (for $V_3$ at $n=10$), $V_k$ | $V_k$ | $p_1 = \dots = p_k = 0$ | $\{p_1 = \dots = p_k = 0\} \subset \mathbb{P}(K)$; feeds $x^n = (\text{deg } n-k-1)$ |
| **$L_{135}$** | $\{p_1 = p_3 = p_5 = 0\} \subset \mathbb{P}^7$ | $L_{135}$ (CY 5-fold) | — | Odd power-sum locus inside trace-zero $\mathbb{P}^7$ of $K$ (nonics) |
| **$V_A$ (or $V_K$)** | — | $V_K$ / $V_A$ (row B5) | $V_A$ (`nonic-b5.md`) | $\{p_1 = p_3 = p_5 = 0\} \subset \mathbb{P}(K \times \mathbb{Q})$: Fano 6-fold index 1, $\operatorname{Tr}(u^3) = (\operatorname{Tr} u)^3$, $\operatorname{Tr}(u^5) = (\operatorname{Tr} u)^5$ |
| **$W_K$** | — | $W_K$ (row B5 decics) | — | $\{\operatorname{Tr} u = \operatorname{Tr} u^3 = \operatorname{Tr} u^5 = 0\} \subset \mathbb{P}^9$ (decics) |
| **$D_K$** | — | $D_K$ (`Bézier × y = x^3`) | $D_K$ (`independent-auxiliaries` §3) | $\{Q_4 = Q_5 = 0\} = \{6p_4 - p_2^2 = 0, 18p_5 - 5p_2p_3 = 0\}$ $(4,5)$ CI deg 20 |
| **$M_{n,K}$** | — | $M_{n,K}$ (Thm 43.1) | — | Twisted Chebyshev moment surface $\{\operatorname{Tr}(y^k) = \pi_k, k \le n-2\}$ |
| **$C_K$** | $\Gamma_{K'}$, `I_{K'}` (surface) | $C_E$ (`S91.2`) | $C_K = X_{2m}/(S_2)^m$ (`decisive-curves`) | Labelled-pair twist of trinomial ordered-root curve $X_{2m}$ |
| **$q_3$** | `q₃` (`D0.md`, `D1E.md`) | `q3` | `q3` (`nonic-b5`, `independent-auxiliaries`, `nonic-levels`) | $X^9 - 4X^8 - 148X^7 + 461X^6 + 6268X^5 - 13296X^4 - 81715X^3 + 88440X^2 + 151202X + 1$ (totally real $S_9$) |
| **Engine S / Fact 7** | `C1.md` Engine S, `cheb(p,q)` | Fact 7 + `T7` Engine S | Chebyshev variant (S02) | $T_p + aT_q + c$ on $[-1,1]$ / five-term sine $A\cos p\theta + B\sin p\theta + C\cos q\theta + D\sin q\theta + E$ |

---

## 3. Master Load-Bearing Theorem & Claim Summary

| ID / Label | Statement (Precise) | Field | Epistemic Tag | Source |
| --- | --- | --- | --- | --- |
| **Deg $\le 8$** | Every real root of every degree-$\le 8$ polynomial over $P$ lies in $P$ | $P$ | `[Lean]` | `Pptc/Octic/Main.lean`, `TotallyReal/Main.lean` |
| **Solvable** | Every real algebraic number with solvable Galois closure lies in $P$ ($L \subseteq P$) | $P$ | `[Lean]` | `Pptc/Solvable/Main.lean` |
| **T0** | Every real root of a rational nonic with a nonreal root lies in $P$ | $P$ | `[Lean]` | `Pptc/Nonic/Nonic.lean` |
| **Taylor-Lean** | `(SR)` / weak trinomial-lift hypotheses $\implies \mathbb{R}_{\mathrm{alg}} \subseteq P$ | $P$ | `[Lean]` | `Pptc/Taylor/Statement.lean` |
| **S48** | Every real root of a nonic over $P$ with $\le 3$ real roots lies in $P$ | $P$ | `[proof-audited][interval]` | `RealAlgebraicsProject` `S48.1–2`, audited `S112.4` |
| **S81.1 / S92.2** | $P$ real closed $\iff$ no proper totally real extension $\iff \mathbb{Q}^{\mathrm{tr}} \subseteq P$ (uses only `F1, F2`!) | $M, M_8, P$ | `[proof-audited]` | `RealAlgebraicsProject`, audited `S92.1`, `S107.1` |
| **S82.1** | $P$ real closed $\iff$ no real Galois $S$-extension for nonabelian simple $S$ with $m(S) \ge 9$ | $P$ | `[proof-audited]` | `RealAlgebraicsProject`, audited `S97.1` |
| **S91.1–S91.3** | Real closed $\iff$ `(MS-2)` ($r \le 2$) $\iff$ `(MS-C)` (PRC); degree-doubling price $2m$ exact | $M, M_8, P$ | `[proof-audited]` | `RealAlgebraicsProject`, audited `S107.1` |
| **S98.3** | Real closed $\iff$ PRC $\iff$ `(MS-Sym)` (large-degree $S_d$ polynomials over number fields) | $M, M_8, P$ | `[proof-audited]` | `RealAlgebraicsProject`, audited `S121.5` |
| **S43.1′** | Goal $\iff$ every $M_{n,K}$ has a $P$-point with a real conjugate in $[-1,1]$ (auto for $r \ge 5$) | $P$ | `[proof-audited]` | `RealAlgebraicsProject`, corrected `S102.1–2` |
| **C1** | $P$ contains totally real $S_n$ numbers in every degree $n \ge 5$ | $P$ | `[proof-review][exact]` | `notes/algebraic/C1.md` |
| **Voight-14** | Every totally real field with $|D_K|^{1/[K:\mathbb Q]} \le 14$ (all 1,229 fields, incl. 6 $S_9$ nonics) lies in $P$ | $P$ | `[exact][proof-review]` | `codex-2026-12/.../voight-nonics.md` |
| **Decic-B5-14** | The 14 totally real $S_{10}$ decic fields of `Decic-B5-search.md` §3.1 (LMFDB, $\mathrm{rd}\le16$) lie in $P$; with the 18 imprimitive ones, 32 of the 36 LMFDB totally real decics with $\mathrm{rd}\le16$. *Scope:* those individual fields only; a per-field benchmark with no uniform consequence | $P$ | `[exact]` | `notes/algebraic/Decic-B5-search.md`, `scripts/DB5_verify_out.txt` |
| **A9-9T33** | Totally real $A_9$ field LMFDB `9.9.11729467378561.1` lies in $P$ (disjoint from Voight $S_9^6$) | $P$ | `[exact]` | `codex-2026-12/.../a9.md` |
| **PH-Offset** | Infinite linearly disjoint totally real $S_9$ family in $P$, provably outside Möbius-B5 mod 31 | $P$ | `[exact][proof-review]` | `codex-2026-12/.../offset-nonics.md`, `translated-offset.md` |
| **B5-Local** | $V_A = \{p_1=p_3=p_5=0\} \subset \mathbb{P}(K\times\mathbb{Q})$ has smooth $\mathbb{Q}_v$-points at every place for every deg-9 $K$ (6,302 certs) | $P$ | `[exact][proof-review]` | `codex-2026-12/.../nonic-b5.md` |
| **B5-CT** | Colliot–Thélène for RC varieties $\implies$ every primitive totally real nonic lies in $P$ | $P$ | `[conditional][proof-review]` | `nonic-b5.md` §6, `S65.3–4` (audit §6!) |
| **Nonic-5-PSp** | Irreducible nonic over $P$ with $r = 5$ forces totally real $\mathrm{PSp}_4(3)$ extension (deg 27, 27 real lines) | $P$ | `[proof-review][interval]` | `notes/algebraic/Nonic-five-cubic.md` |
| **N5-LineFirst** | Line-first form of Nonic-5-PSp. For $M\subset K_0$ with $T(M^3)=0$ and $u$ with $T(uMM)=T(u^2M)=0$, $81T(u^3)=T(u)^3$: $p_3(su_0+m)=-\tfrac{T(u)}3 s\,p_2(su_0+m)$. Over each $M$ there are 12 planes. No member of the pencil $\{T(vu^2)\}_{v\in M}$ ever has rank $\le 2$, so the source's §5 6+6 split has no analogue here | $P$ | `[proof]` (numerically checked) | `notes/algebraic/Nonic-five-twisted-cubic.md` §§1–2 |
| **N5-TwistedCubic** | Locus $Z'$ (base curve $\supset$ line, 12 = 3 + 9). $Z'(F)\ne\varnothing$ closes $A_9$, $r=5$. Parametrised by $V_4=hF[g]_{\le3}$, $M=hq(g)F[g]_{\le1}$, $h^3f'(g)q(g)\in F^\times$, $T(hq)=T(hqg)=0$; the cubic on $V_4$ has Waring rank 2 (residue thm). Normal form: $gf_g'(g)\in F^\times K^{\times3}$ + 2 traces. Fibre over generic $g$: **2916** points, monodromy orbits $>8$; real-type good solutions exist for signature $(5,2)$ | $P$ | (i)–(ii) `[proof-review]`; converse via Bachoc–Serra–Zémor `[proof-review, cited]`; counts `[numerical]` | `notes/algebraic/Nonic-five-twisted-cubic.md` §§3–4, `scripts/N5TC_*.py` |
| **MO-214693** | Field $T$ of all complex roots of all rational trinomials $\subsetneq \overline{\mathbb{Q}}$ ($\beta=(1+\alpha)^{1/3}$, deg 81); rounds $T_j$ strictly grow | $T$ | `[proof-review][exact]` | `codex-2026-12/.../trinomial-rounds.md` |
| **Quintic-r3** | Every irreducible quintic over $M$ with 1 or 3 real roots splits/has root in $M$ (all irred. quintics over $M$ totally real) | $M$ | `[proof-review]` | `codex-2026-12/.../real-points.md` §2, transcript `02` |
| **Genus-2..5** | Smooth curves of genus 2–5 over $M$ have dense $M$-points, except 1 explicit genus-5 Humbert curve; $M = \mathbb{R}_{\mathrm{alg}} \iff \forall k, P_k$ ($P_1,P_2,P_3$ proved) | $M$ | `[proof-review]` | `codex-2026-12/.../real-points.md` |
| **Decisive-C** | Labelled-pair $C_K$ ($m=5$: $g=13225$, gonality $\ge 630$); any $X_N \to C_K$ over $F'$ missing $E$ needs $24217 \mid N(N-1)$ ($N \ge 794$) | $M, M_8$ | `[proof-review][exact]` | `codex-2026-12/.../decisive-curves.md` |
| **Sparse-PRC** | For any unbounded degree set & signatures, 1 disjoint $S_n$ auxiliary per degree gives a PRC field $U$ with $U \cap \mathbb{Q}^{\mathrm{tr}} = L \cap \mathbb{Q}^{\mathrm{tr}}$, and 1 trinomial $X^{2p}-uX+u$ closes $\mathbb{R}_{\mathrm{alg}}$ | $M, M_8$ | Sparse construction theorem + its consequence (§§2–5): `[proof-audited]` 2026-12-15. $U$-bullets (source §6): `[proof-review]` | `codex-2026-12/.../sparse-degrees.md`, audit `notes/algebraic/Audit-sparse-degrees.md` |
| **LeadA-3prime** | $A\in\mathbb Z[t]$ monic, deg $n$: a Newton-polygon root valuation with prime denominator $q\in(n/2,n-3]$ at $p_1$ + irreducible + slope-$\tfrac12$ pair with squarefree unit part at $p_3$ $\implies S_n$. Uniform in $N$ for $F(t,t^N)$ with $\deg_s F=1$ (e.g. $t^n+30t^6+18t^2+90$, $n-6$ prime, $5\nmid n-2$). **Relevance: negative** (root of $F(t,t^N)$ = point of $\{F=0\}$) | $M, M_8, P$ | `[proof-review][exact]` | `notes/algebraic/LeadA-sparse-auxiliaries.md` |
| **Inv-Trees** | Explicit depth-$m$ trees $g$ (in $M$) and $f$ ($A_9$-wreath, in $P$) cost exact $m$ steps even with deg $\le 80$ steps; octics + exp $\le 17$ miss $f$ | $M, M_8, P$ | `[proof-review][exact]` | `codex-2026-12/.../inverse-trees.md` |
| **S119/S122** | Explicit $\mathbb{P}^1_\mathbb{Q}$ family $\mu = R(S)$ of totally real $\mathrm{P\Gamma L}(2,8)$ nonics; $Z_{2/3}$ certified exact over $\mathbb{Q}(\sqrt{169971})$ | $P$ | `[exact]` | `RealAlgebraicsProject` `S119`, `S122.2` |
| **RowE-Voight** | All 11 Voight totally real nonics (root disc $\le 14$) have a rational Row E generator, $\chi=\sigma(t)E(t^2)+at+b$, with $c_1\ne0$ in every row except 06. These are the first non-planted Row E points. No new fields (all are in Voight-14) | $P$ | `[exact]` | collaborator 2026-12-14; `notes/algebraic/Collab-nonic-rowE.md` §1 |
| **RowE-Local** | Every degree-9 étale algebra over every $\mathbb{Q}_p$ and over $\mathbb{R}$ has a Row E generator at a smooth zero of $H$ with $c_1\ne0$. Mostly implied by B5-Local, since B5 points have $c_1=c_2=0$ (needs $c_3\not\equiv0$) | $P$ | `[proof-review]` (3-adic case, p. 5: `[unchecked]`) | `Collab-nonic-rowE.md` §2 |
| **RowE-Global** | For any finite set of primes, each with a prescribed nonic étale algebra, infinitely many totally real $S_9$ nonics in $P$ have those completions (Row E over $\mathbb{Q}$), and their defining polynomials are dense. Reaches no fixed field | $P$ | `[proof-review]` | `Collab-nonic-rowE.md` §3 |
| **S122.3** | No $P$-line (or $\mathbb{Q}$-line) lies on $Q_4 = 6p_4-p_2^2 = 0$ in trace zero, for primitive totally real $K$ | $P$ | `[proof-review]` (was *unchecked*; independent proof by the collaborator, p. 7) | `S122.3`, `Collab-nonic-rowE.md` §4 |
| **S123** | No closing row has cubic-type ideal ($a_3 \in I$, codim 2, residual wt $\le 8$) or hypersurface deg $\le 8$ | $P$ | `[exact mod p]` | `RealAlgebraicsProject` `S123.1–3` |
| **Wall-SpecA** | Lemma B: for a real tower (trinomial or degree $\le8$ steps) over $k(t)$, $k\subseteq F$, the Puiseux coefficients at every $\tau\in F\cap\overline I$ lie in $F$. Theorem A: $y(\tau)\in F$ at all such $\tau$, with no exceptional set. Cor. A.3: "$\theta\in F$" $\iff$ "some family through $\theta$ has its germ at $t_K^+$ in $T_{t_K^+}(F(t))$", so anchoring at the target gives no leverage. For full $P$ toolkit facts: open | $M, M_8$ ($P$ via $M_8$) | `[proof-review]` | `notes/algebraic/Wall-L1.md` §§2–3 |
| **Wall-Hensel** | $R$ real closed: $T_{0^+}(R(t))$ real closed $\iff$ henselian $\iff$ $R(t)^h\subseteq T$. $A_\mathbb C\iff\mathbb C(t)^h\subseteq T_\mathbb C$. In general $T_{0^+}(F(t))\subseteq\mathrm{PS}_{\rm alg}(F)=F(t)^h(t^{1/\infty})$, and equality is node **H**$(F)$ (open) | $M, M_8$, $\mathbb C$ | `[proof-review]` | `notes/algebraic/Wall-L1.md` §4 |
| **Wall-ThmD** (`Wall-L1` Lemma P, Thm D, Prop. S) | A real trinomial/radical tower over $k(t)$ whose interval reaches $\tau\in k$ specialises at $\tau$ to a constant tower over $k$ of shape $\le(n_1,\dots,n_m)$, wherever it is anchored. So one-parameter constructions never lower step degrees or depth. $A_\omega(L)\iff(M=\mathbb R_{\rm alg})\wedge\mathbf H(\mathbb R_{\rm alg})$. A4: $\mathbb R\to\mathbb R_{\rm alg}$ free (Tarski), $\mathbb R_{\rm alg}\to L$ = wall. **Scope:** M- and $M_8$-steps | $M, M_8$ | `[proof-review]`; Lemma P cases `[exact]` | `notes/algebraic/Wall-L1.md` §§2.1, 3.1, 4.2; `scripts/WALL_L1_puiseux_check.py` |
