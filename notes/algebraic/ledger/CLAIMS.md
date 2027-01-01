# Claims, Aliases & Retractions Registry

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals).

**Check this registry before citing any frozen session archive or older note.**
When a claim is audited, superseded, or retracted, record it here **first**, then update the affected front.

The registry is one file per claim. Do not add claims or retractions to this page.
Search it with `grep -ril "<label>" notes/algebraic/ledger/CLAIMS/` or
`py notes/algebraic/scripts/ledger.py list claims <words>`.

---

## 1. Retractions & Critical Corrections (DO NOT CITE SUPERSEDED VERSIONS)

One file each in [CLAIMS/retractions/](CLAIMS/retractions/). Read them all with
`py notes/algebraic/scripts/ledger.py show retractions`.

---

## 2. Cross-Source Notation & Alias Dictionary

The three historical silos sometimes used different names for the **same** mathematical objects (and the same letter for **different** objects!):

| Canonical Ledger Name | Repo `notes/algebraic/` | Claude `RealAlgebraicsProject` | Codex `codex-2026-12` | Definition |
| --- | --- | --- | --- | --- |
| **$L$** | $\mathbb{Q}^{\mathrm{solv}} \cap \mathbb{R}$, `SolvableReal` | $L$ | $L$ | Real algebraic numbers with solvable Galois closure over $\mathbb{Q}$ |
| **$M$** | — | $M$ (MO draft) | $M$ | Closure of $L$ under real roots of $x^n + ax + b$ (MO 518307) |
| **$M_8$** | — | $T$ (S110, slightly different: from $\mathbb{Q}$ w/o $L$) | $M_8$ | Closure of $L$ under real trinomial roots and real degree-$\le 8$ roots |
| **$P_{\mathrm{Alg}}$** (from 2026-12-22; written $P$ before) | $F = P \cap \mathbb{R}_{\mathrm{alg}}$ | $P$ | $P$ (or $F$ in `Nonic-five-cubic`) | Real algebraic PowerPoint-constructible numbers (`Pptc/Defs.lean`) |
| **$P$** (from 2026-12-22; written $P_{\mathrm{all}}$ before) | $P_{\mathrm{all}}$, `PConstructible` | — | $P_{\mathrm{all}}$ | All PowerPoint-constructible reals, `PConstructible` in `Pptc/Defs.lean` (transcendentals included). $P_{\mathrm{Alg}} = P\cap\overline{\mathbb Q}$ |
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

One file per claim in [CLAIMS/](CLAIMS/), named after its label, with its field or scope, epistemic tag,
source and precise statement. When the status of a claim changes, edit its file.
