# Leads F and D(2): triage (2026-12-14)

Two of the IDEAS leads looked cheap to test and turned out to be mis-scoped. Neither is a
route as currently stated. This note records why, so later sessions don't re-open them by accident.

## 1. Lead F: the genus-5 Humbert exception over $M$ is not a disproof route

**Setting** (`real-points.md` §2, §6). Let $F=M$ and let $K=F(\theta)$ be a totally real quintic over $F$. The
exceptional curve is
$$C_{K,u}:\ x^2\in u\langle 1,\theta\rangle_F\subset K,\qquad x\in\mathbb P(K)\cong\mathbb P^4_F .$$
Over $\bar F$ it is the $(\mathbb Z/2)^4$-cover of $\mathbb P^1$ branched at the five conjugates $\theta_i$ (the
Humbert curve). $F$-points with $b\ne0$ are exactly $s\in F$ with $u(s-\theta)\in F^\times K^{\times2}$.

**Observation 1: the exception exists only if $M$ is not real closed.** `[proof-review]` (short) The
hypothesis is a totally real quintic extension $K/M$. If $M=\mathbb R_{\rm alg}$, there is none, and Theorem A
already gives density for every genus 2–5 curve. If the curve is defined over a number field $F_0\subset M$ by
$K_0=F_0(\theta_0)$, then over $M$ it is exceptional iff $M\otimes K_0$ is still a field. Since $5$ is prime,
that happens iff $\theta_0\notin M$. Otherwise the five lines are not transitively conjugate over $M$, and Theorem A
gives density. So the ledger's "a single negative instance disproves $M=\mathbb R_{\rm alg}$" is correct but
circular. Exhibiting the instance at all presupposes a totally real quintic outside $M$, which is the first
open case of Q1 (`FRONTS/trinomial-and-PRC.md` §2.1). To prove that $C_{K,u}(M)$ is not dense, one needs an
invariant of $M$ that sees it. All soft invariants are void (`S98.1`–`S98.2`). So Lead F does not lower the bar
for a disproof.

**Observation 2: the norm is no obstruction, so the content is the full square-class group.** Since $F$
is Euclidean, $N_{K/F}(cu(s-\theta))=c^5N(u)f(s)$ is a square iff it is positive. That is just the
uniform-sign condition. The question is therefore whether the image of $s\mapsto u(s-\theta)$ meets the
trivial class in $\ker\!\big(N:K^\times/F^\times K^{\times2}\to F^\times/F^{\times2}\big)$. Here a totally positive
non-square $w\in K$ gives a degree-10 totally real extension $F(\sqrt w)\supset K$, so there is no reason to
expect the kernel to be trivial.

**Observation 3: no $F$-rational quotient helps.** `[proof-review]` The Galois action on the deck group
$(\mathbb Z/2)^4$ is the even-weight part of the permutation module $\mathbb F_2^5$ of the quintic's group.
For $A_5\cong\Omega_4^-(2)$ and $S_5$, this module is irreducible. So $C_{K,u}\to\mathbb P^1$ (degree 16) has
no intermediate quotient over $F$. The genus-1 quotients $E_j=C/\langle\sigma_j\rangle$ (projection from
the $j$-th vertex, which gives the $g^1_4$'s) and the conic quotients are defined only over $K$ and over the
degree-10 pair field. This is why the Theorem-A argument (a rank-4 member over $F$) has nothing to grip.

**What a positive answer would need.** Closing the exception means finding $F$-points on $C_{K,u}$ while
$K$ is still a field. That is a genuine instance of `(MS-C)` for a specific twisted $(\mathbb Z/2)^4$-cover, and
the low-degree tools don't supply it. A cleaner sub-question, which sits below $M$: does the Humbert curve of a
**rational** $S_5$ quintic have points over $L=\mathbb R\cap\mathbb Q^{\rm solv}$? Every visible point
generator (fibres over $s\in\mathbb Q$, points of $\Delta$, the pair points $\ell_i\cap\ell_j$) has a
non-solvable field of definition. This is a Bogomolov-type "solvable points" question for one explicit
genus-5 family. It is *not* settled here.

**Recommendation:** demote Lead F from "disproof route" to "intermediate density question". It is worth
pursuing only through the $L$-point sub-question above.

## 2. Lead D(2): a direct B5 search on totally real PSL(2,8)/PΓL(2,8) fields is infeasible

**Data.** The LMFDB lists exactly two totally real 9T27 and two totally real 9T32 fields
(API query 2026-12-14, `r2=0`, sorted by $|D|$):

| Group | LMFDB label (abbrev.) | $\lvert D\rvert$ |
|---|---|---|
| 9T27 | 9.9.16339134383…524809.1 (the `S43.1` test field) | $3^4\,37^6\,2977717^4$ |
| 9T27 | 9.9.82319701341…339136.1 | $2^6\,7^{10}\,37^8\,263^4\,1283^4$ |
| 9T32 | 9.9.34205527589…044864.1 | $2^{12}\,7^6\,43^4\,97^4\,6959^4$ |
| 9T32 | 9.9.11234672417…000000.1 | $2^{12}\,5^6\,7^6\,97^4\,137^4\,263^4$ |

PARI confirms 9 real roots, the Galois groups and the discriminants for all four
(`scripts/D2_psl28_b5_scale.gp`, output `scripts/D2_psl28_b5_scale_out.txt`).

**Scale comparison.** Let $a$ be the geometric-mean rms embedding size of an LLL-reduced integral basis,
excluding $1$. The two B5 searches that succeeded had:

| Field | root disc | $a$ |
|---|---:|---:|
| smallest Voight $S_9$ | 12.9 | 1.44 |
| `9T33` $A_9$ (search radius 76, $\approx2\cdot10^9$ directions) | 28.3 | 2.20 |
| best PSL(2,8), 9T27 #1 | 13 640 | 65.8 |
| best PΓL(2,8), 9T32 #1 | 19 124 | 78.3 |

**Heuristic** (`[numerical]`, order-of-magnitude only). For integral $u$ with coordinates $\le R$, the forms
$\operatorname{Tr}u^3-(\operatorname{Tr}u)^3$ and $\operatorname{Tr}u^5-(\operatorname{Tr}u)^5$ have sizes
$\asymp(aR)^3$ and $(aR)^5$. So the expected number of B5 points of height $\le R$ is $\asymp c\,R/a^8$. This is
the index-1 Fano count of `S63.3`. Relative to the $A_9$ success, the PSL(2,8) field needs $R$ larger by
$(65.8/2.2)^8\approx 6\cdot10^{11}$, which puts the expected radius near $5\cdot10^{13}$. That is astronomically
beyond any enumeration, even after allowing generous error in $c$. This confirms `S63.3`'s "why not search"
quantitatively, and it applies to every known totally real PSL(2,8)/PΓL(2,8) field. The minimal root
discriminants of these groups are $\sim10^4$, because every ramified prime enters to a high power.

**Consequence for M-P0.** A PSL(2,8) B5 point has to come from structure, not from search. Two options remain:

- **Moving field.** Combine B5 with the S119 rational family: a $\mathbb Q$-point on the total space of
  $V_A$ over the 2-parameter PΓL(2,8) family. The fibres are Fano 6-folds over a rational surface, which gives
  8 dimensions of freedom, but the members' discriminants are larger still (`runs119.log`).
- **Structure.** Find special subvarieties of $V_A$ (for example rational curves through the singular pairing
  locus).

Neither is cheap. Lead D(2) as "fast targeted search" is closed.
