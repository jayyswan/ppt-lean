# Expected count of offset certificates (2027-01-01)

- **Field / scope:** Full $P$; Scalar Norms / Common Shifts certificates, helper chosen after $K$; bounded-degree bases under Malle. Infinite bases (PAC/Taylor) outside the count. Says nothing about points on special subvarieties. Wall unchanged; no claim for $M,M_8$.
- **Tag:** [heuristic] (count), [numerical] (calibration), [exact] Lemma A, [proof-review] Lemmas B (sketch), C, (SC)
- **Source:** [Count Before Searching](../../Wall-Count-Before-Searching.md), [script](../../scripts/COUNT_calibration.py)

Under the square-class model (M) (calibrated: degree 5, 56 predicted / 41 found; degree 7, about 1.6 / 0), the expected number of admissible pairs $(a,g)$ for $K$, summed over every 2-group helper of every even degree $m\ge n-1$, every $\delta$, $R$ and denominator, is $\asymp2^{\rho(K)}\lambda(K)^{1-(n-1)(n-3)/2}$, with $\lambda(K)\ge\tfrac12D_K^{1/(n(n-1))}$ (Lemma A, exact) and $\lambda\asymp D_K^{1/(2n-2)}$ for typical $K$. So $\to0$ for $n\ge7$: heuristically only a density-zero set of fields per degree (finitely many typical ones for $n\ge9$) carries a sporadic certificate. Design rule: $m$ square conditions on one generator pass the count only if $m\le2n/(n-3)$. Lemma C: $R_{K/\mathbb Q}H_g$ has no rational/genus-one curves or abelian translates; special curves are exactly (SC): $\varphi\in K(C)\setminus\mathbb Q(C)$, $g(C)\le1$, $g\circ\varphi\in\mathbb Q(C)^\times K(C)^{\times2}$.

<!-- migrated from CLAIMS.md line 116 -->
