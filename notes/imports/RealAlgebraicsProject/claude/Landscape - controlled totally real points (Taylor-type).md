# Landscape: controlled totally real points (the Taylor-type gap)

Written Nov 30, 2026, after session 84, in conversation with Arya (not a numbered session). Read this before choosing a mechanism for the "Galois-controlled Skolem theorem" item (Section 6, item (2) of the condensed summary). Status tags as in the summary; everything marked *unchecked* is our own argument or a recollection not checked against a source.

## 1. The exact statement needed

K is a degree-n extension of P, defined over a number field F0 ⊂ P with its real place σ0 (P ⊂ ℝ). X = M_{n,K} is the Chebyshev moment surface (S43.1; smooth, geometrically irreducible, real points for every signature, S81.2). **Wanted:** a point of X over a field L that embeds in P. By S81.1 it suffices that L be totally real over σ0 **and** P-tame; by S82.1 "P-tame" means the Galois closure of L/F0 is built from layers P absorbs:
- cyclic layers (real cyclic layers are Chebyshev roots, fact 7 with a = 0);
- layers with a subgroup of index ≤ 8 (fact 3; composition factors among A_5, A_6, PSL(2,7), A_7, A_8);
- layers cut out by the engines (fact 7, real trinomial roots, toolkit crossings).

Everything else in the chain is proved (S81.1, S82.1). This is the whole remaining gap over P.

## 2. What is known

**Reality control, no group control.** Moret-Bailly (Ann. Sci. ENS 1989; form quoted in arXiv 1509.05941, Thm 2.1): a smooth, geometrically irreducible X over a number field has a point over some finite L split at prescribed places (real places included). Equivalently ℚ^{tr} is PRC (Pop 1996; Green–Pop–Roquette 1995). Used in S81.1. L's Galois group is the monodromy of a generic projection, typically S_N.

**Group control, no reality control.**
- Curves: solvable points for genus ≤ 4 over any field (Pál, Canad. J. Math. 2004); genus one over ℚ with semistable Jacobian, locally soluble (Çiperiani–Wiles, Duke 2008); genus ≥ 5 open, tied to Bombieri–Lang (Rawson, arXiv 2211.10367: varieties parametrising points over extensions with a fixed solvable group are of general type).
- High dimension: Wooley (arXiv 1501.01789, Thm 1.1): smooth geometrically integral X over a field algebraic over ℚ has a solvable point once dim X ≥ 2^{2^{deg X}}, through towers of steps of degree ≤ deg X; a totally real variant for odd-degree X (Cor. 4.6), motivated by Çiperiani–Wiles Remark 2.8.2 on totally real solvable extensions.
- Resolvent-degree methods (polar cones, Sylvester obliteration: Heberle–Sutherland; Gómez-Gonzáles–Wolfson): points over bounded-RD extensions in large ambient dimension (S42.4).

**Both controls: open.** Taylor asked whether ℚ_{tot,S} ∩ ℚ_solv is PSC ("extremely important consequences"; Bary-Soroker–Fehm, arXiv 1106.1310). Whether ℚ_solv is PAC is a long-standing open question (same survey). **The case S = {∞} of Taylor's question implies the goal** (*unchecked*, short): totally real solvable numbers lie in P; if ℚ^{tr} ∩ ℚ^{solv} is PRC, the S81.1 argument with ℚ^{tr} ∩ ℚ^{solv} in place of ℚ^{tr} gives P real closed. Our goal asks for less than Taylor's question (P also has trinomials, Chebyshev roots, crossings); no result in between is known to us.

**Measured in this project.** Gap-free targets are of general type (S76 census; M_{9,K} is a general-type surface); P-dense targets are Fano or CY but leave a rationality gap. Every natural finite map measured has large degree and full monodromy (65, 180, 198, 1680, ≥ 2638).

## 3. Is the goal false? (discussion, Nov 30)

- **A disproof of P as defined is out of reach unconditionally** (*unchecked*): P is closed under exp, log and trig, so showing α ∉ P needs transcendence results at Schanuel strength. Chow ("What is a closed-form number?", Amer. Math. Monthly 1999, arXiv math/9805045) shows Schanuel's conjecture settles which algebraic numbers are reachable with exp and log (radical ones only, as recalled); unconditionally this is not known even for an S_5 quintic, as far as we know. Purely algebraic closures (the trinomial closure of the MO question; P without exp/log/trig) can in principle be disproved.
- **Counterexample shape (algebraic version):** a real field F ⊂ ℝ_alg closed under the operations, not real closed. It has proper totally real extensions (S81.1), whose Galois groups have only simple quotients with no subgroup of index ≤ 8 (S82.1). Essential dimension and resolvent degree do not apply (a single number field has essential dimension 0), which is why every obstruction found was a real-signature one.
- **Real-root counting can never be the obstruction** (*unchecked*, short): a field in which every extension has 0 or ≥ 4 real places would be closed under real roots of every polynomial with ≤ 3 real roots (trinomials included), but no such non-real-closed field exists: if F has a totally real extension E, choose α generating E positive at exactly one real embedding (approximation for finitely many orderings); then F(√α) has exactly 2 real places. If F has no proper totally real extension, it has an extension with exactly one real place (S81.4 shows such fields exist without fact 7). So a counterexample, e.g. for the trinomial closure, must use the shape of the engine polynomials (Galois and ramification structure), not their real-root counts.
- Assessment: the goal is more likely true than false (fact 7 reaches every signature in every degree; only the controlled Skolem step is missing), and proving it is probably near research-frontier difficulty.

## 4. Open paths, with assessment

1. **P-tame maps (main line).** If a variety dominating the target has a map to P^d that factors as a tower of P-tame covers (degree ≤ 8, radical, Chebyshev or trinomial pullbacks), real points over P-points of the base climb the tower: Theorem G (repo) from curves to surfaces. Opening up Moret-Bailly's proof lands here too: its points come from fibres of a finite projection, so its point fields have that projection's monodromy. Status: no support yet (natural maps have full monodromy). A uniform-in-K version would be a resolvent-degree-type bound; per-field maps using K's own structure are not ruled out.
2. **Curves on the target (Pál / Theorem G).** Explored (sessions 53–58): degrees too large; Rawson's result suggests general-type settings are where this fails.
3. **High dimension (Wooley, Brauer–Birch).** P absorbs steps of degree ≤ 8 and the target equations have degree ≤ 7, but M_{9,K} has 9 variables against Wooley's ~2^{2^7}. Needs a target whose dimension grows without bound (an engine whose parameter count grows); none found among fixed-shape engines (S51, S73–S76).
4. **Rationally connected targets.** Fano targets (V_K, W_K) spread one point to many over large fields (Kollár, as recalled, *unchecked*), but whether P is large (ample) is open (S41.2), and these targets carry the extra rationality condition (S76 trade-off).
5. **Literature (cheap).** Read Çiperiani–Wiles Remark 2.8.2; look for any result on Taylor's question for S = {∞}; check the MO thread (trinomial closure) for responses.

## 5. Picture

The problem sits between Taylor's question (above it) and resolvent degree (beside it). The lever neither literature has: P absorbs far more than solvable layers. The most distinctive thing to look for is a **P-tame map** on a variety over the target; paths 3 and 4 are ways around it.

Sources: https://arxiv.org/pdf/1509.05941 (Moret-Bailly, Thm 2.1); https://arxiv.org/pdf/1106.1310 (Bary-Soroker–Fehm, Taylor's question, ℚ_solv PAC); https://projecteuclid.org/euclid.dmj/1208958385 (Çiperiani–Wiles); https://arxiv.org/pdf/2211.10367 (Rawson); https://arxiv.org/html/1501.01789 (Wooley); https://arxiv.org/abs/math/9805045 (Chow).

## 6. Update after session 85 (summary Section 0bj)

- **Path 5 (literature):** done except the MathOverflow thread, which the fetch tool cannot reach (blocked); Arya checks it by hand. No newer result on Taylor's question or on "ℚ_solv PAC?" was found. Wooley's Cor. 4.5/4.6 need dim ≥ exp(2^{d+2}(log d)²); Cor. 4.6 (odd degree, totally real K) gives a point over K itself. Fichou–Monnier–Quarez (arXiv 2607.03408, 2026) define the monoreal closure (exactly one real root in every real closure); not relevant to the goal. No real-root-controlled resolvent-degree literature found.
- **Path 2 revisited with real control (S85.2, *unchecked*):** over P a curve needs only one real point in a fibre of a degree-≤ 8 map, so real curves of genus 0, 2–5 and non-bielliptic genus 6 have dense P-points (canonical maps; the dP5 conic bundle for g = 6). This is where P beats ℚ^{tr} ∩ ℚ^{solv} (which needs totally real fibres) and Pál's solvable points (g ≤ 4, no reality). Genus one: P-points ⟺ index ≤ 8, open.
- **But (S85.3, *unchecked*):** on any twisted target, a P-rational curve of genus ≤ 2160 for A_9 (≤ 6 for PSL(2,8)) must lie in a parameter family on which the simple group acts faithfully (component lemma S80.1 + Hurwitz), or serves finitely many K. So low genus does not escape the S80 pattern on M_{9,K}. For path 1 this is a filter: a P-tame structure can only live on A_9-faithful families that are rationally connected of dimension ≥ 4, or that have their own P-point mechanism (e.g. lines and conics on the Fano targets).

## 7. Update after session 86 (85–86 archive, Section 0bk)

- **Genus one (the case S85.2 left open), *unchecked* + [exact] group checks:** P(i) has no solvable extensions (Kummer, S86.1), so Galois images over P(i) are perfect. For an elliptic curve E/P the image on E[ℓ] over P(i) is trivial or SL_2(F_ℓ) with ℓ ≥ 11 (S86.2), and a real genus-one curve over P has dense P-points unless its period meets B(Jac) = {ℓ : full image} (S86.3). So over P the Taylor-type problem on curves stops exactly at genus one with "big" Jacobian torsion: the real division values of an elliptic period (test object: real 11-torsion of y² = x³ + x + 1, degree 12 with two real places, PGL(2,11)).
- **Where this sits.** These layers are never totally real (complex conjugation fixes two lines of E[ℓ]), so they are not instances of (RG_S); they are implied by the goal and by nothing smaller that we know. They are the elliptic analogue of the trig closure (circle division, cos(θ/n)), which P has by fact 7 with a = 0. Whether the toolkit divides elliptic periods is a question for Arya.
- **For path 1:** S86.3 is a new P-point source on genus-one curves with good period (e.g. CM Jacobians, periods with primes ≤ 7), usable inside relative constructions; on twisted targets the S85.3 filter still rules out absolute genus-one families for A_9 and PSL(2,8).

## 8. Update after session 87 (summary Section 0bl)

- **Path 1, first level, on M_{9,K} (symmetry-free, every K):** M̂_9 has 45360 simple elliptic singular points (characteristic polynomial ∝ T_9 ± 1) and a smooth boundary; with K = O(18) the BDELU criterion gives covering gonality ≥ 12 and degree of irrationality ≥ 12 (S87.1–S87.2). So no covering curve family of gonality ≤ 11 and no dominant map of degree ≤ 8 to a uniruled surface exists on M_{9,K}; curve sources (S85.2, S86.3) give P-points only on countably many curves.
- **Where path 1 can still live:** an unbounded first step on M_{9,K} (trinomial, Chebyshev or radical covers of degree ≥ 12 over a uniruled base), towers through non-uniruled surfaces, or bounded first steps on the Fano and Calabi–Yau targets (cov.gon 1 or ≥ 2), where every positive chain so far has lived. The gonality census of the general-type targets is S87.3 (*unchecked*).

## 9. Update after session 88 (87–88 archive, Section 0bm)

- **Path 1, unbounded first step, on M_9 (uniform in K):** a trinomial x^D + ax + b has one scale-invariant parameter j = a^D/b^{D−1}, so its root field over k(Y) is pulled back from a curve. For S ∈ {A_9, PSL(2,8)}, an S-equivariant first step onto a uniruled Y by such an engine would make M_9 dominate a curve of genus ≥ 2 on which S acts faithfully. But M̂_9 is a complete intersection, hence simply connected (SGA 2), and dominates no curve of genus ≥ 2 (S88.1, S88.3). Radicals and T_D(x) = b fall the same way.
- **Where path 1 can still live on M_9:** uniform steps by engines with ≥ 2 essential parameters (fact 7 with a ≠ 0, fact 4), tested against the quasi-étale covers M̂_9 → M̂_9/S (S88.2); per-K trinomial steps, which are fibrations of M_{9,K} over curves of genus ≤ 1 (S88.4); towers through auxiliary covers; and the Fano/Calabi–Yau targets (S87.3).

## 10. Update after session 89 (summary Section 0bn)

- **Path 1, uniform first step by a two-parameter engine (fact 7 with a ≠ 0):** a uniform step by any engine is an S-equivariant map from M_9 to the engine's S-labelled root tuples, so the S-cover M_9 → M_9/S is a pullback of the engine's labelled-subset cover (S89.1). The quasi-étale test of S88.5 passes (the discriminant transpositions never reach the S-quotient; infinity only constrains pole orders, S89.3). With base M_9/S the step is equivalent to Theorem 43.1's problem over the function field k(M_9/S) for the padded Galois S-algebra (S89.4), and the same holds for fact 4 and any engine. **Uniform (S-invariant base) constructions restate the problem; path 1 has to work per K with the twisted P-structure**, which points it at the Fano targets (S87.3).

## 11. Update after session 90 (89–90 archive, Section 0bo)

- **Progress check:** no change in the frontier or the open-case table since session 85.
- **PSL(2,8)-specific window (path 1, group geometry):** the component filter S80.1/S85.3 does not cover PSL(2,8), which acts on a rational threefold (Prokhorov). Tested: one-parameter PSL(2,8) families are blocked by reality, since a totally real fibre needs two real involution branch points (S90.1). Rigid (Belyi) families never qualify, although the Hurwitz-group dessin is itself a Bézier × y = x³ crossing over ℚ (S90.2). The minimal real families have four real branch points, genus-1 root curves and Galois closures of genus 43. Equivariant maps from rationally connected PSL(2,8)-varieties cannot reach M_9 and are overdetermined into D_K (S90.3). Open: real families with ≥ 4 branch points inside rows; equivariant maps into varieties of P-curve sources.
