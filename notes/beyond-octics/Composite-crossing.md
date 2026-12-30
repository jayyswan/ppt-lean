# Composite crossing: a sextic graph against a rotated sextic graph (degree 12)

2026-12-30 · Claude (Opus 5.5) · beyond-octics track (exempt from the wall relevance gate, AGENTS.md §5).
Status: route note. **No new root class is acquired.** Scripts: `scripts/composite_crossing.py`.

## Prior work (added after a repo check, same day)

Most of this route is already in the repo; this note's new content is only §2(B) and the scoping in §3.
* `algebraic/H1.md` (row "two-graph crossing", ~line 133): $x-R(P(x))$, 14 parameters, rank 12,
  **$n-12$ conditions in degree $n$**, with $\mathbb Q$ coefficients. §2(A) below re-derives the rank 12.
* `algebraic/H-deg9.md`: degree 9 over $\mathbb Q$. Fibre over a generator is the Porteous locus
  $\operatorname{rank}[1,\sigma,\dots,\sigma^6,\tau]\le7$, a 3-fold of degree 266 in $\mathbb P^5$. Verdict: dominated.
* `generalization/MUTUAL-GRAPHS.md` (Codex, 2026-12-27, full $P$): two sextic graphs inverse modulo a
  polynomial of degree $2d-1$, via a real branch through the identity. Drawings at arbitrary precision,
  never exact; descent of the coefficients to $P$ is open.
* `Sextic-interactions.md` table row "Another polynomial graph".

## 0. Mechanism and test

Draw $y=E(x)$ and the rotated graph $x=H(y)$ with $E,H\in P[t]_{\le 6}$ (`poly_graph` with
$P$-coefficients, degree $\le6$, plus `rotate`, `Pptc/Defs.lean`). Their crossings are the points
$(\theta,E(\theta))$ with $H(E(\theta))=\theta$, a degree-36 condition on $\theta$.

*Mechanism.* For a real root $\theta$ of an irreducible degree-12 $f\in P[x]$, $K=P(\theta)$, find
$E,H$ over $P$ with $f\mid H(E(x))-x$. Then $\theta$ is a drawn crossing, so $\theta\in P$.

*Test.* (A) Does the endpoint family reach an open set of degree-12 root sets at all (codimension 0)?
For comparison, $x^{12}=\text{sextic}$ needs $p_1=\dots=p_5=0$ (codim 5) and has a Rolle cap of 8 real roots.
(B) For a fixed field, how many solutions are there, and could they be defined over $P$ cheaply?

## 1. Reduction (exact, elementary)

Put $\eta=E(\theta)\in K$. The condition $f\mid H(E(x))-x$ says $\theta=H(\eta)$ in $K$. Hence
$$\theta\in\operatorname{span}_P(1,\eta,\dots,\eta^6),\qquad \eta\in\operatorname{span}_P(1,\theta,\dots,\theta^6). \tag{1}$$
Each condition has codimension $12-7=5$ in $K\cong P^{12}$. Both are invariant under
$\eta\mapsto a\eta+b$ ($a\ne0$). So for fixed $\theta$ the solution set is a finite union of
2-dimensional orbits: normalise $E=x^6+e_5x^5+\dots+e_1x$ and keep $h_0,\dots,h_6$ free. This gives
a **square system of 12 equations in 12 unknowns** $(e_1,\dots,e_5,h_0,\dots,h_6)$ over $P(f)$.
Letting the generator $\theta$ vary too (12 parameters, modulo its own affine maps) gives the
variety $B'_K$ of pairs $(\theta,\eta)$ modulo affine maps: dimension $24-10-4=10$, generically finite
over the $\theta$-space.

This is the $P$-coefficient version of the row in `H1.md` and of the "two sextic graphs, excess 14"
row of `X2.md`/`Q2.md` (there with $\mathbb Q$ coefficients and the old toolkit).

## 2. Results

**(A) Codimension 0 over $\mathbb R$** `[numerical]` (`composite_crossing.py A`, 60-digit mpmath).
Perturbing $E=H=T_6$ (Chebyshev; up to 36 real crossings) gives 32 real crossings. For three
choices of 12 of them, the Jacobian of $(E,H)\in\mathbb R^{14}\to(\theta_1,\dots,\theta_{12})$ has rank 12
(smallest singular value $\approx10^{-7}$, against a noise floor below $10^{-40}$). So **every totally
real degree-12 root set near these is a set of crossings of two real sextic graphs**, with no Rolle cap
and no trace conditions. The kernel of dimension 2 is the $y$-affine action from §1.
Scope: this is a statement over $\mathbb R$. It does not make $E,H$ lie over $P$.

**(B) Fibre count over a fixed generator** `[exact mod p]` (`composite_crossing.py B p seed out d`,
then `msolve -P 1`). The analogue with $E,H$ of degree $d$ and field degree $n=2d$ is again square.
For random irreducible $f$ over $\mathbb F_p$, the number $N(d)$ of normalised solutions
(dimension of the quotient ring, equal to the degree of the eliminating polynomial):

| $d$ | field degree | $N(d)$ | primes |
|---|---|---|---|
| 2 | 4 | 1 | 65521 |
| 3 | 6 | 19 | 65521, 1000003 |
| 4 | 8 | 330 | 65521, 1000003 |
| 6 | 12 | not computed (msolve > 9 min) | — |

$d=2$ is the classical fact that two parabolas, one rotated, pass through the four roots of a
quartic; the solution is unique, hence rational over the base field. The growth $1,19,330$ makes
$N(6)\gg10$ a safe expectation (not proved).

## 3. What this shows

**All degrees.** No. Graphs are capped at degree 6, so the family has 12 effective parameters
(15 for a graph and a graph at any angle, minus the 3 affine maps fixing $x$). A degree-$n$ field
then needs $n-12$ conditions, as `H1.md` already records. The same holds for any single crossing of
curves from a bounded family. An all-degree argument needs towers or iteration, where the uniformity
meta-walls of `PLAN-wall.md` §2.1 apply. MUTUAL-GRAPHS is the existing attempt in that direction.


* **Positive (route):** with $P$-coefficient sextics, degree 12 is reached in codimension 0 by one
  crossing of two drawable curves, in every real signature that the real picture allows,
  including totally real. This removes the trace conditions and the Rolle cap of the
  $x^{n}=\text{sextic}$ endpoints. The same count gives codimension $14-2-12=0$ for degree 12 and 2 for
  degree 14 (level 13; compare 7 for $x^{14}=\text{sextic}$).
* **Break point:** closure of degree 12 by this route $\iff$ the 10-dimensional variety $B'_K$ has a real
  point over $P$. Projection to the generator gives fibres of degree $N(6)$. Since $P$ contains the real roots
  of degree $\le10$ (`AllDecics.lean`), a fibre of degree $\le10$ would suffice; the table says the
  generic fibre is far larger. **Scoped negative:** fixing the generator and solving (1) is not a
  construction for $d\ge3$ unless $N$ collapses on a special locus.
* **Open, uniform question:** does $B'_K$ admit a $P$-rational dominant map of degree $\le10$ to an
  affine space, or a $P$-rational unirational curve through real points? Either would close degree 12
  in all signatures. Neither is known.

No claim here depends on the retracted S49–50 or on `arbitrary-traces.md`.
