# 2026-12-31 UTC · Reversing the norm and varying both sets of points

[Relative Tests §§1–3](../../../Wall-Relative-Tests.md) [proof-review],
[controls](../../../scripts/WALL_relative_tests.mjs) [exact]. Normalizing
the signs of square roots by the relative norm gives a second
proof of the descent below. It allows free support at any finite
set $R$ containing 2, with new split tests chosen **after** $R$
and any fixed helper towers. For $S_n,A_n$ input the exact test
count is $\lceil r/(n-1)\rceil$ for the entire bottom group of
dimension $r$. The same author rechecked §1. Independent audit
remains pending.

[Scalar Norms §§1–3](../../../Wall-Scalar-Norms.md) [proof-review],
[controls](../../../scripts/WALL_scalar_norms.mjs) [exact]. Fix the
shift polynomial $g$ first. Its degree is even and at least $n-1$.
The choice $g=C_{2^r}$ by iteration of $X^2-2$ costs only
$R=\{2\}$. Consecutive integral shifts cost all primes up to
$n-2$. For totally real odd $S_n$ inputs seek $a\in K\setminus
\mathbb Q$ with $g(a)$ of even valuation off $R$ and poles at
the split tests. The ratios obtained by descent feed
[Nearby Poles Theorem 1](../../../Wall-Nearby-Poles.md)
[proof-audited]. The cyclic quotient step on the rational
pencil (2) is **completed** outside an enlarged fixed $R$.
The parity at all remaining primes is **open** even allowing
the full choice of $a$. The old simultaneous variation remains
available if the fixed polynomial is too restrictive.

[Common Shifts §§1–3](../../../Wall-Common-Shifts.md) [proof-review]
relaxes this condition. Odd valuation of $g(a)$ at a new prime $p$ is
allowed when $a$ reduces to one common rational root of $\bar g$ at
every odd-index place over $p$; at unramified $p$ this is a gcd test,
and the multiplier may then carry arbitrarily many new primes. For
$g=C_m$ the conic family (3) is sufficient. Still missing: a
nonrational solution of (3), or any admissible $a$.

[Quadratic Completion](../../../Wall-Quadratic-Completion.md) [exact §1,
proof-review §§2–3] reverses the order: build $g=Q^2-FR^2/c$ from the
minimal polynomial $F$ of $a$, so the parity is automatic at every
root. The cost moves to the tower: layer 1 is a Mumford pair on a twist
$c'y^2=F$ for $\deg g=n+1$ (a Mordell–Weil requirement, as in Global
Factors (9)) and **free** for $\deg g=2n+2$. A failed square test can
never be repaired by enlarging the tower (§3). **Break point (QC-tower):**
layers $\ge2$ need a further totally real inert-only 2-tower splitting;
heuristically thin, and a degree-7 search found no valid octic
[numerical]. Follow-up §6: the free layer is only a base change, and
successful outputs are points of the $r_0=0$ quotient
$X_{n,n-2}/(N_h\rtimes G)$ of the Joint Variety, so QC-tower **merges**
with that open quotient question (not a separate route).
[No Rational Columns](../../../Wall-Joint-No-Rational-Columns.md) [proof-review §1, exact mod p §2]:
that $r_0=0$ quotient is of general type for $6\le n\le20$; it dominates every $r_0\ge1$ variant, so
(RU) at $r_0=1,2$ now holds to $n=20$. All-$n$ break point (R0-C2): every alternating form vanishes on
column diagonals, and a proof needs one of order $\ge2$ there.
[Review 2026-12-31](../../../Wall-Review-2026-12-31.md): family constructions of the shifts are
**paused** as wall routes (all land on this node); the Scalar Norms target is the rational points
of $(R_{K/\mathbb Q}H_m)/\iota$, of general type for $m\ge8$ [proof-review]. What is needed is an
arithmetic source of sporadic points.
[Special Curves](../../../Wall-Special-Curves.md) [proof-review; exact checks] (2027-01-01): single non-covering
curves in $(R_{K/F_0}H_m)/\iota$ (direction 3 of the 12-31 directions note). Rational curves beyond the diagonal
exist on $H_m^{2m}/\iota$ for $g=C_m$ (Chebyshev exception to Pakovich) but lie in no $W_K$. Theorem E: a curve of
small genus relative to its degree has branch points generating the input's Galois closure. Theorem Q: curves of
gonality $\le10$ are $x$-determined for $n\ge11$. Theorem G: twists of curves with $S_n$-action have gonality
$\ge1+\sqrt{1+n!/168}$. Break point (SC-A): $x$-determined low-gonality curves branched at the input roots,
which lead back to $c'y^2=F(x)$. Engine-dominated curves untreated. Wall unchanged.

[Helper After Field](../../../Wall-Helper-After-Field.md) (2027-01-01): choosing the helper after the
field or the generator is legitimate at no test cost when its discriminant lies on solitary primes
(Lemma 1, Corollary 2) [proof-review], but for $n\ge7$ the 2-group helpers in each degree $m$ form a
variety of general type (Theorem 3 for a fixed generator [proof-review]; total space [heuristic]).
It merges with the expected count over all $m$ (directions note §1).

[Count Before Searching](../../../Wall-Count-Before-Searching.md) (2027-01-01) [heuristic, calibrated numerically]: sporadic points are **not expected**. Summed over every 2-group helper of every degree, every $\delta$, $R$ and bounded-degree base, the expected number of certificates for $K$ is $\asymp2^{\rho}\lambda(K)^{1-(n-1)(n-3)/2}\to0$; only a density-zero set of fields carries one. What survives is special curves, (SC) there §8: $\varphi\in K(C)\setminus\mathbb Q(C)$ on a curve $C/\mathbb Q$ of genus $\le1$ with $g\circ\varphi\in\mathbb Q(C)^\times K(C)^{\times2}$ [proof-review]. Direction 2 ([PR #35](https://github.com/jayyswan/ppt-lean/pull/35)) reduces to this count.

[Six Sections](../../../Wall-Six-Sections.md) [proof-review,
external logarithmic Miyaoka–Yau], [controls](../../../scripts/WALL_six_sections.mjs)
[exact] and [Moving Rectangles](../../../Wall-Moving-Rectangles.md)
[proof-review] **exclude** a nonconstant configuration with
infinitely many simultaneous square specializations in the
bounded-degree range of §1 on a rational or elliptic base.
Only one side of the array needs degree bounds in the parameter.
The field of all specialized witnesses after cancellation must
be fixed. This is a restriction on families, leaving isolated
arithmetic choices and the unrestricted moving-form bound open.

<!-- migrated from FRONTS/trinomial-and-PRC.md line 105 -->
