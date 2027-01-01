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
The universal parity target for $C_{2^r}$ with $R=\{2\}$ and
the split poles **fails** by [Dyadic Descent](../../../Wall-Dyadic-Descent.md).
Other polynomials, larger exceptional sets and simultaneous
variation remain available.

[Common Shifts §§1–3](../../../Wall-Common-Shifts.md) [proof-review]
relaxes this condition. Odd valuation of $g(a)$ at a new prime $p$ is
allowed when $a$ reduces to one common rational root of $\bar g$ at
every odd-index place over $p$; at unramified $p$ this is a gcd test,
and the multiplier may then carry arbitrarily many new primes. For
$g=C_m$ the conic family (3) is sufficient. Still missing: a
nonrational solution of (3), or any admissible $a$.
[Local controls](../../../scripts/WALL_common_shifts.mjs) [exact]
compare norm correction with 584,472 weighted arrays. Over
$\mathbb Z_5^5$ two valuation lists of five ones have opposite
verdicts when the residues change from common to mixed. The
ramified factor can meet a different shift to even order.

[Chebyshev Division](../../../Wall-Chebyshev-Division.md)
[proof-review, [exact controls](../../../scripts/WALL_chebyshev_division.mjs)]
**excludes** torsion, division of classes over solvable fields and
homomorphic transfers from products of abelian varieties each of
dimension below $m/4$, even in combination. On the original
$R=\{2\}$ test, norm and the bottom tests force just four rational
twists $\delta=\pm1,\pm2$. Conversely a nonrational argument on
one of them with the poles would suffice. Universal existence
is disproved above. With a further split
test $3\bmod4$, only the positive twists remain. The enlarged
common-shift rule still forces a rational twist, with no fixed
list. Every layer $d=4,8,\ldots,m$ on that twist has to gain
rank over $K$ on the simple Jacobian of
$\delta v^2=u C_{d/2}(u-2)$. Independent rank growth does
not produce compatible point coordinates as in §2 (4).
The curve of Global Factors (9) is different.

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
with the joint variety approach. Check the number of columns and
any common row factors before transferring a quotient result.

[Sign Rank](../../../Wall-Sign-Rank.md) [proof-review] **completes**
(R0-C2) and (RU-C2) for $n\ge6$ and exactly $m=n-2$ columns.
The determinant differential at signs separates the degrees
of a movable hub and the cofactor weights of the one column
of degree six. Top forms extend by an independent integration
argument. [Direct expansion](../../../scripts/WALL_sign_rank.mjs)
[exact mod p] handles $n=6,7,8$ at two primes. This supersedes the
diagonal-order proposal of [No Rational Columns](../../../Wall-Joint-No-Rational-Columns.md).
The full helper quotient and every subgroup quotient are of
general type. [Review §3](../../../Wall-Review-2026-12-31.md) needs
a scope qualification. This rules out **covering** families
of rational or elliptic curves. Proper subvarieties and points
remain possible. The review's pause on family constructions
stands. An arithmetic source of a point is missing.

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

<!-- migrated from FRONTS/trinomial-and-PRC.md line 164 -->
