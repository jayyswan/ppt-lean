# Front 5: Engines & PowerPoint Primitives (Verified Toolkit Inventory)

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

**Authoritative source of truth:** `Pptc/Defs.lean` + Jason's explicit scope rulings (Nov 19–Dec 10, 2026). **Never assume a curve or operation is drawable without verifying it here and in `Pptc/Defs.lean`.**

---

## 1. Verified Toolkit Rules (What Is Allowed in $P$)

### 1.1 Algebraic & Analytic Facts (1–7)
1. $P$ is a field containing $L = \mathbb{R} \cap \mathbb{Q}^{\mathrm{solv}}$ (`[Lean]`, `Pptc/Algebraic/Solvable/RealRoots.lean`).
2. Real roots of trinomials $x^D + ax + b$ ($a, b \in P$, any $D \ge 2$) lie in $P$ (`[Lean]`, `Pptc/Algebraic/Trinomial/Roots.lean`).
3. Real roots of every nonzero polynomial of degree $\le10$ over $P$ lie in $P$ ([AllDecics](../../../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean]).
4. Real roots of $x^D = c_3 x^3 + c_2 x^2 + c_1 x + c_0$ ($D > 3$, 4 $P$-dials; and $x^D = \text{quartic}$ via `T1`).
5. Bézier $\times$ Bézier: $U(t)^3 + \lambda U(t)^2 + V(t)^2 = 0$ (degree 9, 8 dials, 1 condition; locus $Z_K$ of degree 108).
6. Fact-6 decics (12 parameters; parked).
7. **Chebyshev trinomials:** $T_p(x) + a T_q(x) + c = 0$ — **real roots in $[-1, 1]$ ONLY** (corrected in `S102.1` audit; automatic for $r \ge 5$ by `S102.2`, final after Dec 6 ruling that catenary is not constructible). Generalized by **Engine S (`T7`)**: $A\cos p\theta + B\sin p\theta + C\cos q\theta + D\sin q\theta + E = 0$, read via $t = \tan(\theta/2)$ (4 $P$-dials; degree $2p$, or $2p-1$ with root at $\theta = \pi$; all roots real when $(|C|+|D|+|E|)^2 < A^2+B^2$).

### 1.2 Curve & Geometric Rules (1–8, Jason Nov 20 – Dec 1)
1. **Any $P$-affine map** on any constructible curve (full $\mathrm{GL}_2(P) \ltimes P^2$, verified from integer-degree rotations + axis scalings in `scripts/shear91.py` `[exact]`).
2. **All $P$-polynomial graphs of degree $\le6$** [Lean constructor] (`Pptc/Defs.lean`, `poly_graph`, commit `0c0cf1d`). Supersedes the old restriction on coefficients. See §5 for the UI basis.
3. **Any two constructible curves may be crossed** (`inter_x`, `inter_y`, with `restrict` to compact rational/$P$ intervals).
4. **General cubic Béziers with $P$-constructible control points** (`cubic_bezier`, degree $\le 3$; closure is an affine image of $y^2 = x^2(x \pm 1)$ or cusp, 6 parameters, no intrinsic invariant).
5. **$P$ is closed under $\exp, \log, \sin, \cos, \tan$** and their inverses on real domains.
6. **Power curves $y = c \cdot x^{p/q}$** for any rational exponent $p/q \in \mathbb{Q}$ and $c \in P$.
7. Created on $x \ge 0$ **including the origin** (restriction applies at creation only; reflections give all real branches; the cusp $(0,0)$ is a $P$-point on every power curve).
8. **Arc-length tracing and measuring** on any drawable curve between $P$-points (use only when a construction needs it; do not steer research toward arc lengths).
9. **Offsets** of any drawable curve at any $P$-distance (including genus-1 curves like ellipse offsets and parabola offsets; PH cubic Bézier offset gives a rational quintic curve!).
10. **Text-warp curves (`Pptc/Shapes/BilinearWarp.lean` `[Lean]`):** rational quartics including **genuine eggs** ($a^2(D(x)-2y)^2 = D(x)^2 x(2a-x)$, 5 $P$-parameters) and **piriforms**.

---

### 1.3. Measuring and prescribing power-curve lengths (2026-12-27 UTC)

* [Power inversion §§1–2](../../../generalization/POWER-INVERSION.md)
  [proof-review, exact]. For the normalized affine power of exponent
  $1+1/n$, $n$ a positive integer, the logarithm vanishes exactly
  at the Legendre critical points $P_n'(c)=0$. This corrects the
  arbitrary-shear parity claim in [R1 §5.6](../../../offset-inversion/R1-whewell-base.md).
  Nonintegral inverse exponent parameters give transcendental lengths
  between distinct algebraic points. See §1 for normalization.
* For a nonzero critical point $c\in P$, use (7) of that note and
  `arc_of_length` followed by `box_xmax` for **all** real solutions
  of $(1+2ct+t^2)^3B_n(t)^2=h$ with $h\in P$. The equation has degree
  $2n+2$. Preparation through $n=22$ uses [AllDecics](../../../../Pptc/Algebraic/Decic/AllDecics.lean)
  [Lean]. [§3 and (8)](../../../generalization/POWER-INVERSION.md)
  [proof-review, exact mod p] give a degree-920 width with an
  $S_{46}$ section. [Replay](../../../generalization/scripts/power_inversion.py).
* [Legendre inverse trees §§1–3](../../../generalization/LEGENDRE-TREES.md)
  [proof-review, exact, exact mod p]. At zero shear and $n=2m$ use
  $w=\sqrt{1+T^2}$. Invert the odd polynomial $g(0)=0$,
  $g'(w)=w^2(w^2-1)^{m-1}$ on $w\ge1$ or $w\le-1$. For every odd
  $d=2m+1\ge5$ a fixed rational choice gives successive widths of
  degree $d^k$ over $\mathbb Q$. At $n=22$ the nonzero shear gives
  $20\cdot46^k$. [§4](../../../generalization/LEGENDRE-TREES.md)
  gives sharp parallel degree and nonreal pair bounds for algebraic
  replacements. §5 excludes the next shears from the specified
  pooled towers only. [Zero replay](../../../generalization/scripts/legendre_zero.py)
  and [nonzero replay](../../../generalization/scripts/legendre_trees.py).
* [Power periods](../../../generalization/POWER-PERIODS.md)
  [proof-review, exact]. In the forward direction, $y=x^{p+1}$
  gives lengths of least genus $(p-1)/2$ for any odd prime $p$
  in the linear comparison of §0. Sheared powers give the Legendre
  function and derivative for rational degree on $(-1,1)$ and
  period matrices on a family in every genus.
  [Replay](../../../generalization/scripts/power_periods.py).
  These are claims about the full toolkit. No general polynomial
  degree bound changes.

### 1.4. Preparing nonzero shears (2026-12-27 UTC)

* [Lines §§1–7](../../../generalization/SHEAR-LINES.md)
  (2026-12-28) [proof-review, exact, exact mod p]. On eleven
  distinct real inputs, existence of a real quadratic
  parametrization of a line in the first three odd traces
  suffices, including a spare. The same holds for unpadded
  cubics. The circle construction solves the three frequencies
  $11,7,3$ with arbitrary amplitudes and phases. On twelve
  slots a central cubic gives a trinomial septic then the
  sextic graph and cubic Bézier. Hidden families in degrees
  eleven and twelve include totally real symmetric examples.
  [Replay](../../../generalization/scripts/shear_lines.py).
* [Lines §§8–10](../../../generalization/SHEAR-LINES.md)
  [proof-review, exact mod p, interval]. The rational circle
  coordinate $z$ with vanishing moments at $\pm1,\pm3,\pm5$
  needs degree at least three on both critical square inputs.
  Cubics work over real algebraic auxiliary data. Preparing
  the six real coefficients is open. A separate nine-dimensional
  family permits rational recovery at degree two. [Polynomial
  test](../../../generalization/scripts/shear_quadratic.py),
  [rational test](../../../generalization/scripts/shear_rational.py),
  [interval boxes](../../../generalization/scripts/shear_cubic_map.py).
* [Rational shears](../../../generalization/SHEAR-BYPASS.md)
  [proof-review, exact, exact mod p]. A slope-one shear and
  a vertical offset crossing on $x^{1+1/n}$ give all real
  solutions of $t^{2n}(1+(1+t)^2)=d^2(1+t)^2$. For 23 and
  24 take $d=2^{n+1}$ for $S_{48},S_{50}$. Uniform rational
  iterations (§3) give degree $(2n+2)^j$ and $4^j$ real
  conjugates, or $6^j$ with the horizontal cut on the preceding
  exponent. §5 gives a length-only alternative in degree 48.
  These are different equations from the critical-shear length.
  [Replay](../../../generalization/scripts/shear_bypass.py).
* [Elliptic multiples](../../Wall-Elliptic-Multiples.md)
  [proof-review, external input in §4]. At 23 and 24 the
  initial two elliptic shifts permit only finitely many successes
  of joint degree through 31 on a fixed sequence of multiples
  of the rank-gain point, even varying the new shift and field.
  This includes the proposed degree-six character test.
* [Legendre shears §§5–6](../../../generalization/LEGENDRE-SHEARS.md)
  [proof-review, exact, exact mod p]. For every separable degree-eleven
  or degree-twelve input with real roots, construct a plane with
  $p_1=p_3=0$ using real steps bounded by $3,6,4,4,3$. On it
  $p_5=p_7=0$ has 35 simple solutions with exactly one real.
  **If** that one root is available, a cubic Bézier against a sextic
  gives all the roots in the real slots. Applies to the critical
  squares at 23–26. The auxiliary group can be $S_{35}$ even over
  the prepared number field. The degree-35 zero-shear inverse is
  not a fractional linear match on the indicated open sets.
  [Planes](../../../generalization/scripts/shear_planes.py) and
  [groups](../../../generalization/scripts/shear_plane_groups.py).
* [Shear offsets](../../../generalization/SHEAR-OFFSETS.md)
  [proof-review, exact, exact mod p]. For totally real input of
  degree $d\ge5$, $d-2$ parallel equations of degree at most
  $2^{d-2}-1$ with one real root each suffice via offset crossings.
  At 23 and 24 the eighteen specified equations have group $S_{511}$
  with independent alternating actions. Acquiring them is open.
* [Mutual graphs §§1–5](../../../generalization/MUTUAL-GRAPHS.md)
  [proof-review, exact, exact mod p]. A branch of two sextic graphs
  through the eleven squares exists over algebraic auxiliary data.
  Freezing the rational seed instead gives actual drawings at 23
  and 24 with arbitrary precision, never exact at the specified
  settings. [Replay](../../../generalization/scripts/legendre_crossings.py).
  [Legendre shears §§1–4](../../../generalization/LEGENDRE-SHEARS.md)
  excludes short natural-coordinate equations and preparation of
  six specific trace sections in the restricted towers there.
  Exact preparation in $P$ remains open.

### 1.5. Wave diagonals and affine offset lengths (2026-12-28 UTC)

* [Wave §§1–2](../../../generalization/WAVE-ACQUISITION.md)
  [proof-review, exact]. Measure the fixed guide first. The
  lower-right triangle gives slope $q-\ell\sqrt{1+q^2}$, with
  the opposite sheet by changing preset and reflecting. After
  any finite list of affine offsets a vertical cut in the
  original frame loses the integral. A circle recovers the
  last normal even at a cusp, then all displacements are known.
* [Wave §§3–4](../../../generalization/WAVE-ACQUISITION.md)
  [proof-review, exact, exact mod p]. A sextic in the unknown
  center recovers every noncentered single-offset norm of degree
  twelve up to square roots. Generically, gcds give the center
  in both degrees and the omitted slot in degree eleven by
  rational operations. Require the handle test
  and root interval. [Replay](../../../generalization/scripts/wave_acquisition.py)
  includes totally real symmetric examples, the depth-two
  identity and the failure at 23 and 24 with this coordinate.
* [Cancellation](../../../generalization/OFFSET-LENGTH-CANCELLATION.md)
  [proof-review, exact]. In all the base classes listed there
  the signed length of an affine offset sequence can have an
  algebraic primitive only after all net displacements cancel
  (include a starting ellipse as a displacement). This leaves
  special inverse values open. Two normalized polynomial slopes
  correct the universal genus claim of R1 §4. Their squared
  length inverses cost only a quartic or sextic and a square
  root. [Replay](../../../generalization/scripts/offset_length_cancellation.py).

### 1.6. Rotated ellipses and two length guides (2026-12-28 UTC)

* [Paired lengths §§9–10](../../../generalization/PAIRED-LENGTHS.md)
  [proof-review, exact]. For one eccentricity and any finite
  list of orientations, add the support points with signed weights
  by affine offsets of a guarded circle. Jacobi addition to first
  order in the elliptic parameter supplies a period mark. Box the
  marked arc and its unit offset to recover the normal. This needs
  no snapping or crossing readout. Theorem 7 solves for all weights
  and levels of (8) over an available number field for a fixed
  target and orientations. [Replay](../../../generalization/scripts/paired_lengths.py)
  checks the addition and linear recovery, not the general height search.
* [§§3–6](../../../generalization/PAIRED-LENGTHS.md) [proof-review, exact].
  The Wave with centered slope $(2t^2-1)/\sqrt3$ and the Warp Down
  ellipse with squared eccentricity $1/9$ have matching lengths up
  to scale and an explicit algebraic correction. The preset settings
  fit. No affine offset sequence automatically aligns their abscissae
  along the elliptic correspondence.

### 1.7. Choosing the settings from a polynomial (2026-12-28 UTC)

* [Orientation search §§1–5, 8](../../../generalization/ORIENTATION-SEARCH.md)
  [proof-review]. For $A_n,S_n$ targets of degree at least eleven,
  allow arbitrary axis ratio in a fixed available number field
  $F$, doubled rotations in $F(i)$, projective changes over $F$,
  any number of offsets, and solvable weights and references.
  Existence of (1) is decidable on paper using external effective
  Vojta. A separate fixed-phase test for finite cyclotomic recipes
  works without it. Read the normal as in §1.6 and invert the
  chosen projectivity by field operations.
* [Rational coefficient filter](../../../generalization/scripts/orientation_filter.py)
  [exact]. Given $f,r$ and a list of rational doubled unit directions,
  call `orientation_graph`. An unmarked vertex with no edge within
  that list cannot be used with nonzero net weight in this scope.
  A surviving edge only certifies a square in the quotient up to
  scalar. [Sign checks](../../../generalization/scripts/orientation_search.py)
  and [projective checks](../../../generalization/scripts/projective_orientation.py)
  [exact]. No implementation of the full height searches.
* [Worked run §9](../../../generalization/ORIENTATION-SEARCH.md)
  [exact, exact mod p, proof-review]. For the Legendre critical
  squares at 23 and 24 with $r=1/2$ and multiples of $45^\circ$,
  the filter excludes all ten possibilities at each input. The
  [run](../../../generalization/scripts/orientation_run.py) checks
  the same failures independently modulo 101 and 191 respectively.
  See §9.1 for congruence lifts. Other settings remain open.
* [Positive runs](../../../generalization/ELLIPSE-ROUNDTRIP.md)
  [proof-review, exact, numerical]. The [replay](../../../generalization/scripts/ellipse_roundtrip.py)
  selects weights, reference arcs and corrections for a quadratic
  and a quartic. The simulation receives no target, marks the
  computed length, and reads the slope by two boxes. Both controls
  fail without the correction. Only a finite search using
  rational squared sine product is implemented here. This extra
  test limits the examples to degree at most four.

### 1.8. Exact limit on two moving directions (2026-12-28 UTC)

* [Two ellipses §§1–3](../../../generalization/TWO-ELLIPSE-BOUND.md)
  [proof-review]. Fixing the elliptic sum leaves a rational error
  on an elliptic curve of degree at most $a^2+b^2$ for unequal
  primitive weight magnitudes. At $1:3$ this costs at most ten
  followed by a quadratic after elliptic division. The
  [replay](../../../generalization/scripts/two_ellipse_bound.py)
  [exact] verifies a degree-ten error map. Its fibre alone is
  not a drawing.
* [§§4–7](../../../generalization/TWO-ELLIPSE-BOUND.md)
  [proof-review]. For any weights, algebraic phases and the
  permitted levels in that note, at most ten real conjugates
  of an $A_n,S_n$ target of degree $n\ge11$ can survive a
  two-direction mark. This applies to a common eccentricity
  with prior data as specified, including arbitrary projective
  preprocessing. See §1.9 for the complex bound.

### 1.9. Degree of an algebraic length endpoint (2026-12-28 UTC)

* [Algebraic length bound §§1–4.1](../../../generalization/ALGEBRAIC-LENGTH-BOUND.md)
  [proof-review]. Equation (2) counts all conjugates for a
  differential with at least one pole of order two or higher.
  It allows logarithms, periods and reference arcs with the
  known data in (1). At most 1,672 for a single unoffset
  polynomial graph through degree six and 16,600 for three
  noncircular ellipse metrics. §4.1 includes polynomial
  parametrizations followed by affine offsets.
* §§5–7 [proof-review, exact]. At the identity reference with
  nonsquare normalization, even weight sum obstructs the
  proposed rotation and odd sum requires zero correction.
  Each square class of active terms separately gives a degree
  bound. [Replay](../../../generalization/scripts/algebraic_length_bound.py)
  checks both parities, the cocycle, pole orders, critical
  correspondence algebra and sign projection. No algebraic
  acquisition claim for transcendental phases or degree eleven.

### 1.10. A homogeneous line cut with a shared radical (2026-12-29 UTC)

* [Projective offsets §§2–4,6](../../Wall-Projective-Offsets.md)
  [proof-review, exact mod p]. The half product in (1) permits
  simultaneous sign reversal. For $k\ge6$ recover a degree-$k$
  centre equation and two interpolants from a general member
  of the specified factor loci. Check positivity and centre
  availability. Draw from a cropped lower circle, using the
  signed offsets $-a_i$ in the inverse frames and $+G$ last.
  The vertical axis and a circle on the predecessor read the
  slope. No length or new primitive. [Replay](../../scripts/WALL_projective_real.py)
  [exact] certifies both singleton intersections in 192 rows.
* [Level 13 crossings](../../../beyond-octics/Level13-crossings.md)
  [exact, proof-review]. A cubic Bézier against a quintic with
  one spare fails in the direct and generic Weber coordinates.
  A moving quartic spare against a sextic remains untested.

### 1.11. Recovering a change before the drawing (2026-12-29 UTC)

[Offset hypersurface §§3–5](../../Wall-Offset-Hypersurface.md)
[proof-review]. A fixed rational line of weights on
$1+\lceil\log_2 n\rceil$ metrics suffices for the scalar
reduction with $y=A(x)/(x-u)$ in the input algebra.
The polynomial $A$ is computed in that algebra. It need
never be drawn. Use §1.10 on the factor of the offset product
and evaluate the inverse polynomial by field operations.
The scalar from (7) is still required. [Real replay](../../scripts/WALL_offset_single_pole.py)
[exact] uses the separate §7 shortcut on a squared input.

### 1.12. Recovering the forward rational function (2026-12-29 UTC)

[Inverse hypersurface §§1–5](../../Wall-Offset-Inverse-Hypersurface.md)
[proof-review, exact mod p]. With $x=A(y)/B(y)$, recover
the weights and both polynomials by (3a) on the generic
open. Use §1.10 to read $y$, then evaluate the quotient by
field operations. The degree of the map can grow almost as
$n/2$. The [replay](../../scripts/WALL_offset_inverse_hypersurface.py)
uses nine possible weight points and rational reconstruction
over a finite field. It does not run the general elimination.

### 1.13. Preliminary transformations for prescribed inputs (2026-12-29 UTC)

[Iterated preliminary §§1–5](../../Wall-Iterated-Preliminary.md)
[proof-review]. Iterate $(t^2-1)^2/(4t(t^2+1))$ in the input
algebra after a shift and rescaling. A single shift, or a
final quadratic coefficient after a rational start, can force
the good part of the fixed offset hypersurface. The elliptic
torus argument only proves existence. No elliptic division is
used. [Quadratic preliminary §§1–6](../../Wall-Quadratic-Preliminary.md)
[proof-review] instead takes $X+\lambda X^2$ directly with
$4n+4$ fixed metrics and an input-dependent rational weight
line or plane. Both need one available scalar before §1.10.
The [mixed](../../scripts/WALL_iterated_preliminary.py) and
[totally real](../../scripts/WALL_quadratic_preliminary.py)
replays [exact, interval] certify local systems only.

### 1.14. Acquiring a linear factor after rational duplication (2026-12-29 UTC)

[Available factors §§3–7](../../Wall-Available-Factors.md)
[proof-review]. The ratio $S=w_1/w_2$ belongs to the
slope algebra by weight differentiation. Squaring after
duplication acts by the homogeneous pair in (2).
With a translation the quadratic coefficient cancelling
the signed term is rational. Equation (8) extracts the
settings on the regular isolated locus. Use §1.10 and
two power basis inversions. The [decoder](../../scripts/WALL_available_factors.py)
[exact, exact mod p] implements (9) on a grid. No general
implicit solver is assumed as a drawable primitive.

### 1.15. One norm supplies all ratios (2026-12-29 UTC)

[Global factors §§7–8](../../Wall-Global-Factors.md)
[proof-review]. A rational square in (11) supplies
$v_j^2=(1+jut^2)/(1+ut^2)$ inside the actual rational
input algebra. From the linear dependence of $t/v_j$
use metrics $Y^2+1/(ju)$ and weights $c_j/\sqrt{ju}$
with the signed vertical cut of §1.10. Isolated zeros
suffice. The affine inverse recovers the original roots.
Equation (13) gives a second option via cyclic conjugates.
The [exact replay](../../scripts/WALL_global_factors.py)
checks the signed endpoint on a separate four-metric
control. The required global point is not a primitive.

[Relative Offsets §§2–5](../../Wall-Relative-Offsets.md)
[proof-review, [exact controls](../../scripts/WALL_relative_offsets.mjs)]
allows either sign of real shift. For $n+1$ finite shifts take
$s^2=(a-l)/(h-a)$ with a rational interval isolating the
chosen slot from all shifts. The factor $s$ is common in the
vertical equation. The dependence is computed in the original
degree-$n$ algebra even when $s$ has degree $2n$. Use §1.10
and recover $a=(hs^2+l)/(1+s^2)$. The shorter count in §3
uses the separate Nearby Poles theorem.

[Scalar Norms §1](../../Wall-Scalar-Norms.md) [proof-review]
fixes $n-1$ or more real shifts in advance for odd totally
real symmetric inputs. After the norm and local tests,
send the two shifts bounding the chosen real slot to zero
and infinity. For $s=\sqrt{M(a)}$ the other $n-3$ give
positive definite forms with witnesses in $L(s)$. Apply
[Nearby Poles Theorem 1](../../Wall-Nearby-Poles.md)
[proof-audited], invert $M$ on $s^2$ and evaluate the
inverse power basis. Finding $a$ is still required.

### 1.16. Modular forms at a constructible real invariant (2026-12-29 UTC)

[Modular values §§2–6](../../../generalization/MODULAR-VALUES.md)
[proof-review]. At $j(\tau)\in P$, two torsion coordinates separate
the signed level structures up to overall sign. Weighted traces give
values and derivatives in $P(i)$ for holomorphic integral-weight
forms with constructible Fourier expansions at all cusps and levels
supported on $2,3,5,7,11$. At CM all levels work. Includes theta
values and all derivatives at the corresponding torsion arguments.
[Checks](../../../generalization/scripts/modular_values.mjs) [exact,
numerical]. At 13 the Lambert series (2) for $a=1$ remains open.
[Review §2](../../../generalization/CONSTANTTERM.md) [proof-review]
gives a coefficient test at almost all primes for algebraicity of
the primitive of a polynomial square root.

### 1.17. Random-construction explorer (2027-01-01 UTC)

* [Explorer pilot](../../Explorer-Pilot-2027-01-01.md) [numerical, evidence only].
  Random depth-≤3 chains of the `Defs.lean` constructors with small rational
  settings: 7,724 outputs that passed through a transcendental step, 151 of
  them algebraic (degree ≤ 8, height ≤ 10⁴), all catalogued collapses (lines,
  PH cubics, semicubical parabola, algebraic box endpoints, rational 2^x
  crossings, a reused length). Consistent with
  [Toolkit Escape](../../Wall-Toolkit-Escape.md) Thms A, C, also in Thm C's
  gaps. Blind random search is paused.
* Targeted run ([Explorer pilot §6](../../Explorer-Pilot-2027-01-01.md))
  [numerical, evidence only]: k/ℓ fractions and remainder-cancelling
  combinations of perimeters walked on offset-then-stretch words of an
  ellipse (node (BP) of Toolkit Escape §6). 3,077 walks, exact height-free
  test for landings on torsion translates of each curve E_M of the word: no
  landing except circles, central or axis symmetry and the identity
  Per_d = Per_0 + 2π|d|. Scope: words of ≤ 4 operations, ℓ ≤ 5.

### 1.18. Rational Kernels at singular points (2027-01-01 UTC)

[Partner Nodes §§2–6](../../Wall-Partner-Nodes.md) [proof-review,
exact certificates] reads any two real lifts of a pure offset sum
by drawing the signed branches separately. A mixed quadratic
slope defeats the axis conclusion of Partners Proposition 11.2
([correction](../CLAIMS/retractions/2027-01-01-rational-kernels-node-parity.md)).
Twelve tangent-plane steps give eight columns for both a node
outside the multiquadratic case and a four-branch point. These
targets are solvable.

For diagonal pure sums, split the two drawings by square class
over $K(X,s/t)$, including at singular points. In a single group
with independent first classes, full first point field, distinct
images and natural group containing $A_N$ over the setting field
in degree $N\ge5$, the largest class of shifts over $K(s^2)$
grows without bound with $N$, even at unbounded branch count.
[Partner Translates](../../Wall-Partner-Translates.md) [proof-review]
also excludes smooth rational partners from the indicated power
and bounded rational bases for $k\ge15$ independent terms.
The unresolved step is producing shifts and weights for a
prescribed input in growing degree. The quartic interpolation
does not do this. [Audit request](../IDEAS/2027-01-01-partner-nodes-audit.md).

### 1.19. Dependent shifts in the circle construction (2027-01-01 UTC)

[Matched Pair](../../Wall-Partner-Matched-Pair.md) [proof-review].
At a centered axis-aligned ellipse crossing the absence of a
pair with square ratio over $K(t^2)$ forces $[K(t^2):K]\le3$.
Towers of such isolated steps and square roots remain solvable.
This permits dependencies of arbitrarily many other signs.

One matched pair gives an exact averaged equation for every
prescribed input of degree at least three. The coefficients
are accessible. The actual signs still fail [exact control in
§5]. **Abandoned** linear-size repairs with just the pair
$1,4$ matched and the other shifts between them. Under §4.2's
conjugate hypothesis, positive quadrature and the sign equations
force $\Omega(N^2)$ extra shifts for $N$ slots. This leaves
several matched classes and general two-slope crossings open.
[Audit](../IDEAS/2027-01-01-matched-pair-audit.md).

---

### 1.20. Two classes and recovery from coefficients (2027-01-01 UTC)

[Hidden Crossings §§2–3](../../Wall-Hidden-Crossings.md)
[proof-review]. A nonidentity product class on $v$ shifts with
$r$ components forces degree at most $v2^{v-r-2}$. Two pairs
alone give at most eight. Two larger blocks can hit the unit
circle at a prescribed quintic generator of degree five over
the settings. [Replay](../../scripts/WALL_two_class_circle.py)
[interval] checks both signs and the guarded construction on
the separate 22-shift example. **Paused** independent interpolation
of both coordinates. No saving in square witnesses yet.

§§4–7 [proof-review, [exact checks](../../scripts/WALL_hidden_crossings.py)].
The failed degree-eleven sign test has a direct power crossing.
For a degree-$n$ factor of an $s$-term binary form of degree
$n+b$ in hidden linear coordinates, both endpoints present,
$n>2sb+(2s-1)(2s-2)$ forces the two poles to descend as a pair.
The supported power or Engine S crossing is then recoverable in
the respective real types of §5. This includes special totally
real $S_\ell$ families for every prime $\ell>82$. The support
assumption remains restrictive. [Audit](../IDEAS/2027-01-01-hidden-crossings-audit.md).

---

### 1.21. Nonlinear changes into two sines (2027-01-01 UTC)

[Sine Generators §4](../../Wall-Sine-Generators.md) [proof-review].
For the quadratic images (5)–(6) the first two Newton sums recover
the settings through a quartic, then (8) filters candidates.
[Exact replay](../../scripts/WALL_sine_generators.py) of a degree-83
image gives a linear gcd using a third sum. The example has no
five-term linear fractional presentation with up to nine extra
degrees. The field is unchanged. §§3,5 recover general hidden
maps only with their degree and symmetry hypotheses.

§6 [proof-review] excludes bounded coefficient degrees for
arbitrary forward generators uniformly. **Abandoned** as a
universal strategy on totally real inputs of fixed degree
$n\ge83$ the one five-term equation on the full orbit with
degree-ten number-field preparations and either bounded length
or bounded frequency. The obstruction leaves unrestricted
preparations and the squarefree-discriminant target open.
[Audit](../IDEAS/2027-01-01-sine-generators-audit.md).

---

### 1.22. Two sine frequencies without a frequency cap (2027-01-01 UTC)

[Sine Ramification](../../Wall-Sine-Ramification.md) [proof-review].
**Closed in scope** the simultaneous growth possibility of §1.21
for support $0,\pm m,\pm n$ up to translation. For each fixed
number-field step bound, in every sufficiently large degree some
totally real $S_N$ inputs have no such separating generator on
the whole orbit. Tower length and frequencies can both be arbitrary.
The proof counts distinct prime inertia orbits on a bidegree-$(2,2)$
curve. One orbit alone can survive [exact
checks](../../scripts/WALL_sine_ramification.py).

Repeated sparse steps require additional ramification over
the target on the §8 examples. Large preliminary radicals can
already incur it. No decision for arbitrary $P$ preparations,
arbitrary five exponents without bounds, or the squarefree
target. [Audit](../IDEAS/2027-01-01-sine-ramification-audit.md).

---

### 1.23. High phase extraction and successive crossings (2027-01-01 UTC)

[Radical Sine §§2–4](../../Wall-Radical-Sine.md) [proof-review].
For $aF^M+\bar a\bar F^M$ with coprime forms, zero
multiplicities $m,1$ and $M\ge12$, $m\ge2$, a linear
system with 18 unknowns and two quadratic factors recovers
the settings. An $M$th phase and one two-sine crossing
give the prescribed real root. The totally real irreducible
examples have an intermediate field of degree $M$. They
escape the five-term fractional linear chart with fewer
than $N-20$ extra degrees. [Exact recovery](../../scripts/WALL_radical_sine.py).
On some symmetric inputs §§5–6 require unbounded joint
coefficient span for a generator on the entire orbit, even
when the individual scalars are arbitrary complex numbers.
This last part uses the analytic argument of §1.22.

[Wild Sine](../../Wall-Wild-Sine.md) [proof-review] independently
**closes bounded rounds** of (1) from rational settings, even
with all powers of the previous elements, arbitrary extra
fields obtained by the rules, and arbitrarily many bounded-degree
steps between rounds. Wild inertia has derived length at most
15 per two-sine round at $p>23$. There is also a uniform bound
for any fixed bidegree in two unrestricted powers. This includes
a rational power law against a bounded-degree curve with
nonzero substitution. [Exact checks](../../scripts/WALL_wild_sine.py)
and [audit request](../IDEAS/2027-01-01-radical-sine-audit.md).
No bound here for starting with all of $L$, unboundedly many
rounds or arbitrary $P$ primitives.

### 1.24. The settings variety of one sine crossing (2027-01-01 UTC)

[Sine Settings Variety](../../Wall-Sine-Settings-Variety.md)
and [Way Around](../../Wall-Sine-Way-Around.md) reviewed in
[Audit §§2–4,7](../../Audit-Sine-Settings.md) [proof-review].
The dimension-four marked variety is ruled by scaling.
**Superseded** the proposed general-type obstruction. (Can5)
is false, even though the singular five-root model has big
canonical class. See the [correction](../CLAIMS/retractions/2027-01-02-sine-settings-canonical.md).
For moving ratios on a twist with alternating action,
$p\le224672\,\mathrm{gon}(D)$ regardless of determinant
cancellations. For primitive rational settings an odd
field discriminant forces degree at most 34 in the real
half-angle coordinate. Arbitrary base change remains open.

### 1.25. A quadratic readout on the squarefree target (2027-01-02 UTC)

[Adjacent Chebyshev crossings](../CLAIMS/adjacent-chebyshev-crossings.md)
[proof-review]. For every $n\ge5$ a subfamily of
$A C_n+B C_{n-1}$ gives infinitely many totally real $S_n$
fields with odd squarefree field discriminant. The settings
for a hidden $x^2+\lambda x$ are recovered from two traces
and checked by a norm. Inversion pairs the lifts. Above
degree 34 the half-angle is necessarily quadratic over the
answer. [Exact replay](../../scripts/WALL_audit_sine_settings.py)
at degree 36. Arbitrary prescribed fields are open.
[Review request](../IDEAS/2027-01-02-sine-settings-audit.md).

---

### 1.26. Paired readouts on a prescribed field (2027-01-02 UTC)

[Paired Readouts](../../Wall-Paired-Readouts.md) [proof-review].
For $n\ge53$ with odd squarefree field discriminant, a degree-two
rational readout on the full $2n$ roots at coprime frequencies
$n,q$ forces inverse pairs up to a phase. A rational Dickson
generator is necessary and sufficient with the real conditions
in §2. [Exact checks](../../scripts/WALL_paired_readouts.py)
recover the hidden adjacent chart using 12 columns. The split-at-2
class excludes **every** choice of such a generator for $n>63$.
See [descent](../CLAIMS/paired-readout-descent.md).

For larger fixed readout degree and linear frequency growth the
[asymptotic exclusion](../CLAIMS/paired-readout-extra-roots.md)
also allows unused roots, subject to the earlier §1.21 proof.
Choosing a generator over an enlarged base with an unbounded
readout back to the original field remains open. §7 excludes
bounded-gonality motion asymptotically on the stated alternating
twists even with unordered pairs. [Audit request](../IDEAS/2027-01-02-paired-readouts-audit.md).

### 1.27. Paired auxiliaries and arbitrary frequencies (2027-01-02 UTC)

[Paired Auxiliaries](../../Wall-Paired-Auxiliaries.md) [proof-review],
[checks](../../scripts/WALL_paired_auxiliaries.py) [exact].
For a degree-$n$ field split at 2, a degree-$r$ rational
readout on a rational generator needs
$n\le128r(1+\lceil\log_2(2r)\rceil)$ at **any** frequencies.
This supersedes the growth restriction of §1.26 on these
fields. In a quadratic extension of the input over settings
preserving its degree, consider the quadratic for the two lifts.
If its coefficients are polynomials of degree $m\ge1$
in any rational generator up to common scaling, then
$n\le96(12m-2)$ even with arbitrary arithmetic recovery.
See [coefficient spaces](../CLAIMS/paired-coefficient-spaces.md).

[Radical order](../CLAIMS/paired-auxiliaries.md) rules out
odd radical towers for sufficiently large split inputs.
With one further parallel round of unrestricted radicals,
full use still fails in infinitely many degrees.
Reversing the order can pass the dyadic test. Even
[genuine crossings](../CLAIMS/paired-local-matching.md)
matching any finite list of places over a solvable
preparation can miss the global input. Dense quadratic
factors with the prescribed global action remain open.
[Audit request](../IDEAS/2027-01-02-paired-auxiliaries-audit.md).

### 1.28. First entry and the second crossing (2027-01-02 UTC)

[Disjoint Entry](../CLAIMS/disjoint-entry-degrees.md) [proof-review]
forces an actual input root at a first entry of degree
below $\binom n2$ for $n\ge9$. At degree $2n$ factorization
over the formal input algebra tests for the pair without
a bound on readout degree. [Paired Heights](../CLAIMS/paired-height-gap.md)
[proof-review] imposes linear logarithmic height on
cyclotomic settings at bounded relative degree for split-at-2
inputs. Unbounded height remains available.

[Review of PR 43](../../Audit-Golden-Slice.md). The trace
form holds [proof-audited]. See [scope corrections](../CLAIMS/retractions/2027-01-02-golden-slice-scope.md)
and [independent replay](../../scripts/CHECK_golden_certificates.py)
[exact, interval]. [Specialization](../CLAIMS/golden-specialization.md)
[proof-review] on the first ordered cover excludes direct
half-angles in the indicated dyadic case. A paired slice
must already specialize to a cosine generator or a reciprocal
trinomial over cyclotomic constants, possibly nonreal.
[Polynomial conics](../CLAIMS/golden-polynomial-conics.md)
are excluded [proof-review]. The general real paired
construction remains open. [Audit request](../IDEAS/2027-01-02-golden-review-audit.md).

### 1.29. Reading a prescribed root with real settings (2027-01-02 UTC)

[Real Fibre](../CLAIMS/real-fibre.md) [proof-review] gives a
specified real level for every real first coefficient of
the adjacent cosine slice. Two roots are known and the
remaining degree is $l-2$. A supplied moving generator
specializes there, including at collisions, and gives
every label of the totally real input.

With only a complex value over solvable constants,
[small rational degree](../CLAIMS/real-fibre-degree.md)
forces real cosine settings for $n>80d$. Independently,
[power readouts](../CLAIMS/chebyshev-power-readout.md)
descend for all exponents [proof-review].
The [recognizer](../../scripts/RECOGNIZE_real_fibre.py)
recovers settings and crops from input coefficients
in that class. [Replay](../../scripts/WALL_real_fibre.py)
[exact, interval]. Arbitrary complex generators and
the existence of a moving formula with general settings remain open.
[Audit request](../IDEAS/2027-01-02-real-fibre-audit.md).

### 1.30. Two inertia cycles and an offset construction (2027-01-02 UTC)

[Inertia Cycles](../CLAIMS/inertia-cycles.md) [proof-review]
excludes a universal full-degree cosine formula over
abelian constants even after adjoining all branches of
monic first covers in the same parameter. The 5- and
7-cycle test is sharp at twelve. With unused roots and
multiple steps, the [product of frequencies](../CLAIMS/inertia-frequency-product.md)
must grow exponentially on some families. A single high
radical can absorb all the prescribed tame indices.

[Isolated offset cycles](../CLAIMS/isolated-offset-cycles.md)
[proof-review] gives an unbounded family outside that
cosine prescription with an actual offset readout.
[Replay](../../scripts/WALL_inertia_cycles.py) [exact]
checks the degree-12 boundary and degree-448 offset chain.
Global acquisition after input-dependent preparation
is open. [Audit request](../IDEAS/2027-01-02-inertia-cycles-audit.md).

### 1.31. Using cosines to supply offset settings (2027-01-02 UTC)

[Composition](../CLAIMS/cosine-offset-composition.md)
[proof-review] fixes an accessible totally real $S_k$
field in advance. For $k\ge13$ its conjugates can supply
the unique shifts of a general normalized reciprocal
presentation on a dense family outside the full cosine
criterion. The [replay](../../scripts/WALL_cosine_offset_composition.py)
[exact, interval] tests a local coefficient inverse in
the smaller case $7\to448$. The [collision at a ramified
prime](../CLAIMS/shift-collision-cubic.md) can obstruct
squarefree discriminant. The isolated cycles alone miss
the sufficient squarefree class of [Global Factors §6](../../Wall-Global-Factors.md).
For a prescribed input see the pair test below.

### 1.32. One pair versus both full products (2027-01-02 UTC)

[One pair](../CLAIMS/cosine-subset-products.md) [proof-review]
supplies the entire drawing for separated real labels of
disjoint $S_n,S_m$ closures, $m>n\ge5$, $n$ odd, with
all shifts available. Check (1a) over the unordered pair
field. [Both full products](../CLAIMS/cosine-full-norms.md)
can be squares with maximal remaining rank, even unramified
and split at arbitrary preselected primes. The helper is
fixed first. [Replay](../../scripts/WALL_cosine_square_products.py)
[exact] tests the specialization and the independent
[mod-4 rejection](../CLAIMS/cosine-dyadic-settings.md) for
direct settings. Scaling evades the latter. Producing a
pair for prescribed input remains open.
[Audit request](../IDEAS/2027-01-02-cosine-square-products-audit.md).

---

## 2. Explicitly NOT Allowed / Unavailable (Hard Toolkit Limits)

Do **not** build a route assuming any of the following — each was explicitly ruled out by Jason or `Pptc/Defs.lean`:

| Disallowed / Unavailable Primitive | Ruling & Reason | What It Kills |
| --- | --- | --- |
| **Arbitrary $P$-polynomial graphs above degree six** | `Pptc/Defs.lean`, `poly_graph` | The cap is six. Special higher powers still have `power_law`. In particular, four consecutive vanishing traces in degree twelve leave a septic tail. |
| **Rational-function graphs $y = A(x)/B(x)$ of degree $> 1/1$** | Jason, Dec 10 | Direct `S120.2` drawability of the `S119` $\mathrm{P\Gamma L}(2,8)$ family; only degree-1/1 hyperbolas exist. |
| **Two-curve combining operations** (sum/product/quotient of curves) | `Z4`, `Y1c`, Jason Dec 1 | `W1` holds for the whole toolkit: curves interact only through $P$-numbers. |
| **Unboundedly many $P$-parameters with linear degree growth** | G2, Jason Dec 1 | For general polynomial graph towers §4 gives dimension $d+2+3j$ and degree $(d+(d-1)j)2^j$, still logarithmic parameter growth in degree. |
| **Catenary $y = \cosh(p\phi)$ / hyperbolic Chebyshev readout** | Jason, Dec 6 | `S43.1′` $[-1,1]$ restriction is final (only `a = 0` covered via numbers $\cosh c, \sinh c$). |
| **Nodal eggs** | Jason, Nov 20 | `M2` serves $r = 7$ only, not $r = 9$. |
| **Serret curves** | Jason, Dec 1 | Arc-length elliptic division parked. |
| **Elliptic-logarithm inverse (`jacobiAm`)** | Repo status (`Defs.lean`) | First-kind elliptic integral `ellipticF` is in $P$, but its inverse is open for arbitrary prescribed inputs. *2026-12-23 ([Wall-Toolkit-Escape](../../Wall-Toolkit-Escape.md)):* "dyadic only" refers to the transcendental route (division by 3, 5, 7 is algebraic). **2026-12-26** [Level 11 §5](../../../beyond-octics/Level11-sextic.md) [proof-review, exact] gives algebraic division by 11 as well, and all rational fractions of known real first-kind arcs with denominators supported on $2,3,5,7,11$. Arc length transfers torsion data and never creates it: an arc step lands on a torsion translate only if its length already carries the $\mathrm{PSL}(2,\ell)$ data, unless the exact part of $ds$ has degree $\ge\ell^2-1$ (Lemma D, Thm B [proof-review]). Open only for offset∘affine words with an $\ell$-descent arc-length differential ($\ell\ge11$). |
| **Smooth plane cubic graph $y = \sqrt{x^3 + x^2 + \epsilon}$ ($\epsilon \ne 0$)** | `nonic-levels.md` §5 | Not a primitive (at $\epsilon = 0$ it is a legal Bézier $(m^2-1, m(m^2-1))$; an ellipse offset substitutes only abstractly, for $\epsilon<0$; the embedding is `D3` §5's partner condition, `LeadC-smooth-cubic.md`). |

---

## 3. Verified Engines & Degree-9 / Degree-10 Ladder

| Engine / Row | Curves Crossed | Dials / Scope | Tschirnhaus Variety & Degree | Real Reach / Notes |
| --- | --- | --- | --- | --- |
| **T0** `[Lean]` | `power_law 9` $\times$ $\mathbb{Q}$-sextic | $\mathbb{Q}$ | $V_2 = \{p_1 = p_2 = 0\}$ (Meyer) | Closes all nonreal rational nonics |
| **T1** `[Lean]` at exponent 8 only; exponent 9 `[proof-review]` (same proof; CLAIMS §1, 2026-12-22) | `power_law 9` $\times$ $P$-quartic (`Lemma Q`) | $P$ | $V_4 = \{p_1 = \dots = p_4 = 0\}$ | $r \le 5$ (Rolle); closes $r \le 3$ via `S48` |
| **T2** (`n=7,8` `[Lean]`) | `power_law ±1/2` $\times$ quartic graph | $P$ | Odd engine $t R(t^2) - e_9$ | 1 $P$-line in $L_{135}$ off pairing $\mathbb{P}^3$'s closes $r = 9$ |
| **Row B5** [proof-review] | $P$-quintic graph $\times$ cubic Bézier $(t^2,at^3+bt)$ | $P$ | $p_1=p_3=p_5=0$ | [D9 and D10](../../../beyond-octics/D9-D10-quintic-graphs.md), every signature. The old rational invariant restriction is gone. |
| **Power eleven** [proof-review, interval] | $P$-sextic graph $\times$ $y=x^{11}$ | $P$ | $p_1=p_2=p_3=p_4=0$ | [Sextic reach §1](../../../beyond-octics/Sextic-reach.md) covers two or more complex pairs. At most seven distinct real crossings. |
| **Elliptic 11-division** [proof-review, exact] | $P$-sextic graph $\times$ $y=x^{12}$ | Input curve $y^2=x^3+ax+b$ over $P$ | Atkin generator, $p_1=\cdots=p_5=p_7=0$ | [Level 11](../../../beyond-octics/Level11-sextic.md) gives all $11^r$-division after one crossing and radicals, including exceptional moduli. [Certificate](../../../beyond-octics/scripts/level11_sextic.py). |
| **Four odd traces** [proof-review, exact] | $P$-sextic graph $\times$ cubic Bézier $(t^2,e_9t^3+e_{11}t)$ | $P$ | $p_1=p_3=p_5=p_7=0$ on twelve slots, including an optional spare for degree eleven | [Odd traces `1, 4–5](../../../beyond-octics/Odd-traces-11-12.md) gives cubic and fractional linear changes on hypersurfaces, including totally real families. `2–3 restrict specific preparation methods only. |
| **Row E (`T6`)** (`D1E`) | $\mathbb{Q}$-sextic graph $\times$ Bézier $(t^2, \text{cubic})$ | $\mathbb{Q}$ ($F = 9, c_{\text{lin}} = 1$) | $25 p_3 p_7 = 21 p_5^2$ (deg **10**, contains $L_{135}$) | Normal form $\sigma(t)E(t^2)+r(t)$; dominated over $P$ |
| **Row F** (`D0`) | $\mathbb{Q}$-sextic $\times$ egg | $\mathbb{Q}$ ($F = 9$) | Hypersurface deg **26** | Dominated by E |
| **Row $D_K$** (`S77`, `S121.3`) | Cubic Bézier $\times$ $y = x^3$ | $P$ | $\{Q_4 = Q_5 = 0\}$ $(4,5)$ CI, deg **20** | Closes **every $r$**; norms from $w^3 = -A(t)$ |
| **Row D4** (`D4`) | Two $P$-quartics (rotated) | $P$ ($F = 6$) | Hypersurface deg **$\ge 36$** | Killed for Lemma A |
| **Row E3 / $G3_S$** (`S61`, `S123`) | General Bézier $\times$ fixed $\mathbb{Q}$-sextic $S$ | $P$ (gap-free) | Hypersurface deg **$> 43$** ($T_6$) | Not cubic-type (`S123`) |
| **Fact 5 ($Z_K$)** | Bézier $\times$ Bézier | $P$ (8 dials) | Hypersurface deg **108**; node form (2026-12-22): quadric $3p_2-p_1^2=18$, octic $N(W-1)=N(W+1)$, node condition in $e_6,e_7,e_9$ `[exact]` | **Reaches every $r$, incl. 9** `[numerical]` (`notes/beyond-octics/D9-session-2.md`); was "$r \le 7$?" |
| **Row EQ ($Z_{EQ}$ / $H_A$)** | Egg $\times$ $\mathbb{Q}$-quintic | $P$ (gap-free) | Deg **144** (nonics), **48** (decics $H_A$) | **Real reach 10** with genuine eggs (`S73.4`) |
| **Row G ($Z_G$)** (`D0-G`) | Bézier $\times$ $P$-quartic | $P$ ($F = 7$) | Irreducible hypersurface deg **180** | Reaches every $r$ (incl. 7, 9); no line route |
| **Row M2** (`S57`–`S58`) | Bézier $\times$ genuine egg | $P$ ($c_\tau = 0$) | Fixed generator $\ge 2638$ ($\ge 662$ $V$-orbits) | $r = 7$ only (nodal eggs disallowed) |
| **$y^3 = x^4 \times$ Bézier** (`S71.3`) | Power curve $y^3=x^4$ $\times$ cubic Bézier | $P$ | Codim 3 (patterns A, B) | Reaches $r = 7$ cleanly; no $P$-point source |
| **PH Cubic Offset $\times$ Conic** (`offset-nonics`) | Offset of $(u^3-3u, 3u^2)$ $\times$ $P$-conic | $P$ (8-dim translated) | Translated locus: $888\times 888$ $\det \mathcal{D}$, weight **1638**, proj deg $\ge 2430$ | Reaches $r = 9$! Infinite disjoint $S_9$ family outside Möbius-B5 |
| **Engine O** (`S37`–`S40`) | $S_{\text{ord}}$ lines in $L_{135}$ ($\mathbb{P}(1,2,3)$) | $P$ (via T2) | General-type surface $Y_K$ | Reaches $r \in \{1,3,5,9\}$, never 7; not trinomial pullback |
| **Engine S (`T7`, `C1`)** | Two sheared `sine` curves | $P$ (4 dials) | $M_{n,K}$ (deg 5040 at $n=9$, $K = O(18)$) | **All degrees, all signatures**, totally real $S_n$ for all $n$ |

---

## 4. Constructor Bottleneck (`Q3`, `G2`, `S111`)

- **Correction (2026-12-25) [proof-review, exact].** [Sextic interactions §4](../../../beyond-octics/Sextic-interactions.md) gives dimension $d+2+3j$ and degree $(d+(d-1)j)2^j$ for a general degree-$d$ graph with $j$ generic affine offsets, $2\le d\le6$. The parabola gives $(j+2)2^j$. The former $6+3j$ estimate used fixed affine templates. [Plane inverse](../../../beyond-octics/scripts/sextic_plane_inverse.py) tests the tangent-slope trace method. Repeated displacements can cancel.
- **Coefficient readout [proof-review, exact].** [Offset inverse](../../../beyond-octics/Sextic-offset-inverse.md) recovers the hidden slope and quadratics for vertical sections, generically even from one sufficiently large factor. A sextic uses degree $(5j+1)2^j$ in that projection. [§5 of Sextic interactions](../../../beyond-octics/Sextic-interactions.md) also inverts signed graph lengths with any number of ellipse terms.
- Because every non-base offset summand adds a binary-quadratic square root $\sqrt{Q_j(t)}$, the circle-method / Wooley invariant is trapped at $\dim X / R \le 4/n + 1/e + o(1)$ (`Q3.md`). Breaking `W1` inside $P$ requires either **towers** (not single drawings) or a genuinely new curve constructor with $\ge c \cdot n$ $P$-parameters per $K$-condition (a `Defs.lean` change — Jason's decision only).

## 5. Probe plan for new primitives (2026-12-22)

`notes/ppt-curves/PLAN-probes-screenlock.md`: UI probes for claim (C) (no vector two-curve operation or curved non-disk pen), an unverified catalogue of drags and sliders for screenlocking (recalled, not measured), and the data-point-drag lead for P-sextic graphs. Run 2026-12-22 on PowerPoint 365 (`notes/ppt-curves/PROBE-RESULTS-screenlock.md`): P1–P5 negative, so claim (C) survives; P-sextic graphs not available in 365 (the marker drag is gone). Batch 2 (`notes/ppt-curves/PLAN-probes-batch2.md`) run 2026-12-22 (`notes/ppt-curves/PROBE-RESULTS-batch2.md`): fills are clipped by text warps, never bent (F1); nothing snaps onto a curve outline (F2); chart 3-D is raster, so there is no vector perspective map (F3); no animation end state can be baked (F4); a log axis moves only data points, never a drawn curve, so the catenary row of §2 gets no route this way (F6). **F5 positive:** in current 365's Microsoft Graph a 2-D column data-point drag edits the data sheet, and an order-6 trendline through 7 dragged points bakes to the interpolant (idealized). Under Jason's ruling (IDEAS §3 Q7) that makes P-coefficient degree-≤6 graphs drawable. The rule is now in `Pptc/Defs.lean` (commit `0c0cf1d`). See also [Sextic Abel](../../../generalization/SEXTIC-ABEL.md) [proof-review, exact] for the first-kind genus-two integral, inverse lengths and transcendental crossings.
