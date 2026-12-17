# Row census 2: the families the cubic-type census left out (2026-12-16)

Follow-up to `Cubic-type-rows.md` §5, which says the $P$-linear-space mechanism (`S122.4`) reopens
only with "a new partner family of dimension $\ge 6$ whose degree-9 crossing with a power curve or
quartic graph has gap $\ge 4$". That census (373 rows) used power-curve, Bézier and quartic-graph
readouts against lines, conics, Béziers, quartic/$T_6$ graphs, eggs, piriforms and 12 power curves.
This note tests every drawable family it did not cover.

**Verdict: negative.** No drawable family reopens the mechanism.
- **Census.** 1,092 new degree-9 rows (`scripts/CT_row_census2.py`, §2) [exact mod p]. Every row
  with $\dim R \ge 6$ is already known: $D_K$, Bézier $\times\, y^2=x^3$, and the translated $V_4$
  of T1. One more row, quartic graph $\times\, y^2 = x^9$, is new but has no generator of weight
  $\le 10$.
- **New families.** Every row from the PH-cubic offsets, parabola offsets, $\mathbb Q$-quintic and
  $\mathbb Q$-sextic graphs, and the circle has $\dim R \le 5$, i.e. codimension $\ge 4$.
- **Bézier offsets** (§3). The line readout is a new row with $\dim R = 6$ and no generator of
  weight $\le 9$.
- **Ellipse offsets** (§3) are ruled out by counting.
- **Why.** Two structural facts in §1 explain this: the gap lemma (Lemma T for every polynomial
  readout) and the dimension bound $\dim R \le r + p - 6$.

Labels: [Proof] complete argument here; [exact mod p] interpolation over $\mathbb F_{1000003}$ as in
`Cubic-type-rows.md`; [count] parameter count.

## 1. Two structural facts

### 1.1 Gap lemma (Lemma T generalised) [Proof]

Let $\gamma(s) = \gamma_m s^m + \dots$ be a polynomial readout, and let the partner run over a
translation-closed family of curves $G = G_n + \dots + G_0$ of degree $n$, with
$\deg (G\circ\gamma) = mn$. Then translation by $c$ changes $f_G = G\circ\gamma$ by
$$\Delta_c = -\nabla G(\gamma)\cdot c + \tfrac12 D^2G(\gamma)[c,c] - \dots,$$
of degree $\le m(n-1)$, with top coefficient $-\nabla G_n(\gamma_m)\cdot c$. This is nonzero for
some $c$, because Euler's identity gives $\gamma_m\cdot\nabla G_n(\gamma_m) = nG_n(\gamma_m) \ne 0$.
So on every translation orbit the centred $a_1,\dots,a_{m-1}$ are constant, while $a_m$ is a
non-constant affine function of $c$. In particular, **a weight-3 generator needs $m \ge 4$**.
With $mn = 9$ the only case is $m = 9$, $n = 1$: a line against a curve with a degree-9 polynomial
parametrisation. `Cubic-type-rows.md` Lemma T is the case $m = 3$.

So a cubic-type row can only come from a readout that is **not** a polynomial curve: a Laurent
curve ($x^py^q = 1$), a rational one (offsets, conics), or a crossing whose Bézout count is
reduced by known intersections (points at infinity, marked $P$-points). That is what §2 tests.

### 1.2 Dimension bound [count]

All partner families are affine-closed, so only the relative position matters:
$$\dim R \;\le\; r + p - 6,$$
where $r$ is the dimension of the readout family *as parametrised curves*, $p$ the dimension of
the partner family *as point sets*, and $6 = \dim \mathrm{Aff}(2)$.

| Family | as partner, $p$ | as readout, $r$ | implicit degree |
| --- | --- | --- | --- |
| line | 2 | 4 (2 + chart) | 1 |
| conic | 5 | 8 (5 + $\mathrm{PGL}_2$ chart) | 2 |
| power curve $y^q = x^p$ (scaling-symmetric) | 5 | 6 | $\max(p,q)$ or $|p|+q$ |
| cubic Bézier | 6 | 8 | 3 |
| fixed $\mathbb Q$-quintic / sextic graph, affine images | 6 | 6 | 5 / 6 |
| $P$-quartic graph, affine images | 8 | 8 | 4 |
| PH-cubic offset, affine images (one dial $d$) | 7 | 7 | 5 |
| parabola offset, affine images (one dial $d$) | 7 | 7 | 6 |
| ellipse offset, affine images (two dials) | 8 | 8 | 8 |
| offset of a general Bézier, affine images | 9 | — | 10 |

A cubic-type row needs $\dim R \ge 6$ (codimension $\le 3$). With a power-curve readout ($r = 6$)
this means $p \ge 6$. So the conic, line and power-curve partners are ruled out by counting alone,
and every candidate pairs a rich partner (Bézier, quartic graph, offset, $\mathbb Q$-graph) with a
low-degree readout.

## 2. The census [exact mod p]

`scripts/CT_row_census2.py`, with summariser `scripts/CT_census2_parse.py`. The outputs are
`CT_row_census2_pow_out.txt` (power-curve readouts) and `CT_row_census2_rest_out.txt` (the rest).

**Setup.**
- **New partners**, each with 7 non-degenerate orientation variants of the two affine forms:
  - $\ell_2 = S_5(\ell_1)$ and $\ell_2 = S_6(\ell_1)$, for one generic rational quintic and sextic;
  - affine images of the PH-cubic offset $F_{PH}(x,y;d) = 0$. It is the quintic $-y^3(x^2+y^2) + 27x^4 + \dots$, through
    the circular points with a triple point at $(1:0:0)$;
  - affine images of the parabola offset, a sextic;
  - every power curve of implicit degree $\le 9$ (81 pairs $(p,q)$; the first census had 12).
- **New readouts**:
  - the graphs $(s, S_5(s))$ and $(s, S_6(s))$;
  - the PH-offset and parabola-offset parametrisations, in charts $t$ and $1/t$;
  - the circle.
- **Readouts carried over**: all 82 power curves $(t^a,t^b)$ with $a\le9$, $|b|\le9$ (both charts), the Bézier and the quartic graph.
- **"thru" variant**, for every pair: the partner is forced through the readout point at $t_0$, and the
  marked root is removed. This makes nonic rows out of degree-10 crossings, which is how the Codex
  PH-offset × conic engine gets its nonic.
- **Pair-by-pair steps:**
  - fixed factors are found by a gcd over random members;
  - $\dim R$ is the exact Jacobian rank mod $p$;
  - the filtered ideal is computed for rows with $\dim R \ge 6$.
- **Control:** Bézier × $y = x^3$ ($D_K$) gives $\dim R = 7$ with generators of weights $\{4, 5\}$, as in
  `S123.3`. Both offset equations were checked to vanish on their parametrisations, at distance exactly
  $|d|$.

**Result.** 101,204 pairs; 1,092 of them have degree exactly 9 after the fixed factors are removed.
There were no errors, and one degenerate row. The maximum $\dim R$ for each family pair:

| Readout × partner | rows | max $\dim R$ |
| --- | --- | --- |
| power curve × power curve (new exponents) | 331 + 481 thru | 5 / 4 |
| power curve × PH offset | 4 + 8 thru | 5 |
| power curve × parabola offset | 4 thru | 4 |
| power curve × $S_5$, $S_6$ graphs | 12 + 24 thru | 4 |
| power curve × line, conic, Bézier, quartic graph, $T_6$ (thru only) | 59 | 4 |
| PH offset × conic / power curve | 6 / 17 | 5 |
| parabola offset × conic / power curve (thru) | 2 / 4 | 4 |
| circle × PH offset / $S_5$ / power curve (thru) | 7 / 7 / 84 | 5 / 4 / 4 |
| $S_5$, $S_6$ graph × power curve | 16 | 4 |
| Bézier × power curve | 25 | 7 |
| quartic graph × power curve | 12 | 6 |

The Bézier readout, crossed with the PH offset, the parabola offset or a $\mathbb Q$-graph,
gives **no** degree-9 row in any variant. The same holds for the quartic-graph and $\mathbb Q$-graph
readouts crossed with those partners.

Rows with $\dim R \ge 6$:

| Row | $\dim R$ | Generators, weight $\le 10$ | Status |
| --- | --- | --- | --- |
| Bézier × $x = y^3$ | 7 | $\{4, 5\}$ | $D_K$, known |
| Bézier × $x^2 = y^3$ | 7 | none | `Cubic-type-rows.md` §3, known |
| quartic graph × $y = x^9$ (and $x = y^9$) | 6 | $\{2, 3, 4\}$ | T1's $V_4$, translated (chart not centred); weight 2 is definite |
| quartic graph × $y^2 = x^9$ (and swap) | 6 | none | new, not of cubic type |

Rows with $\dim R = 5$ (codimension 4): hyperbola × PH offset; parabola × PH offset (thru); PH
offset × conic, in two variants; PH offset × hyperbola (thru); circle × PH offset (thru); quartic
graph × $x^5y = 1$; and the $(t,t^{-2})$, $(t,t^3)$, $(t^2,t^{\pm1})$, $(t^2,t^3)$ power curves × cubic power
curves. All are overdetermined for the mechanism.

**Coverage limits.**
- **Charts.** Only charts $t$ and $1/t$, the parameter and its reciprocal, are tested; general
  Möbius charts are not.
- **Shapes.** One generic shape per $\mathbb Q$-graph degree. A special shape could lower a crossing
  degree by an accidental cancellation; $T_6$ is the one special sextic tested, in the first census.
- **Eggs and piriforms.** They were not used in the "thru" variant, because their base points are
  not rational in the census form. Both are conditional on the warp rule anyway.

None of these limits affects the dimension bound in §1.2.

## 3. Rows outside the script

- **Line × offset of a general Bézier** (`scripts/CT_bezoffset_line.py`). The offset of a general
  cubic has degree 10, and it is not affine-closed, so it needs its own script. Put the line on the
  $x$-axis. A crossing at Bézier parameter $s$ satisfies $Y^2(X'^2+Y'^2) = d^2X'^2$ and has
  $x = (XX'+YY')/X'$. Marking a $P$-point of the offset at $s = 0$ removes one root. (The point is a
  $P$-point because $|\gamma'(0)|$ is a square root.) The result is a nonic row with **$\dim R = 6$**
  (codimension 3), as counted. It has **no** generator of weight $\le 9$ in either chart $x$ or
  $1/x$. So it is not of cubic type.
- **Ellipse offsets.** They have degree 8, so a line readout gives only an octic, which is already
  solvable. A circle readout gives 12 finite crossings with the two-sided offset (Bézout 16, minus 4 at
  the circular points; computed for random data). Getting to 9 needs 3 marked $P$-points, which fixes the
  circle, leaving $\dim R \le 5$. Ruled out.

## 4. Consequences

- **The $P$-linear-space mechanism is closed** for every two-curve crossing the toolkit can make with
  one readout:
  - closing rows (`S123.3`);
  - cubic-parameter rows (Lemma T);
  - power-curve and quartic-graph rows (`Cubic-type-rows.md` §3);
  - all polynomial readouts (§1.1);
  - offsets, $\mathbb Q$-graphs, conic readouts and marked-point rows (§§2–3).

  The structural reason is §1.2. The only families with $p \ge 7$ are offsets (one dial each) and
  quartic graphs. Their degrees (5, 6, 8, 10 and 4) push every crossing with a rich readout above 9.
  The low-degree crossings that remain have $\dim R \le 6$.
- **The nearest miss is still the 4/2 rational graph** (`Cubic-type-rows.md` §4). Nothing drawable
  imitates it.
- **What would reopen it.** A family with $p \ge 6$, implicit degree $\le 4$ and a Laurent or
  absorbing structure, i.e. a new `Defs.lean` constructor. That is Jason's call, not a research
  target (`FRONTS/engines-and-ppt-primitives.md` §4).
- **P8 checkpoint.** Options (b) and its census extension are now both closed. What remains is (a),
  $F(Q_{5,K})$, which is of general type if $Q_5$ is smooth, and (c), re-targeting.
