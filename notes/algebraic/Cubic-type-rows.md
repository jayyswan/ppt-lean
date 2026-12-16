# Cubic-type rows: census and obstruction (2026-12-16)

Option (b) of the P8 session-124 checkpoint (`Main line P8` working notes, `S123.5`): look for a
**cubic-type row** among toolkit crossings. If such a row existed, it would close every totally real
target over $P$, not only PSL(2,8).

**Verdict: (b) is closed negatively.** Translation kills it for every cubic partner (§2, [Proof]).
A census of every degree-9 crossing of a power curve, Bézier or quartic graph
with the toolkit partners and their orientation variants (373 rows, §3, [exact mod p]) finds no
cubic-type row and no hypersurface row of weight $\le 8$. The nearest miss is instructive (§4, [Proof] + [numerical]).
Crossing $y^2 = x^5$ with the **rational graph** $y = -A_4(x)/B_2(x)$ realises *exactly* the family
$\{p_1 = p_3 = 0\}$, in the chart $u = 1/t$. That would close every nonic over $P$ with one cubic
and no further equation. The only thing in the way is the ruling that rational graphs of degree
$> 1/1$ are not drawable (Jason, Dec 10). So the linear-space mechanism is blocked by drawability, not
by arithmetic. That is `W1` once more.

Labels: [Proof] complete argument here; [exact mod p] interpolation over $\mathbb F_{1000003}$ as in
`S123.3`; [numerical] 60-digit check.

## 1. The criterion (S123.1–S123.2, restated)

A row $R$ is a family of degree-9 crossing polynomials read out in a chart. The chart is stable under
scaling $t \mapsto \lambda t$, so $I(R)$ is graded with $a_k$ of weight $k$. If the chart is also
stable under translation, it is centred ($a_1 = 0$). By `S123.1` the lowest-degree forms on the
Tschirnhaus variety $V_R(K)$ are the low-weight elements of $I(R)$. The P-linear-space mechanism
(`S122.4`, `S123.2`) finds a $P$-point of $V_R(K)$ iff, modulo a linear form:

- $I(R) = (C_3, G)$ with $C_3$ a cubic of weight 3 and $\operatorname{wt} G \le 8$ (cubic type), or
- $I(R) = (G)$ with $\operatorname{wt} G \le 8$ (hypersurface type).

Weight-2 generators are useless for totally real targets, because $p_2$ is definite. In a centred
chart the only weight-3 monomial is $a_3$, so cubic type means **$a_3 \equiv 0$ on all of $R$**.
`S123.2` noted that this would need "a non-symmetric identity $e_3 \equiv 0$ on a 5-parameter family.
None is known in the toolkit." §§2–3 show there is none.

## 2. Translation lemma [Proof]

Every toolkit curve family is closed under $P$-translations (`translate_x`, `translate_y`). So a row
contains, with each member $G$, all relative translates $G_c(x,y) = G(x - c_1, y - c_2)$.

**Lemma T.** Let $\gamma(s) = \gamma_3 s^3 + \gamma_2 s^2 + \gamma_1 s + \gamma_0$ be a polynomially
parametrised cubic (a Bézier, a cubic graph, or $y = x^3$), read out by $s$. Let the partner be any
translation-closed family of cubics $G = G_3 + G_2 + G_1 + G_0$ with $f_G = G \circ \gamma$ of degree 9.
Then on the translation orbit of $G$ the centred coefficients $a_1, a_2$ are constant, while
$a_3$ is a non-constant affine function of $c$. Hence $a_3 \notin I(R)$, and the row is not of cubic
type.

*Proof.* $\deg f_G = 9$ forces $G_3(\gamma_3) \ne 0$. By Taylor,
$$\Delta_c(s) := f_{G_c}(s) - f_G(s) = -\nabla G(\gamma(s))\cdot c + \tfrac12 D^2G(\gamma(s))[c,c]
- \tfrac16 D^3G[c,c,c].$$
$D^2G$ is affine-linear in $(x,y)$ and $D^3G$ is constant, so the last two terms have degree $\le 3$
in $s$. $\nabla G = \nabla G_3 + \nabla G_2 + \nabla G_1$, and $\nabla G_2(\gamma)$ has degree $\le 3$.
So $\deg_s \Delta_c \le 6$, and its $s^6$ coefficient is $-\nabla G_3(\gamma_3)\cdot c$. By Euler, $\gamma_3 \cdot \nabla G_3(\gamma_3) = 3G_3(\gamma_3) \ne 0$,
so $\nabla G_3(\gamma_3) \ne 0$ and the coefficient is a non-constant linear form in $c$. The
coefficients of $s^9, s^8, s^7$ do not move, so neither do $a_1$, $a_2$ or the centring shift
$-a_1/9$. After centring, $a_3$ equals a constant plus $\nabla G_3(\gamma_3)\cdot c / G_3(\gamma_3)$.
$\square$

This covers every degree-9 row whose readout is the parameter of a cubic: D_K (Bézier × $y = x^3$),
Bézier × $y^2 = x^3$, fact 5 (Bézier × Bézier), Bézier × $x^2y = 1$, and Bézier × $xy^2 = 1$. The
mechanism is the gap: translation moves $f$ by a polynomial of degree exactly $9 - 3 = 6$. A
translation-proof $a_3$ needs gap $\ge 4$, i.e. a readout coordinate of degree $\ge 4$ against a partner
whose gradient loses it. §3 shows that such rows exist (power curves, quartic graphs) but have
$\dim R \le 5$, too small for codimension 2.

## 3. Census [exact mod p]

`scripts/CT_row_census.py` (output `scripts/CT_row_census_out.txt`).

- **Readout curves**, in standard position. This loses nothing, because the partner families are
  affine-closed.
  - every power curve $(t^a, t^b)$ with $1 \le a \le 9$, $-9 \le b \le 9$, $\gcd(a,|b|) = 1$, in both
    graded charts, $t$ (at $\infty$) and $u = 1/t$ (at the cusp);
  - the cubic Bézier $(X(s), Y(s))$ and the $P$-quartic graph $(s, Q(s))$, in the centred chart $s$.
- **Partners**, all affine-closed:
  - line; conic, with each sub-support obtained by dropping $x^2$, $xy$, $y^2$;
  - Bézier: generic, or $\deg X = 2$, or $\deg Y = 2$;
  - $P$-quartic graph $Q(\ell_1) = \ell_2$, $T_6(\ell_1) = \ell_2$, the egg, the piriform;
  - power curves $y = x^3$, $y^2 = x^3$, $y^2 = x^5$, $y^3 = x^4$, $y^3 = x^5$ and $x^py^q = 1$ for
    $(p,q) \in \{(1,1),(2,1),(1,2),(3,1),(1,3),(3,2),(2,3)\}$.

  Each affine form $\ell_i$ is taken generic, $x$-only or $y$-only, which is 9 orientation variants.
  This is what produces the low-degree sub-rows, such as the unrotated quartic graph of T1.
- **Per row:** degree after removing the fixed power of $t$; keep degree 9. Then:
  - $\dim R$ in monic nonics, from the rank of the exact Jacobian ($h$-derivative over $\mathbb Q$,
    reduced mod $p$);
  - minimal-generator weights of $I(R)$ up to weight 10, by interpolation on 75 points (`rank123.py`
    method);
  - a flag if the low-weight generators are of cubic or hypersurface type with the right codimension.
- **Controls:**
  - Bézier × $y = x^3$ (D_K, chart $s$) gives generators of weights $\{4, 5\}$, $\dim R = 7$, as in
    `S123.3`;
  - $y = x^9$ × unrotated quartic graph (T1, chart $t$) gives $\{1,2,3,4\}$, i.e. $V_4$;
  - Bézier × $y^2 = x^3$, chart $t$, gives $\{2, 8, \dots\}$: the cube-top condition and the missing
    $t^1$, as computed by hand.

**Result: no row is flagged.** There are 373 degree-9 rows, on 51 readout curves, with no errors.

- **Dimensions.** $\dim R$ (monic, $\mathbb A^9$) takes these values, with counts:

  | $\dim R$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
  | --- | --- | --- | --- | --- | --- | --- | --- |
  | rows | 12 | 166 | 112 | 44 | 8 | 28 | 3 |

  Cubic type needs codimension $\le 3$ (non-centred) or $\le 2$ (centred), so $\dim R \ge 6$.
- **Weight-3 generators.** They occur only in rows with $\dim R = 5$ (codimension 4), which are all
  known families:
  - $V_4$, generators $\{1,2,3,4\}$: $y = x^9$ (or $x^5y = 1$, chart $t$) × unrotated quartic graph;
  - the odd engine, $\{1,3,5,7\}$: $(t^2, t^{\pm 9})$, $(t, t^{-2})$, $(t^2, t^{-1})$ × quartic graph;
  - $\{3,4,7,8\}$: $x^3y = 1$ × unrotated $T_6$ graph, i.e. $t^9 = T_6$-shape with fixed top.

  With four equations on a $P$-line the mechanism is overdetermined. This is `S123.3`'s "$a_3$-rows
  have codimension $\ge 4$", now for every power curve.
- **Rows with $\dim R \ge 6$.** None has a weight-3 generator:

  | Row | Chart | $\dim R$ | Codim | Generators of weight $\le 10$ |
  | --- | --- | --- | --- | --- |
  | power curve × Bézier: $(t,t^3)$, $(t^2,t^3)$, $(t,t^{-2})$, $(t^2,t^{-1})$ | $t$ / $u$ | 6 | 3 | at most 2, e.g. $(t^2,t^3)$: $t$: $\{2,8\}$, $u$: $\{1\}$; third generator above 10 |
  | Bézier × $y = x^3$ (D_K) | $s$ | 7 | 2 | $\{4, 5\}$ |
  | Bézier × $y^2 = x^3$, × $x^2y = 1$, × $xy^2 = 1$ | $s$ | 7 | 2 | none |
  | Bézier × Bézier (fact 5) | $s$ | 8 | 1 | none; consistent with degree 108 |
  | quartic graph × $x^2y = 1$ ($L(s)R(s)^2 = c$, $L$ linear, $R$ a quartic) | $s$ | 6 | 3 | none |

  The power-curve × Bézier rows are the cube-top relation plus the missing-exponent relations, with
  the singularity condition above weight 10.

So within the census, Lemma T's conclusion holds beyond cubic readouts. Every row big enough to be of
cubic type has $a_3$ free. Every row with $a_3$ (or a weight-3 combination) in its ideal has
codimension $\ge 4$.

## 4. The nearest miss: a 4/2 rational graph closes every nonic [Proof] + [numerical]

On the power curve $y^2 = x^5$, parametrised by $(t^2, t^5)$, the monomial $x^iy^j$ becomes
$t^{2i+5j}$. The exponents reachable with $j \le 1$ are $\{0,2,4,6,8\} \cup \{5,7,9\}$, which is
everything in $[0, 9]$ except **1 and 3**. In the chart $u = 1/t$ the coefficient of $t^k$ becomes
$a_k$, so $a_1 = a_3 = 0$ identically, i.e. $p_1 = p_3 = 0$. All other coefficients are free exactly
when the partner is
$$A(x) + y\,B(x) = 0, \qquad \deg A = 4,\ \deg B = 2,$$
the graph of the rational function $y = -A(x)/B(x)$. The row is then precisely
$\{p_1 = p_3 = 0\} \subset \mathbb P(K)$: a cubic hypersurface in the hyperplane $p_1 = 0$, with no
further equation.

The mechanism closes it at once. Take any $P$-line in $\{p_1 = 0\}$. The restriction of $p_3$ to it
is a real binary cubic over $P$, so it has a root in $P$. That gives a primitive
$w \in K \otimes P$ with $\operatorname{Tr} w = \operatorname{Tr} w^3 = 0$. Then
$f(t) = t^9\chi_w(1/t) = G(t^2, t^5)$, and every real root $t_i = 1/w_i$ is a crossing of
$y^2 = x^5$ (both branches; $t$ is read as $y/x^2$) with the rational graph. This works for **every**
nonic over $P$, in any signature.

Check (`scripts/CT_nearest_miss.py`, 60 digits): $K$ = the field of
$x(x^2-1)(x^2-4)(x^2-9)(x^2-16)+1$, $w = u + \lambda v$ with $\lambda$ a real root of the trace cubic.
The result: $\operatorname{Tr} w \approx 10^{-56}$ and $\operatorname{Tr} w^3 \approx 10^{-45}$; the
$t^1$ and $t^3$ coefficients vanish; the crossing has **9 real points**, equal to $1/w_i$ to
$10^{-60}$.

The same works in every degree $n$, with $\deg A = \lfloor n/2 \rfloor$ and
$\deg B = \lfloor (n-5)/2 \rfloor$, so no fixed rational-graph degree suffices for all $n$. The
drawable members of the family $A + yB = 0$ are the polynomial graphs ($B$ constant, giving the odd
engine and $V_4$) and the power curves $y = a(x-h)^{-k} + v$ (two or three parameters). Both are in
the census and both have $\dim R \le 5$.

## 5. Consequences

- **P8 checkpoint:**
  - (b) is closed;
  - (a) is not touched here. $F(Q_5{}_K)$ is a Fano scheme of lines on a quintic in $\mathbb P^7$.
    For a smooth hypersurface the standard formula gives $K_F = \mathcal O(15 - 8) = \mathcal O(7)$,
    which is general type [Recalled; $Q_5$'s singularities not checked]. `S122.4` already called it
    "the core in a new form";
  - what remains is (c), re-targeting.
- **For all totally real targets:** the $P$-linear-space mechanism of `S122.4` is now closed for every
  toolkit row:
  - closing rows (`S123.3`);
  - all cubic-parameter rows (Lemma T);
  - all power-curve and quartic-graph rows in graded charts (§3).

  It would reopen only with a new partner family of dimension $\ge 6$ whose degree-9 crossing with a
  power curve or quartic graph has gap $\ge 4$. §4 shows the 4/2 rational graph is such a family.
- **For Jason:** the Dec 10 ruling on rational graphs is exactly the boundary for this mechanism.
  Not a request to change it: the toolkit is fixed by `Defs.lean`.
