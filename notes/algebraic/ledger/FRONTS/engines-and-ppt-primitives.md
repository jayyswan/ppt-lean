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
