# Beyond octics: polynomials of degree ≥ 9 over $P$

Separate research track, opened 2026-12-22 at the user's direction. It is **not** wall research:
`AGENTS.md` §5 (wall discipline) does not apply here. The other rules of `AGENTS.md` §§1–4 do
(epistemic tags, retractions, scripts in the repo, LOG entries).

Notation (`AGENTS.md` §2.1, from 2026-12-22): $P$ = all `PConstructible` reals (transcendentals
included), $P_{\mathrm{Alg}} = P\cap\overline{\mathbb Q}$. Older notes write $P$ for $P_{\mathrm{Alg}}$ and
$P_{\mathrm{all}}$ for $P$.

## Current results (2026-12-26 UTC)

- **Through ten, every signature [Lean].** [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
  proves the degree bound in [D9–D10](D9-D10-quintic-graphs.md).
- **Sextic graphs and offsets [proof-review, exact].** [Sextic interactions](Sextic-interactions.md)
  covers egg tests, the obstruction to freeing both parameters, recovery
  from a plane equation and inverse lengths. [Offset inverse](Sextic-offset-inverse.md)
  recovers square certificates from a coefficient family, including
  sufficiently large factors of the crossing polynomial. For arbitrary
  input fields in degree $n\ge11$, §§7–8 give a simple real solution
  with $\lceil(n-1)/3\rceil$ forms and an extra relation over a finite
  auxiliary field. Constructing its coefficients in $P$ is open.
- **Degree eleven with two or more nonreal pairs [proof-review, interval, exact].**
  [Sextic reach](Sextic-reach.md) gives the two-pair argument and the
  degree-eleven endpoint. Nine and eleven real roots are open even
  over $\mathbb Q$. Smooth plane curves of degree eleven have dense
  $P$-points and, for coefficients in $P_{\rm Alg}$, dense $P_{\rm Alg}$-points.
- **Degrees eleven and twelve with four odd traces [proof-review, exact].**
  [Odd traces](Odd-traces-11-12.md) gives a rank-104 test on the input
  coefficients, a separate padded fractional linear family in degree
  eleven, and specialization at smooth points and odd multiplicities
  through nine. Both methods reach totally real inputs. The
  [certificates](scripts/odd_sections.py) [exact mod p] give $S_{105}$
  for the quartic and padded cubic systems on totally real rational
  examples. The obstruction is specific to those changes and towers.
  The general degree-eleven and degree-twelve problems remain open.
- **Higher-genus lengths [proof-review, exact].** [Sextic Abel](../generalization/SEXTIC-ABEL.md)
  gives a first-kind integral on a genus-two curve with absolutely
  simple Jacobian and a Lauricella specialization.
- **Elliptic 11-division [proof-review, exact].** [Level 11 by a sextic](Level11-sextic.md)
  gives all $11^r$-division for every elliptic curve over $P$ from one
  sextic crossing per curve and radicals. The Atkin generator passes the
  odd-trace test missed by the [earlier generators](Level11-modular.md).
  [Exact checks](scripts/level11_sextic.py) cover collisions and read out
  the Jacobi value at $c=3/10$. On an infinite family of rational moduli
  the values at $K/11^r$ have degree $60\cdot121^{r-1}$ over $\mathbb Q$.
- **Level 13: the modular route stops [proof-review, exact].**
  [Level 13 landing](Level13-landing.md): free vanishing from the valence
  formula never reaches $e_6$, at any prime level, so Atkin's route to
  $X^{\ell+1}=$ sextic ends at $\ell=11$. No form in $M_4$ or
  $M_6(\Gamma_0(13))$ lands on $X^{14}=$ sextic (Macaulay ranks). Per curve,
  level 13 is degree 14 in signature (2, 6), three traces beyond the known four.

- **Degree twelve, two real roots: the line route breaks [proof-review, numerical].**
  [D12 two real](D12-two-real.md): a $P$-line in $V(p_1,p_3,p_5)$ would settle signature (2,5) through a
  binary septic and the Bézier crossing with a sextic graph. Real lines form a smooth generic family of
  dimension 8, so the real geometry gives no obstruction. The Witt route reaches only a doubly isotropic
  $\mathbb P^1$, where four forms of degrees 3, 3, 4, 5 remain. Break point: a $P$-point on the curve of
  lines through a $P$-point (degree $\le720$). Open.

The original research summary below predates the change to `poly_graph`.
Its open nonic and decic cases and statements that the graph rule is pending
are superseded.

## Original goal

**(D9)** Every real root of a polynomial of degree 9 with coefficients in $P$ lies in $P$.

More generally **(Dn)** for degree $n$. (D9) would extend the current degree-8 theorem from 8 to 9.

## Historical status through 2026-12-24

- **(D8) holds** `[Lean]`: `root_Pconstructible_deg8_coeffs` (`Pptc/Octic/Main.lean`) assumes only
  `PConstructible` coefficients, so it is already a statement over $P$, not only over $P_{\mathrm{Alg}}$.
  Its proof never uses that the coefficients are algebraic: it uses Tschirnhaus maps, isotropic vectors
  found with square roots (`Pptc/Octic/Cone.lean`), and the quartic-graph engine $x^n=$ quartic with
  coefficients in $P$ (`Pptc/Octic/Engine.lean`). That is why it works over $P$.
- **(D9) implies the ℚ case.** ℚ ⊂ $P$, so (D9) puts every real root of every rational nonic in
  $P_{\mathrm{Alg}}$, totally real nonics included. Those are open.
- **Rational nonics with a nonreal root** `[Lean]`: `Pptc/Nonic/Nonic.lean`. The proof is
  arithmetic: a *rational* Tschirnhaus map (Hasse–Minkowski) makes the endpoint $x^9=$ sextic have
  rational coefficients, which is drawable only because `poly_graph` allows ℚ-coefficient graphs of
  degree ≤ 6. Over $P$ only quartic graphs with arbitrary coefficients are available. So the
  endpoint must be $V_4=\{p_1=\dots=p_4=0\}$ (feeding $x^9=$ quartic), not $V_2$. This is the exact
  difference between the ℚ case and the $P$ case.
- **$r\le3$ real roots** `[proof-audited][interval]` over $P_{\mathrm{Alg}}$ (old `nonics-over-P.md` §1,
  `S48.1`–`S48.2`, audit `S112.4`): a chain of steps of degree ≤ 6 reaching $V_4$, uniform in the field.
  *Checked 2026-12-22* (`D9-session-1.md` §2): no step uses arithmetic of $P_{\mathrm{Alg}}$; it holds over $P$
  `[proof-review]`, modulo the exponent-9 engine gap noted there.
- **$r=5$**: open. `notes/algebraic/Nonic-five-cubic.md` states its reduction for $F=P_{\mathrm{Alg}}$ or $P$:
  one $F$-line on a cubic surface $S_{x,L}$ whose 27 real lines have group $\mathrm{PSp}_4(3)$ closes the case
  `[proof-review][interval]`. Follow-ups: `Nonic-five-twisted-cubic.md`, `Nonic-five-eckardt.md`.
- **$r=7$**: open. The trace quadric $\{p_1=p_2=0\}$ has signature $(7,1)$ and no real lines (`S44.1`),
  and $x^9=$ quartic has at most 5 real roots (Rolle). Surviving engines: old `nonics-over-P.md` §3.
- **(D9) and (D10) from $P$-coefficient quintic graphs (2026-12-24)** `[proof-review]`, checks `[exact]` + `[numerical]`
  (all 10 signatures with a real root): if graphs $y=E(x)$ with $E\in P[x]$, $\deg E\le5$, are drawable (realized
  in the UI by probe F5 under Jason's Q7 rulings; adding it to `Defs.lean` is his call; equivalently one extra dial $b$ in $y=x^5\pm x^3+bx^2$), then every real root of
  every polynomial of degree $\le10$ over $P$ lies in $P$, **every signature, totally real included**. Route (the user's
  friend's): a $P$-point $u\in V(p_1,p_3)$ with balanced signs, a $Q_u$-isotropic plane in $S=\{T(v)=T(u^2v)=0\}$, a
  binary cubic gives a $P$-line in $V(p_1,p_3)$, a binary quintic gives $w\in V(p_1,p_3,p_5)$, and row B5 (cubic Bézier
  $(t^2,e_7t^3+e_9t)$ × quintic graph) draws $w$. That contradicts $T(w)=0$, $w\ne0$ when $\deg_P\alpha\in\{9,10\}$.
  Written proof, Lean plan and corrections to the friend's write-up: `D9-D10-quintic-graphs.md`. Supersedes the next line.
- *(Superseded 2026-12-24 by the line above, which needs only quintic graphs and reaches $r=9$ and decics.)*
  **Toolkit-conditional route for $r\le7$ (2026-12-22)** `[proof-review]` sketch: if $P$-coefficient sextic graphs become drawable (chart data-point drag in PowerPoint ≤ 2003 plus screenlocking; ruling pending), then $V_2$ has $P$-points whenever $r\le7$ (indefinite trace form over a Euclidean field), and $x^9=$ sextic closes $r=5,7$. See `../ppt-curves/PLAN-probes-screenlock.md` §4.
- **$r=9$ (totally real)**: open under the current toolkit, even over ℚ. Old `FRONTS/totally-real-nonics.md`. Closed under (R5) (the 2026-12-24 line above).

## Structural remarks

- **No resolvent-degree obstruction.** A construction uniform in the coefficients is not ruled out:
  $\mathrm{RD}(9)\le4$ (Hilbert/Wiman; Wolfson Thm 2.12, cited in `notes/algebraic/G1.md` (C5)), and the
  RD meta-wall (`notes/algebraic/Wall-Arith.md` Cor. 2) only bites once $\mathrm{RD}(n)$ exceeds the engines'
  parameter count. The obstructions in degree 9 are real ones: signature and Rolle.
- **Uniformity is close to forced.** Over $P$ there is no number-field arithmetic to use. By the
  generic-point transfer (`Wall-Arith.md` Thm 1 and its converse), at coefficient vectors whose entries are
  algebraically independent, "the root lies in $P$" amounts to a construction valid on an open set of
  coefficients. (That $P$ contains 9 algebraically independent numbers is conjectural, e.g. via Schanuel.)
  The practical consequence: aim for constructions valid on open chambers of each signature, as the
  degree-8 proof is.

## Status after session 1 (2026-12-22, `D9-session-1.md`)

*(Superseded in part by session 3: (T-D_K) below is false at $r=9$ (S122.3) and, given (C7), at $r=7$.)*

- **Case list over $P$:** open cases are $A_9$ $r=5$, $S_9$ $r=7$, and $r=9$ for $\mathrm{PSL}(2,8)$, $\mathrm{P\Gamma L}(2,8)$, $A_9$, $S_9$.
  Solvable nonics over $P$ (any $r$, via trig) and imprimitive ones are done `[exact]` + `[proof-review]`.
- **$r\le3$ holds over $P$**: S48.1 uses only that the base is Euclidean and closed under degree $\le8$
  `[proof-review]` (chain itself `[proof-audited][interval]`). Gap: the engine $x^9=$ quartic is in Lean only
  at exponent 8 (`Pptc/Octic/Engine.lean`); exponent 9 is the same proof.
- **Decisive-step lemma (signature form)** `[proof-review]`: the step that splits $f$ has degree $\ge9$; if
  it has degree 9 it produces a real root of $f$ and has the same $r$; transcendental steps never split $f$.
- **Single uniform target (T-D_K):** a $P$-line on the quartic $H_4(K)=\{p_1=0,\ 6p_4=p_2^2\}\subset\mathbb P^7$
  (then a quintic step gives a point of the D_K variety $X_K$; D_K = cubic Bézier $\times\ y=x^3$). Real lines on
  $H_4$ exist off the diagonals in every signature `[numerical]`, so the obstruction is only $P$-rationality.
- Attempt via lines through a point and the plane rulings of the second-order Klein quadric: break point is a
  $P$-point on the Fano curve $\Gamma_Q$ of lines on a $(2,3)$ threefold, natural maps of degree $\approx189$ `[heuristic]`.
  The cone variant ($\mathbb P^3$-sections of $H_4$ that are cones over plane quartics) has expected dimension $-1$;
  a numerical search found only degenerate solutions `[numerical]`.

## Status after session 2 (2026-12-22, `D9-session-2.md`)

- **Bézier × Bézier ($Z_K$) reaches every signature, including $r=9$** `[numerical]` (the ledger had "$r\le7$?").
- **Node form** `[exact]`: with one Bézier normalised to $N:(W^2,W^3-W)$, the engine's nonics are
  $g=s^4T(s)+L_q(T)(s)$, the image of an explicit polynomial map $\mathbb A^6\to\mathbb A^9$; $q$ is the node of the
  second Bézier. Conditions on the Tschirnhaus element $W$: the quadric $3p_2-p_1^2=18$, the octic
  $N(W-1)=N(W+1)$ (group law of $N$; free over $P$ by a real 9th root), and the node condition, which involves
  $e_6,e_7,e_9$.
- So $Z_K$ has lower codimension than D_K but its equations reach degree 9 in $W$ (it ties the *bottom*
  coefficients). It is **not** a better target than (T-D_K). Correction of session 1 §5.2: D_K is best by
  *degree*, not by codimension.
- **Relaxation** `[proof-review]`, feasibility `[numerical]`: without the node condition the route closes by a $P$-line in
  the quadric and an octic step, in every signature. The node condition is exactly "the Weierstrass partner is
  singular, i.e. drawable". This locates the obstruction of the smooth-partner reduction (`nonic-levels.md` §5,
  Lead C) as one explicit equation.

## Status after session 3 (2026-12-22, `D9-session-3.md`)

- **Audit:** sessions 1–2 missed archive result **S122.3** (`CLAIMS.md`): at $r=9$ real lines on $H_4$ are
  imprimitive, so (T-D_K) was already false at $r=9$. It holds over the new $P$ `[proof-review]`; its key identity
  is re-checked `[exact]` (`d9_h4_r9_rigidity.py`). Also relevant and missed: S122.4 (lines on $Q_5$, the surviving
  D_K line route) and S123.
- **Correction of session 1 §4.4:** existence of real lines does not make (T-D_K) "only a question of
  $P$-rationality". The real lines on $H_4$ form a family of real dimension 2 at $r=9$, **4 at $r=7$**, and 7 at $r=5$
  (complex: 7) `[numerical]` (`d9_h4_real_dims.py`, `d9_h4_line_dims.py`).
- **New, $r=7$:** every real line found passes through a singular point of $H_4$ (coordinates take 3 values, each 3
  times): 30 of 30 lines `[numerical]` (`d9_h4_r7_singular.py`). Conjecture **(C7)**: this holds for all real lines at $r=7$.
- **Σ-avoidance lemma** `[proof-review]`: for $G\in\{A_9,S_9,\mathrm{PSL}(2,8),\mathrm{P\Gamma L}(2,8)\}$ over any field, no rational
  line in $\mathbb P(K_0)$ contains a point with $\le3$ distinct conjugate coordinates. So no $P$-line on $H_4(K)$ meets
  $\operatorname{Sing}H_4$, in any signature. With (C7): no $P$-line on $H_4(K)$ at $r=7$.
- **(T-D_K) is open only at $r=5$** (smooth, Zariski-dense real lines). At $r=9$ it is false; at $r=7$ it is false given (C7).

- **Composite crossing (2026-12-30, Claude):** a sextic graph against a rotated sextic graph reaches totally real
  degree 12 in codimension 0 over $\mathbb R$ `[numerical]`. Fibres over a fixed generator have $1,19,330$ points for
  $d=2,3,4$ `[exact mod p]`, so the route needs a $P$-point on a 10-dimensional variety (`Composite-crossing.md`). The count $n-12$ and the
  degree-9 fibre were already in `algebraic/H1.md` and `algebraic/H-deg9.md`; see also `generalization/MUTUAL-GRAPHS.md`.

## Next steps

0. **Toolkit decision (2026-12-24).** Under (R5) (P-coefficient quintic graphs) (D9) and (D10) hold
   (`D9-D10-quintic-graphs.md`). F5 already realizes P-coefficient sextic graphs in the UI under Jason's rulings. Ask
   Jason to add (R5) or P-coefficient `poly_graph` to `Defs.lean`, and get an independent audit of the note. Items 1–4
   below matter only if the rule stays out.
1. Prove (C7): find a nonlinear real certificate, e.g. through the local real structure of $F(H_4)$ along the
   4-dimensional family of lines through $\operatorname{Sing}H_4$ (`D9-session-3.md` §4.4).
2. Run the real-dimension test on the other line targets: lines on $Q_5$ (S122.4) at $r=7,9$, and lines in $L_{135}$ (T2).
3. $r=5$: (T-D_K) open, no real obstruction. Combine with the $\mathrm{PSp}_4(3)$ reduction (`Nonic-five-cubic.md`).
4. Partner search for Bézier × Bézier (session 2, smooth Weierstrass partner).
5. Formalize T1 at exponent 9 when formalization is reopened.
