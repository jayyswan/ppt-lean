# Beyond octics: polynomials of degree ≥ 9 over $P$

Separate research track, opened 2026-12-22 at the user's direction. It is **not** wall research:
`AGENTS.md` §5 (wall discipline) does not apply here. The other rules of `AGENTS.md` §§1–4 do
(epistemic tags, retractions, scripts in the repo, LOG entries).

Notation (`AGENTS.md` §2.1, from 2026-12-22): $P$ = all `PConstructible` reals (transcendentals
included), $P_{\mathrm{Alg}} = P\cap\overline{\mathbb Q}$. Older notes write $P$ for $P_{\mathrm{Alg}}$ and
$P_{\mathrm{all}}$ for $P$.

## Goal

**(D9)** Every real root of a polynomial of degree 9 with coefficients in $P$ lies in $P$.

More generally **(Dn)** for degree $n$. (D9) would extend the current degree-8 theorem from 8 to 9.

## What is known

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
  *To check:* that no step uses arithmetic of $P_{\mathrm{Alg}}$, so that it holds over $P$ as written.
- **$r=5$**: open. `notes/algebraic/Nonic-five-cubic.md` states its reduction for $F=P_{\mathrm{Alg}}$ or $P$:
  one $F$-line on a cubic surface $S_{x,L}$ whose 27 real lines have group $\mathrm{PSp}_4(3)$ closes the case
  `[proof-review][interval]`. Follow-ups: `Nonic-five-twisted-cubic.md`, `Nonic-five-eckardt.md`.
- **$r=7$**: open. The trace quadric $\{p_1=p_2=0\}$ has signature $(7,1)$ and no real lines (`S44.1`),
  and $x^9=$ quartic has at most 5 real roots (Rolle). Surviving engines: old `nonics-over-P.md` §3.
- **$r=9$ (totally real)**: open, even over ℚ. Old `FRONTS/totally-real-nonics.md`.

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

## Next steps (not started)

1. Check that the $r\le3$ chain works over $P$ as written (above).
2. $r=5$ over $P$: choose a line on $S_{x,L}$ continuously across the $r=5$ chamber, or find a way
   around needing one.
3. $r=7$ and $r=9$: engines that can produce 7 or 9 real roots from data over $P$ (old
   `engines-and-ppt-primitives.md` rows G, PH offset, Engine S).
