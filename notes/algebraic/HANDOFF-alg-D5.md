# HANDOFF-alg-D5: B3's leftovers on the line surface (PLAN-degree9 D5)

Backend: Python (numpy, mpmath), user-approved because the Wolfram MCP times out at 60 s.

- 2026-11-13 start, after D4. Read B3.
- sigma11 count (good lines of X cap H) by Newton from random complex starts, seeds 1-5:
  - 1466 distinct, 952 real, still growing;
  - all refined at 45 digits to residual < 1e-38, so nonsingular and isolated;
  - hence deg S >= 1466.
- Serrano: C^2 = m^2 deg S > 81, so any F-rational g^1_k (k <= 8) on a smooth curve in |mH|
  extends to a pencil on S with D.H <= 8.
- Classes: Gamma_7 in |42H|, Gamma_{2,4} in |8H|.
- q(S): the cylinder source H^3(X) = 0, so q = 0 is expected (heuristic).
- Open: does S have a pencil with fibres of Pluecker degree <= 8? Wrote D5.md; scripts in
  scripts/D5_*.py.
- Second pass (user: finish D5):
  - intended a Castelnuovo + adjunction kill of pencils (p_a <= (d-1)(d-2)/2 against 1 + 13d/2);
  - jump locus on pairing components: a curve J' plus 2-dim special loci; the latter explain B3's
    -8460;
  - branch probe with +/- controls: S passes through generic J' points (ratio constant ~1), not
    through the 2-dim loci;
  - so K_S = 13H - 3R (R = sum J'_pi), and the kill fails: a pencil would need
    R.D >= d(16-d)/3, which upper bounds do not exclude;
  - deg J'_pi >= 52.
- D5 still open; needs NS(S) or the components of R (Macaulay2/Singular, not installed).
- Third pass (2026-12-16, Claude Code; recommendation "finish D5"):
  - [Proof] Hodge index: at most one fibration with fibre Pluecker degree <= 8 once deg > 128, since
    D1.D2 <= 2 d1 d2 / h < 1. So it is invariant under the full stabiliser. A9 (or PSL(2,8)) then
    fixes every fibre. Hurwitz (A9: genus <= 21) / span + Castelnuovo (PSL(2,8): genus <= 2) leave no
    invariant curve of degree <= 8. **D5 closed negatively**; no NS(S) needed.
  - Numerical monodromy (scripts/D5_monodromy.py, D5_monodromy_verify.py):
    - S is irreducible (clean graph: 13,922 of 13,946 lines in one component after 5 loops);
    - deg S >= 13,946 (2432 real).
  - New components of F_1(X) [proof]:
    - 12,960 zeta7-planes <L_s, e_i - e_j>;
    - the Laurent component <t, 1/t>, sum t^{+-1,+-3,+-5} = 0. It is non-reduced in Z; degree >= 4222,
      one orbit (scripts/D5_laurent.py);
    - 36 three-dimensional cones through the singular points e_i - e_j of X.
  - Gap left: Serrano on a possibly singular S (nef-and-big version not checked).
