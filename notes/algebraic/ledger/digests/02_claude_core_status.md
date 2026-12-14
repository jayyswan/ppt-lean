# Digest 02 — Claude Real Algebraics: core living status (through session 123)

**Provenance.** Extracted faithfully from the authoritative Claude Real Algebraics project, files under
`notes/imports/RealAlgebraicsProject/claude/`:

| File | Length | Date / provenance |
| --- | --- | --- |
| `Start here.md` | 135 lines | rewritten Dec 1, 2026 (after session 89, Arya approved); §3 header updated through session 123 |
| `Claims ledger.md` | 186 lines | started Dec 1, 2026 (after session 89); statuses through session 123 |
| `Landscape - controlled totally real points (Taylor-type).md` | 77 lines | written Nov 30, 2026 after session 84, in conversation with Arya; §6–§11 update after sessions 85–90 |
| `MathOverflow post draft - trinomial closure.md` | 32 lines | draft; thread posted Nov 30, 2026 |

Status tags (defined in the summary header and the ledger): *unchecked* (the project's own argument, not checked
against a source), `[Lean]`, `[repo paper]`, `[numerical]`, `[exact]`, `[exact mod p]`, `[interval]`, `literature`
(a cited theorem, hypotheses checked as noted). Audit verdicts: **confirmed**, **confirmed with minor gaps**,
**gap**, **wrong** (then retraction). A `—` in an audit field means nobody has independently re-checked the claim.

Two structural facts: per-session history lives in `Condensed summary - plan and progress.md` Section 0 and the
frozen `Sessions <a>-<b> results (frozen).md` archives; `Start here.md` is deliberately capped near 15k characters
and carries only the goal, allowed steps, open-case table, session order and open questions for Arya. The ledger is
a *dependency map*: proofs and context stay in the summary or archives.

---

## 1. State of Play as of Session 123 (Dec 10–11, 2026)

### 1.1 Goal, scopes, standing epistemic rule
- **Goal:** every real algebraic number is P-constructible, i.e. **P is real closed**. P is the field of real
  algebraic P-constructible numbers; P-constructibility is treated as a **black box** given by the facts and tools
  below (never reason about how it is realised).
- **Scope (i):** rational polynomials — enough for the **rational degree bound** (the near-term target: nonics,
  then decics and beyond over ℚ).
- **Scope (ii):** over P — needed for towers.
- **Only unconditional results count** (Arya, Nov 21). A result conditional on an open conjecture (e.g.
  Colliot-Thélène, S65.4) is **not a milestone**.
- Rational-shape families are used only for rational polynomials (scope (i)).
- **Attack the open problem, don't route around it** (Nov 18). Each main-line session names **one mechanism** that
  would produce a P-point, states what it needs, and runs a **test that can fail**. An obstruction counts only if it
  kills a named mechanism. "No known mechanism" is the problem itself, never a reason to close a line.
- **Selection rule** (Arya, Dec 9, repeating Dec 7): choose the target by which one, if solved, moves the goal (new
  numbers into P, entries of the open-case table), *not* by what fits in one session; plan multi-session work with
  intermediate milestones; do not reject a target as too hard for a session.
- **Charpoly check (S51):** before claiming a chain closes a case, write the charpoly shape of its endpoint (V_k in
  degree n feeds x^n = degree n − k − 1) and name the engine.
- **Progress check** (every 5th session: 90, 95, …; from session 112 replaced by the main line's checkpoints):
  compare frontier statement and open-case table with five sessions ago; if neither changed, say so and propose a
  change of approach (different target, different track, or an audit).
- **Audit** (every 5th session, offset 92, 97, …; from session 112 run in parallel by a background agent): a fresh
  agent that has not seen the work re-checks the top unaudited ledger entry and records the verdict there.
- **Ask before** attaching, cloning or reading any repository (jayyswan/ppt-lean was read on Nov 17). Toolkit
  questions go to Arya; do not derive them.

### 1.2 What P is known to absorb (the allowed steps)

**Facts 1–7** (given; Arya, research plan):

1. P is a field containing L, the real numbers in ℚ^solv.
2. Real roots of x^D + ax + b, a, b ∈ P.
3. Real roots of polynomials of degree ≤ 8 over P.
4. x^D = cubic.
5. U(t)³ + λU(t)² + V(t)² = 0 (degree 9; Bézier × Bézier).
6. Fact-6 decics.
7. T_p(x) + aT_q(x) + c = 0, real roots **in [−1, 1] only** (Arya's wording; S102.1).

**Repo tools T0–T7** (summary Section 1):
- **T0** rational nonics with a nonreal root `[Lean]`.
- **T1** graphs of P-quartics are curves (Lemma Q) `[Lean]`.
- **T2** power laws with exponent ±1/2 (odd degree-9 engine; one P-line in L_135 off the pairing spaces closes a
  totally real nonic).
- **T3** odd-Tschirnhaus chain.
- **T4** three pairs.
- **T5** eggs.
- **T6** row E.
- **T7** **Engine S**, the five-term sine row A cos pθ + B sin pθ + C cos qθ + D sin qθ + E (4 P-dials; degree 2p
  in t = tan(θ/2), or 2p − 1 with a root at θ = π; all roots real when (|C| + |D| + |E|)² < A² + B², S91.4).
- Plus **Engine O** (S37–S40).

**Derived step:** nonics over P with **≤ 3 real roots** (S48.1–S48.2; **audited session 112: confirmed**).

**Genus one (S115.1–S115.2):** a real genus-one curve over P with a point over a solvable extension of a number field
of definition inside P has dense P-points (a solvable point is a P(i)-point, and index 2 suffices); so
(G1) ⟸ solvable points on genus-one curves over real number fields, and unconditionally every C ∈ Sha(E/ℚ) with E
semistable or of analytic rank ≤ 1 has dense P-points (Çiperiani–Wiles). **S115.7: these points lie in the real
solvable closure, so no new number enters P; statements about curves only.**

**Genus ≤ 7 (S116.3):** a curve over P of genus ≤ 7 with a smooth real point and a P-rational divisor of degree 8
(for instance from a P(i)-point, i.e. a solvable point) has dense P-points.

**PSL(2,8) (S116.2, S116.4):** PSL(2,8) is minimal simple, so entry is all-or-nothing; the only PSL(2,8)-curves of
genus ≤ 30 have genus 7 (Macbeath) and 15, and Macbeath twists of totally real fields have **no** real points.

**Toolkit rules** (Arya):

1. Any P-affine map on any curve.
2. ℚ-graphs of degree ≤ 6 only, and **no quintic graphs with P coefficients**.
3. Any two toolkit curves may be crossed.
4. Béziers of degree ≤ 3 (general cubic Bézier with P control points allowed).
5. P is closed under trig, exp, log.
6. Power curves y = c·x^{p/q}, any rational exponent.
7. Created on x ≥ 0 including the origin, then affine maps and offsets freely.
8. Arc-length tracing and measuring on drawable curves (use only when a construction needs it; do not steer toward
   arc lengths).

Offsets, eggs and cubic Béziers are primitives. **Serret curves are not available.** Full text: summary Section 1a.

### 1.3 Closed and open cases (the open-case table, unchanged since session 51)

**Closed:**

- degree ≤ 8 over P;
- nonics over P with ≤ 3 real roots (on paper, audited S112.4);
- nonics over ℚ with a nonreal root (Lean).

**Open:**

| Scope | Open cases |
| --- | --- |
| Nonics over P | A_9 r = 5, S_9 r = 7, A_9 r = 9, PSL(2,8) r = 9 |
| Decics over P | A_10 r = 2, 6, 10; S_10 r = 4, 8 (all of them) |
| Nonics over ℚ | totally real with group PSL(2,8), PΓL(2,8), A_9, S_9 |
| Decics over ℚ | open |

Equivalently for the over-P nonics (Thm C, GAP-checked): open nonic cases over P are PSL(2,8) r ∈ {1, 9},
A_9 r ∈ {1, 5, 9}, S_9 r ∈ {3, 7}; the r = 1 and r = 3 entries are removed by S48 (≤ 3 real roots).

**Primary r = 9 test polynomial (PSL(2,8), summary Section 7):**
x⁹ − 3x⁸ − 12000x⁷ − 295072x⁶ + 27805575x⁵ + 1157871573x⁴ + 7683210630x³ − 82305140040x² − 848281897593x
− 1186350537195.

### 1.4 The frontier as one statement

**The chain.** Goal ⟺ (A) ℚ^{tr} ⊆ P ⟺ (B) (RG_S) for all nonabelian simple S with m(S) ≥ 9
⟺ (C) P-points on every M_{n,K}.
- **Goal ⟺ P has no proper totally real extension ⟺ ℚ^{tr} ⊆ P** (S81.1; **audited session 92: confirmed**; the
  first equivalence needs only facts 1–2, S92.2).
- ⟺ **for every nonabelian simple S with no subgroup of index ≤ 8, P has no real Galois S-extension**, written
  (RG_S) (S82.1; **audited session 97: confirmed**).
- ⟺ every twisted Chebyshev moment surface M_{n,K} has a P-point with a real conjugate in [−1, 1] (Theorem 43.1 as
  corrected by the **session-102 audit: gap**, S102.1; fact 7 reads off only roots in [−1, 1]; the extra condition
  is automatic for r ≥ 5, S102.2, so **every open case is unaffected**).

**Forms the plan works in** (S91; they need neither S43.1 nor S81.1; S91.1–S91.3 and S92.2 audited session 107:
confirmed):

- Goal ⟺ **(MS-2)**: for every n ≥ 10, every polynomial over P of degree n with exactly one (n odd) or two
  (n even) real roots has its real roots in P (S91.1; facts 1, 3, S48);
- ⟺ **(MS-C)**: every geometrically integral curve over P with a smooth real point has a P-point (S91.2; facts 1,
  2, through twisted trinomial curves);
- ⟺ **(MS-Sym)**: P absorbs the real roots of every polynomial of large degree d with group S_d over a number
  field inside P (S98.3; fact 2 and Hilbert irreducibility).

So **P real closed ⟺ P PRC**, and a disproof must prove non-density of P-points on a curve of genus ≥ 6 with
P-gonality ≥ 9 (Route 5, S98: no soft invariant survives).

**Price of r ≤ 2 is a doubling of degree:** the induction step at degree 2m contains the full degree-m problem, so
degrees 10–17 are purely primitive at r ≤ 2 and **degree 18 contains every open nonic case** (S91.3).

**Group form of the four open nonic cases:** they follow from (RG_S) for 21 groups; the totally real ones are
(RG_{A_9}) and (RG_{PSL(2,8)}) (S82.4). This sits just below Taylor's question (S = {∞}), which implies it; see
Section 4.

**What is ruled out on the uniform target M_{9,K}** (S87–S89): bounded first steps over uniruled bases
(cov.gon ≥ 12), one-parameter engines uniformly (M̂_9 simply connected), and uniform steps by any engine (they
restate the problem over k(M_9/S)). Progress has to use the **twisted P-structure per field K**.

**Session 90 progress check:** no change since session 85 (frontier since S82, open-case table since S51); for
PSL(2,8), rigid families are never totally real and RC-equivariant images in M_9 are impossible (S90.1–S90.3).
**Session 100 progress check:** no change (form only since S95, table since S51).

**S100.3:** an exotic simple group (PSL(2,8), PSL(2,11), M_11, …) enters P only through a *special* step (dial
point in the engine's thin set), so every real PSL(2,8)-field in P needs a P-point on a special-group cover of some
engine (genus 30 for trinomials, 346 along the fact-7 pencil, S100.4).

### 1.5 Main lines, checkpoints, current priorities
- **Main line from session 112: G1** (genus one over P: every real genus-one curve over P has a P-point; first open
  genus of (MS-C); ⟸ (T), real ℓ-torsion for ℓ ≥ 11). **Closed at session 116** (Phase B parked at the session-115
  checkpoint; Phase B′ suspended by S115.7).
- **Main line from session 116: P8**, totally real PSL(2,8) and PΓL(2,8) nonics (three entries of the open-case
  table; (T)_11 moves none). Milestones: **M-P0** one totally real exotic nonic field over ℚ in P; **M-P1** the
  test object; **M-P2** all over ℚ; **M-P3** r = 9 over P.
- Line sessions have **no one-session stop rule**. They continue from the working notes' §5 State and end by
  updating it. The line changes only at a checkpoint (every four sessions), by an argument that the current phase
  cannot work, or by Arya. Checkpoints: 115 (G1), 120 and 124 (P8).
- **State at session 123:** P8 Phase C2 (containment, per member) after a **negative line census** (S123.3). M-P0
  and M-P1 **not reached** at the session-120 checkpoint; the line "converges on targets, not numbers".
- **Immediate priority:** **session 124 is the checkpoint of line P8**; audit queue item 17 (S104.2, gonality
  ≥ 14) runs in parallel.
- Everything else is **parked** behind the main line: Route 7, (T)_11 (Phase B), the S106 leftovers, Direction 3(a)
  (circle-method attack, auxiliary cubic-type fibrations), and Phase B′.

### 1.6 Session chronology 91–123 (labels as used in the project)

| Session | Outcome (labels) |
| --- | --- |
| 91 | (MS-2) and (MS-C) proved with fewer dependencies than planned; degree-doubling price S91.3; Engine S added; Route 3a negative. |
| 92 | S81.1 confirmed by a fresh agent (S92.1); S92.2: totally real form needs only facts 1–2; S81.4 restricted. |
| 93 | Ranking at r = 2; H_A, V_C, Engine S (5, 1) first; every line of V_4 is a Laurent line, so V_4 → V_5 reaches only a 2-dial subfamily of T1; coupled isotropy lemma, first proved bound for (1b) (S93.1–S93.4). |
| 94 | Engine S (5, 1) has no chain (rotation is a symmetry; affine plane ⟨1, τ*⟩ absorbs one complex condition at degree 36); canonical-class census: one-step gonality bound reaches n for n = 11 and n ≥ 13, failing only at decics (V_5, Y_K, V_C) and Engine S (6, 1) (S94.1–S94.5). |
| 95 | Progress check: frontier changed in form only, table unchanged since S51; (1c) closed. Kummer overalgebras restate the problem for their base; one new odd tetranomial family, dominated. Weight orbits give one radical cut per torus. Chain-stall lemma: V_k uniruled only while k(k+1)/2 < n, whatever the cut degree; T1 chains close exactly n ≤ 9 (S95.1–S95.5). |
| 96 | Route 3c closed, negative. Realising a fixed algebra as a fibre in \|D\| is a twist of Ĩ_D ⊂ C^d with K ≡ π*O(2g − 2) for every d; only curves of genus ≥ g lie on it. Rational curves of x-degree ≤ 8 add nothing (pencil push-forward + fact 3); x-degree ≥ 9 has negative expected dimension (S96.1–S96.5). |
| 97 | Audit of S82.1: confirmed, minor gaps (S97.1). Real solvable layers need only facts 1, 2 (D = 2) and 7; fact 3 only gives m(S) ≥ 9; remarks (b)–(d) checked exactly in GAP (S97.3). |
| 98 | Route 5 closed, stop rule met. Local, archimedean, height and cohomological invariants void on fields containing L; composition-factor fields PRC once fact 2 forces all alternating groups, so they die by S91.2; parameter and branch-count invariants vacuous. New form: real closed ⟺ PRC ⟺ (MS-Sym). Fact 2 meets PΓL(2,8), M_11 only finitely often per number field (genera 30, 777) (S98.1–S98.6). |
| 99 | Route 4 closed, negative. The real (2,2,2,3) PSL(2,8) family is ℚ-rational and explicit, but the row tested does not contain it; containment would only give P-points on twists of a non-rational surface (S99.1–S99.6). |
| 100 | Progress check: no change. Composition-factor lemma with exact generic groups of the engines; X_{PΓL(2,8)} of genus 346 along the fact-7 pencil; change of approach (S100.1–S100.5). |
| 101 | Route 3b closed. Dominated-locus theorem rigorous but vacuous on the frontier (targets are twists of one curve per degree); uniform form conditional on RD(n) → ∞ and otherwise Hilbert-13-hard; every crossing row tested has generic group S_n (S101.1–S101.5). |
| 102 | Audit of S43.1: **gap**. Fact 7 covers only real roots in [−1, 1]; corrected S43.1′ needs a P-point with a real conjugate there; automatic for r ≥ 5 by convexity outside [−1, 1], so nothing open changes (S102.1–S102.4). |
| 103 | Route 6 first test, negative. Over any dial curve with family group A_9 or S_9 the PΓL(2,8) cover has no rational component (exact enumeration), so rational curves on special covers are PSL(2,8)-subfamilies of the engine; in fact 7 these branch only at (0, ±1) and infinity, no line or conic through both points works, expected dimension negative (W1, not arithmetic). P-density is about P-gonality ≤ 8, not genus (S103.1–S103.5). |
| 104 | Route 6 closed. Belyi maps and 3-point fibres are the curve form (W3; dessin restatement of the goal). X_{PΓL(2,8)} along the fact-7 pencil has geometric gonality ≥ 14 for all but finitely many a (K_15 minor in the dual graph of the a → 0 degeneration; Baker specialization, treewidth ≤ gonality), so fact 3 cannot make it P-dense (S104.1–S104.3). |
| 105 | Progress check: no change for the fourth time, every plan route closed. S105.2: every point of a special cover of a totally real engine over a P-dial value in the totally real region is a P-point (splitting field in P), so the P-density payoff of S103.4/S104 is vacuous; exotic content is in ℚ-points and bounded-degree points. Route 7 first test negative: no member with group ⊆ PΓL(2,8) in fact 7 over ℚ (12.5 million, small height), over ℚ(√2), ℚ(√5), or in odd Engine S (5, q). Change of approach with options A–D, §7 (S105.1–S105.4). |
| 106 | Direction 1 at ℓ = 11, stop rule met. Isogeny transport is W3. **(T) at ℓ ⟺ the parabolic 3-point cover X_0(4ℓ) → X_0(4) is absorbed** (j(u) = 256(u² − 3)³/(u² − 4); branched only at three cusps of type (ℓ, 1), r = 2, genus (ℓ − 3)/2). Only five degree-12 engines have 11-cycle germs, all on the dial boundary (Hajós, Newton, defect census). Trinomials fail on the X_0(4) route; fact 7 lines and conics fail except the X_0(2)-conic datum (undecided); rest is W1. ℓ = 11 recorded open with the reduction (S106.1–S106.5). |
| 107 | Audit of S91.1–S91.3, S92.2: **confirmed**, minor dependency corrections (S107.1). S107.2 [exact]: possible groups at minimal signature over P in degrees 9–18; exotic targets PGL(2,11) (12), PSL(2,13) (14), PSL(2,16) (17), the first two with the shape of (T) at ℓ = 11, 13. |
| 108 | Direction 3, first test; stop rule met for fibrations of V_K, W_K themselves. Every unconditional fibration theorem needs a fibration with rationally connected generic fibre. On V_A hyperplane pencils have rank 0 but Calabi–Yau fibres, and an RC fibration needs a maximal singularity; none over the ordinary blow-ups of the nodes (n ≤ 4) or singular lines (n ≤ 2) [exact mod p]. General (3,5) Fano 6-folds are superrigid (Pukhlikov); V̄ is not covered. Survives: an auxiliary Y ⇢ V_A with an RC fibration and cubic-type fibres (S108.1–S108.5). |
| 109 | Direction 2, stop rule met. Trinomial incidence I_{C,n,m} is birationally a bundle with rational fibres over 𝒢_C = (Cⁿ × Γ_n)/S_n, Γ_n the smooth complete intersection (2, …, n − 2) of ordered trinomial roots (a Belyi cover of signature (2, n − 1, n)); K_{𝒢_C} ample for g ≥ 2 and every m. Degenerate locus is the vertex of a cone over the frontier curve Γ_{A_0}: arcs out of it need a P-point of Γ_{A_0}; non-reduced degenerate points are étale-local, curves through them are S96.2 root curves (S109.1–S109.5). |
| 110 | Progress check: **no change for the fifth time**; Directions 1, 3, 2 each met their stop rule in one session at W3; Direction 4 pulled forward and done. In the model field T (facts 1–3, no fact 7) a real cyclic layer K of prime degree p ≥ 11 enters at one trinomial step with even block size (parity lemma: complex conjugation preserves blocks; n ≡ 0 mod 2p, both real roots in one block), so 2cos(2π/23) ∈ T ⟺ a T-point on a twisted block curve Z_{K,m} (genus ≈ 10¹⁷): (MS-C) shape, stop rule met. Hölder's casus-irreducibilis proof fails for trinomials at subfield rigidity: x⁶ + 49x − 49 carries ℚ(2cos 2π/7) [exact] (S110.1–S110.5). |
| 111 | Direction 5, stop rule met; **W1 confirmed for towers**. An offset tower read by a line is an order-free sum of single offsets of the base in j metrics (metric normal form [exact]); its readout field is the residue field of a closed point of D_j, the fibre product of the square-root covers; generic group S_D (uniform position; exact at D = 16, 40, 28, 72); dial count 3j (parabola) or 3j + 2 (cubic Bézier) modulo Möbius [exact]; natural special families harmless. Square-class reduction: a tower step brings in only the field of a square-closed sub-tower zero, which for degree ≥ 10 needs points on genus-one layer curves. All five directions met their stop rules in their first session (S111.1–S111.6). |
| 112 | Main line G1 Phase A, first session: G_{P(i)} is projective, and for ℓ ∈ B(E) all computable cohomology vanishes, so **(G1) ⟺ (T) or every affine E[ℓ] ⋊ Γ extension of P is of point type**; the converse of S86.3 is a question about which extensions P has, not decided (M-A in its second form). Minimal instances of (T)_11 exact: f(x) = x¹² + 22x¹⁰ − … − 237699 (PGL(2,11), no intermediate real field) and j on the two arcs of X_0(11)(ℝ). Audit of S48.1 + S48.2: **confirmed** (S112.1–S112.5). |
| 113 | Phase A complete (A2 literature: nothing applies) and Phase B1 complete. Every proper subgroup of PGL(2,11) containing complex conjugation is solvable [exact], so **(T)_11 at E ⟺ a P-point over j(E) on any one of X_0(11), X_ns^+(11), X_{S4}(11), X_s^+(11)** (genera 1, 1, 1, 2), with one common j-image J(P); block lemma and engine feasibility for the entry step; trinomial block curves of genus ≥ 59 009; first search over ℚ negative; S112.3(b)'s real-place column corrected. Audit of S88.1: **confirmed with minor gaps** (S113.1–S113.9). |
| 114 | Phase B4: Halberstadt's j-map of X_ns^+(11) checked, its fibre over the test value is the D24-field of the test curve (420 primes); five real points over every real j, four folds over 1728; X_ns^+(11) = 121b1 has CM by ℚ(√−11), so its P-points form a divisible group with all real torsion; **B4 closure lemma: group law, division, Hecke operators, isogenies and twists act inside J(P), so B4 cannot generate J(P); (T)_11 for all E needs entry steps (B2/B3)**. Audit of S87.2: **confirmed** (Cayley–Bacharach improvement to ≥ 22 is *unchecked*) (S114.1–S114.6). |
| 115 | **Checkpoint of line G1:** M-B1, M-B2 not reached, **Phase B ((T)_11) parked**. **S115.1:** a solvable point on a genus-one curve over P gives dense P-points with no reality control; (G1) ⟸ (Sol_ℝ). **S115.2:** unconditional new class Sha(E/ℚ) for E semistable or analytic rank ≤ 1 (Çiperiani–Wiles). S115.3: all genus-one curves over ℚ ⟸ Çiperiani–Wiles over totally real solvable fields. New Phase B′ (solvable side), milestone M-B′1. Audits: S80.1 **confirmed**, S88.2(b) **confirmed with a minor gap** (S115.1–S115.6). **Correction S115.7: the points lie in the real solvable closure, so S115 adds no number to P; Phase B′ suspended.** |
| 116 | Re-plan. **New main line P8, totally real PSL(2,8) and PΓL(2,8) nonics** (three entries of the open-case table; (T)_11 moves none). Phase A1–A2: minimal simplicity and entry (S116.2); genus-7 index lemma (S116.3); **the rigid (2,3,7) PSL(2,8) nonic has one real root on every real fibre, so Macbeath carriers are dead for r = 9** (S116.4, [exact]). Audit of T3 for n = 9: **confirmed** (S116.5), signature condition now a theorem (S116.1–S116.6). |
| 117 | Line P8 Phase A3–A4. S117.1: S90.1 shows no three-point PSL(2,8) family is totally real, so the (2,3,9) carriers die like Macbeath. **S117.2: with only real branch points a PΓL(2,8)-family is a PSL(2,8)-family; with an outer order-3 conjugate pair, genus-0 totally real PΓL(2,8) families exist (signature (2⁴1, 3²1³, 2⁴1, 3²1³), [exact] on the monodromy level).** S117.3: D_K pencils carry no totally real exotic family. S117.4 [exact]: no member of the D_K row over ℚ with group inside PΓL(2,8) among 71.8 million (3.1 million totally real). Audit: S93.1 **confirmed**, S93.2 **confirmed with minor gaps** (S117.5). |
| 118 | Phase B2 begun. S118.1 [exact]: the genus-0 PΓL(2,8) family (2⁴1, 3²1³_out, 2⁴1, 3²1³_out) has a Nielsen class of 48 in two braid orbits; **each Hurwitz component has genus 3**, so over ℚ the family gives finitely many covers unless the relabelling quotient H′ has genus ≤ 1. S118.2 [numerical]: 14 explicit covers φ = x·B²/A² at one modulus with monodromy of order 1512 (seeds in `runs118.log`), none real yet; same ramification shape also has A_9 components. Audit of S94.4: **gap** (S118.4). |
| 119 | Phase B2: **the family is explicit and rational over ℚ.** S119.1 [exact]: the relabelling quotient H′ has **genus 0** (not 2–3 as feared in S118.3). **S119.2: H′ ≅ ℙ¹_ℚ with an explicit degree-24 Belyi map μ = R(S)**; totally real type for S ∈ (0, S*), S* ≈ 0.859. S119.4: base conic X² + 3Y² = 6/(1 + μ), with ℚ-points for a norm condition on S. **S119.5 [exact]: two totally real PΓL(2,8) nonic fields over ℚ from S = 2/3**, the first M-P0 test fields from the family (in P not yet known). Audit of S95.4: **gap** (S119.7). |
| 120 | **Checkpoint of line P8.** M-P0, M-P1 not reached; the line converges on targets, not numbers; continue with **Phase C, containment**, uniform form first. **S120.2: the S119 members x·B² − λA² are the crossings of the graph of the rational function A/B (Ã, B̃ real P-quartics with interlaced real roots) with the parabola pencil x = λy², so drawability of such graphs would put the whole family into P (question to Arya, §7).** S120.3: only two base changes have rational root curves (φ, and ψ(w) = w·B̃(w²)/Ã(w²)); S120.4: no pencil on a polynomially parametrised toolkit curve carries either. Audits: S96.1, S96.3 confirmed, S96.2 minor gap (S120.6). |
| 121 | Phase C1. S121.1 [numerical]: real normal form of the S119 cover at S = 2/3 (ℓ′ = X·B̃²/Ã², interlaced negative roots, nine real roots on ℓ′ < 0). **S121.2: its scale-free invariants lie in F = ℚ(√(3·53·1069)) but the leading-constant-1 model does not; S120.2 "Field" is a gap (open).** S121.3: D_K members are norms of w − C(t) from genus-one curves w³ = −A(t). **S121.4: uniform containment in D_K (X moving) and fact 5 has negative expected dimension for every dial curve (W1); closing rows are of general type, Fano rows would contain every family (Tsen–Lang) but do not close fields.** Audits: S98.2–S98.3 both **confirmed with minor gaps** (S121.5). |
| 122 | Phase C2 begun. **S122.1–S122.2: S121.2 was a float slip (θ₀ in double precision); Z_{2/3} is exactly F-rational, F = ℚ(√169971), certified in PARI** (discriminant identity, 3²1³ at the outer pair, interlacing at both embeddings, S119.5 points ℓ′ ∈ F). **S122.3: real lines on Q₄ = 6p₄ − p₂² = 0 are imprimitive (|z_j| constant, χ_z = g(x³), by Cauchy–Schwarz), so no P-line on Q₄_K for primitive totally real K.** S122.4: real lines on Q₅ = 0 form a primitive 6-dimensional family; a P-line there (or a 4-secant P-line of D_K) would put K in P (core on a twisted Fano scheme); a closing row with a cubic in its Tschirnhaus ideal plus one equation of degree ≤ 8 would close all totally real targets. Audit of S100.3: **gap** (S122.5). |
| 123 | Phase C2, **line census: negative.** S123.1: the ideal of a Tschirnhaus variety is the extension of the row's weighted coefficient ideal (lowest degree = lowest weight). S123.2: the P-linear-space mechanism needs a cubic, i.e. a row with e₃ ≡ 0 of codimension 2 and residual weight ≤ 8 (cubic type). S123.3 [exact mod p]: no closing row qualifies (D_K weights 4, 5; G3_S degree > 43 for T_6). Audit of S103.1–S103.2: **confirmed with minor gaps** (S123.1–S123.5). |

---

## 2. Authoritative Claims & Theorem Registry

Faithful synthesis of `Claims ledger.md` (all five content sections plus the audit queue's verdicts). Ledger rules: a
session that adds a claim used by a reduction, a closure or a Dropped decision adds a row; a **retraction is
recorded here first**, with every dependent row marked; an audit re-derives the claim without reading the original
argument first, then compares, and writes **confirmed** / **gap** (with note) / **wrong** (then retract).

### 2.1 Inputs (given, not ours to check)
- **F1–F7** — Facts 1–7 (P a field ⊇ L; trinomials; degree ≤ 8; x^D = cubic; fact 5; fact 6; T_p + aT_q + c, real
  roots in [−1, 1] only). *Status:* given (Arya, research plan). *Used by:* everything.
- **R1–R8** — Toolkit rules (1)–(8) (Arya, Nov 20, Nov 21, Dec 1). *Status:* given. *Used by:* row definitions,
  S62–S89.
- **T0** — Rational nonics with a nonreal root are closed. *Status:* `[Lean]` (read, not compiled here). *Used by:*
  open-case table (ℚ).
- **T1** — Graphs of monic P-quartics are constructible curves (Lemma Q). *Status:* `[Lean]`. *Used by:* S44, S48,
  row G.
- **T2** — Power laws with exponent ±1/2; odd degree-9 engine; one P-line in L_135 off the pairing spaces closes a
  totally real nonic. *Status:* `[Lean]` n = 7, 8; `[repo paper]` n = 9. *Used by:* Engine O route, Key facts.
- **T3** — Odd-Tschirnhaus chain: dense P-lines on X, dense P-points on L_135(ℝ). *Status:* `[Lean]` n = 7, 8; n = 9
  *unchecked* + `[numerical]` (S25.1); **audit (S116.5): confirmed**: p, q ≥ 2 on L_135(ℝ) proved (inertia
  p = #pos − 1 − [p₋₁ > 0]; Descartes on e1 = e3 = e5 = 0), transversality (D_Y generically reduced, real zero at a
  smooth point, ΣY⁴v ≠ 0) argument + `[numerical]` (12 points); `t3_n9.py` reproduced. *Used by:* Fano/CY targets,
  path 1 item (1). (T4 three pairs, T5 eggs, T6 row E have no separate ledger row; T7 below.)
- **T7** — **Engine S**: real roots of A cos pθ + B sin pθ + C cos qθ + D sin qθ + E with P-dials, read by
  t = tan(θ/2) (degree 2p, or 2p − 1 with a root at θ = π); all roots real when (|C| + |D| + |E|)² < A² + B².
  *Status:* `[repo paper]` (Theorem C1); odd degree and all-real checks `[exact]` (S91.4). *Used by:* step list (ii)
  of the research plan; Route 1 (1a′).

### 2.2 Closures (what is done)
- **Thm C** — The open nonic cases over P are PSL(2,8) r ∈ {1, 9}, A_9 r ∈ {1, 5, 9}, S_9 r ∈ {3, 7}. *Status:*
  proved, GAP-checked. *Depends on:* F1, F3. *Audit:* —.
- **S48.1** — For any nonic K over P of signature r, the S44.2 chain reaches V_4 (x⁹ = quartic) with steps ≤ 8 once
  four open real conditions (C1)–(C4) hold at one real point. *Status:* *unchecked* (complete). *Depends on:* T1, F3,
  S44.2. *Audit:* **confirmed** (session 112, fresh agent, S112.4): every step of degree ≤ 6 or a square root, real
  roots, over P, uniform in K through r only; minor: Q_{f0} ≠ 0 implicit, singular fibres harmless, primitivity of K
  unnecessary.
- **S48.2** — (C1)–(C4) hold for r = 1, 3. *Status:* `[interval]` (`cert48.py`; rerun by the session-112 auditor).
  *Depends on:* S48.1. *Audit:* **confirmed** (S112.4): CERTIFIED True for (r, seed) = (1,1), (1,2), (3,1), (3,2)
  with mpmath.iv at 203 bits; negative control fails.- **⇒ (derived step)** — **Nonics over P with ≤ 3 real roots are closed** (the only derived step). *Status:*
  S48.1 + S48.2. *Audit:* **confirmed** (S112.4).
- **S51.1** — In degree n, V_k is the Tschirnhaus variety of x^n = (degree n − k − 1); retracts S49.4, S50.3 and the
  degree ≥ 10 / padding consequences of S49–S50. *Status:* elementary + `[numerical]` (Newton's identities).
  *Audit:* retraction in force.
- **S115.2** — Every genus-one C/ℚ with C(ℝ) ≠ ∅, E = Jac C semistable or ord_{s=1} L(E, s) ≤ 1, whose ℓ-components
  for ℓ ≥ 11 with ρ̄_{E,ℓ}(G_ℚ) ⊇ SL_2(F_ℓ) lie in Sha(E/ℚ), has dense P-points (all of Sha(E/ℚ) in particular);
  first class beyond S86.3. *Status:* literature (Çiperiani–Wiles, Duke 142 (2008), Thms 0.0.1, 0.0.2) +
  *unchecked* (short). *Depends on:* S115.1, S86.2. *Audit:* —. **S115.7: the points lie in L, so no new number
  enters P; a statement about curves only.**

### 2.3 Reductions of the goal (the frontier statement)

The chain: goal ⟺ (A) ℚ^{tr} ⊆ P ⟺ (B) (RG_S) for all S with m(S) ≥ 9 ⟺ (C) P-points on every M_{n,K}. **An error
in S43.1, S81.1 or S82.1 changes what the project is trying to prove.** Since session 91 the goal also has two forms
depending on none of these: (D) (MS-2) and (E) (MS-C) (S91.1, S91.2; facts 1–3 and S48 only). Session 98 adds
(F) (MS-Sym) ⟺ PRC (S98.3; fact 2 and Hilbert irreducibility over number fields only).
- **S41.1** — Versality over P is vacuous if the goal holds; no non-versality statement can be proved without
  disproving the goal. *Status:* *unchecked* (elementary, complete). *Depends on:* F1–F7. *Used by:* method (why only
  real obstructions count). *Audit:* —.
- **S43.1** — **Theorem 43.1:** goal ⟺ every twisted Chebyshev moment surface M_{n,K} (K primitive of odd degree
  n ≥ 9 over P) has a P-point; M_{n,K} has smooth real points for every r. **Corrected (S43.1′, S102.1): a P-point
  with σ(y) ∈ [−1, 1] for some real place σ**; M′_{n,K} has smooth real points for every r. *Status:* *unchecked*
  (elementary, complete); n = 9 data `[exact]`; S102.2 `[exact]` census. *Depends on:* F1, F3 (also square roots),
  F7 **read per root, in [−1, 1]** (T7). *Used by:* S87–S89, every M_{9,K} statement (not S81.1: S92.1). *Audit:*
  **gap** (session 102, fresh agent, S102.1): fact 7 covers only real roots in [−1, 1], and M_{n,K} has real points
  (r = 1, 3) with every real conjugate outside, so (PRC_Ch) ⟹ goal was unproved; fixed by S43.1′. By S102.2 (at most
  four real roots of T_n + ax + c outside [−1, 1]) S43.1 = S43.1′ for r ≥ 5: every open case, the totally real forms
  and all geometric statements on M_{n,K} are unaffected (S102.3). Rest of the proof confirmed. **Arya (Dec 6): no
  hyperbolic readout exists in the toolkit (catenary not constructible), so S43.1′ is final.**
- **S81.2** — T_n(x) + ax + c has monodromy S_n for every n; M_{n,K} geometrically integral. *Status:* *unchecked*
  (elementary) + `[numerical]` n ≤ 24. *Depends on:* F7. *Used by:* S81.1. *Audit:* —.
- **S81.1** — **P real closed ⟺ no proper totally real extension ⟺ ℚ^{tr} ⊆ P** (Moret-Bailly with Σ = {σ0} on the
  open part of M_{n,K}; (3) ⇒ (1) by PRC of ℚ^{tr}F0). *Status:* *unchecked* (short; cited theorems). *Depends on:*
  S81.2 (or uniform position), F7, Moret-Bailly, Pop, Prestel Thm 3.1 (finite extensions); **not** S43.1 (corrected
  S92.1). *Used by:* S81.5, S82.1, the whole main line. *Audit:* **confirmed** (session 92, fresh agent, S92.1):
  independent proof of (C) ⇒ (A) by Moret-Bailly over ℚ with Σ = {∞}; caveat: a ℚ^{tr}-based proof must not use
  Σ = {σ0} over a non-totally-real field (the original does not).
- **S81.4** — A field with G_F ≅ ℤ_ℓ ⋊ ℤ/2 is Euclidean, has no proper totally real extension, and is not real
  closed (so (B) ⇒ (A) is not formal). *Status:* *unchecked* (short; Fried–Haran–Völklein). *Depends on:*
  literature. *Used by:* landscape §3. *Audit:* **restricted** (S92.2): the example violates fact 2; given fact 2,
  (B) ⇒ (A) needs no fact 7.
- **S82.1** — **P real closed ⟺ P has no real Galois extension with nonabelian simple group S**; such S has
  m(S) ≥ 9 (real cyclic layers via fact 7 with a = 0, small-index layers via fact 3). *Status:* *unchecked* (short).
  *Depends on:* S81.1, F1, F2 (D = 2), F3 (only for m(S) ≥ 9, S97.2), F7. *Used by:* S82.4, (RG_S) main line.
  *Audit:* **confirmed** (session 97, fresh agent, S97.1): independent Kummer-eigenspace proof for every odd p; only
  the top quotient is used; σ0-relative "totally real" makes (2) ⇔ (3) exact; minor gaps: β ∉ P needs
  √(4 − β²) ∈ P, remark (d) allows "trivial"; remarks (b)–(d) `[exact]` (S97.3).
- **S82.2, S83.3** — Every nonabelian composition factor of a subgroup of S_d has minimal degree ≤ d; 21 groups in
  degree ≤ 20. *Status:* `[exact]` GAP (d ≤ 126) + *unchecked* (O'Nan–Scott induction). *Used by:* S82.4, decic
  transfer. *Audit:* —.
- **S81.3, S82.3** — Real plane sections of D_K with 20 of 20 real points for r = 9, 7, 5 (nonic signatures
  interchangeable inside degree 20). *Status:* `[numerical]` + *unchecked* (transfer). *Depends on:* D_K =
  Tschirnhaus variety of Bézier × y = x³ (S77.1). *Used by:* S82.4. *Audit:* —.
- **S82.4** — **The four open nonic cases over P follow from (RG_S) for 21 groups; the r = 9 cases are (RG_{A_9}),
  (RG_{PSL(2,8)})**. *Status:* decision. *Depends on:* S82.1–S82.3. *Used by:* current order item (2). *Audit:* —.
- **S91.1** — **Minimal-signature lemma:** a subfield F ⊂ ℝ is real closed ⟺ F has no proper finite extension E ⊂ ℝ
  with r(E) ≤ 2 (E with r ≥ 3 lies in E(√β), r = 2; doubling optimal). Hence **(MS-2)**: P real closed ⟺ for n ≥ 10,
  polynomials over P of degree n with exactly 1 (n odd) / 2 (n even) real roots have their real roots in P;
  (MS-2⁺) for n ≥ 9. *Status:* *unchecked* (short, complete; summary 0bp) + `[exact]` example. *Depends on:* P a
  field ⊂ ℝ (F1 only for that), F3; S48 (for MS-2 only). *Used by:* frontier statement, research plan. *Audit:*
  **confirmed** (S107.1; side claim on decic groups needs F3 on index-≤ 8 subgroups containing c, `[exact]` S107.2).
- **S91.2** — **(MS-C):** P real closed ⟺ every geometrically integral curve over P with a smooth real point has a
  P-point. (⇐) through the twisted trinomial curve C_E (monodromy S_n) for r(E) ≤ 2; trinomial (Bring–Jerrard) form
  of the frontier. *Status:* *unchecked* (short, complete); (⇒) Tarski. *Depends on:* P a field ⊂ ℝ, F2, S91.1.
  *Used by:* frontier statement. *Audit:* **confirmed** (S107.1; apply MS-C to the distinct-coordinate part, needed
  at n = 2).
- **S91.3** — **Degree doubling:** Min(<N) ⇒ All(≤ (N − 1)/2); the step at N = 2m contains All(m); degrees 10–17
  purely primitive at r ≤ 2, degree 18 contains every open nonic case. *Status:* *unchecked* (short, complete).
  *Depends on:* S91.1, F3. *Used by:* research plan Route 1, M2; Dropped (S91). *Audit:* **confirmed** (S107.1;
  All(9) is also necessary for Min(18)).
- **S92.2** — **(B) ⇒ (A) with facts 1–2 only:** if P has no proper totally real extension, Moret-Bailly at σ0 puts a
  point of the twisted trinomial curve C_E over P for every real E with r(E) ≤ 2, so S91.1 gives real closure. The
  totally real form of the goal joins (MS-2), (MS-C) among forms independent of S43.1 and S81.2. *Status:*
  *unchecked* (short, complete). *Depends on:* P a field ⊂ ℝ, F2, S91.1, S91.2 (curve), Moret-Bailly. *Used by:*
  frontier statement. *Audit:* **confirmed** (S107.1; found by the S81.1 audit).
- **S98.3** — **Calibration theorem:** for F ⊂ ℝ_alg closed under fact 2: real closed ⟺ PRC ⟺ **(MS-Sym)**: for some
  (any) d_0, every real root of every g ∈ E[x] (E ⊂ F a number field, deg g = d ≥ d_0, Gal(g/E) = S_d) lies in F. For
  P: goal ⟺ (MS-Sym). Also a second proof of (A) ⇒ goal (ℚ^{tr} PRC by Pop, algebraic extensions by Prestel).
  *Status:* *unchecked* (short). *Depends on:* F2, S91.1, S91.2 (curve argument), fibre lemma (S98.2): general
  pencils have monodromy S_d, Hilbert sets of a number field are dense at a real place. *Used by:* frontier statement;
  Route 5 closed; disproof shape. *Audit:* —.
- **S115.1** — (S115.7: the points produced lie in real solvable extensions of F, already in P.) Genus one: if C/P
  (C(ℝ) ≠ ∅, defined over F ⊂ P) has a point over a solvable extension of F, then C(P) is dense in C(ℝ); C(P) dense
  ⟺ C(P(i)) ≠ ∅ ⟺ the B(E)-primary part of [C] dies over P(i). **(G1) ⟸ (Sol_ℝ)** (genus-one solvable points over
  real number fields). *Status:* *unchecked* (short, complete). *Depends on:* S86.1, S86.2, S85.2 (d = 2). *Used by:*
  S115.2, S115.3, main line G1 Phase B′. *Audit:* —.
- **S115.3** — Every genus-one C/ℚ with C(ℝ) ≠ ∅ has dense P-points ⟸ (CW_TR): Çiperiani–Wiles for Sha(E/F), F
  totally real with solvable Galois closure, E/F semistable (Grunwald–Wang tower killing the local classes).
  *Status:* *unchecked* (short) + Grunwald–Wang as recalled. *Depends on:* S115.1. *Used by:* Phase B′ (M-B′1).
  *Audit:* —.

### 2.4 Results that close routes (the Dropped list rests on these)
- **S45.1** — Isotropy and sign lemmas (trace-form index counts). *Status:* *unchecked*. *Rules out:* real lines in
  V_3 reaching V_4 for r = 5. *Audit:* —.
- **S76.4** — Kodaira census: P-dense loci are Fano/CY; gap-free over-P targets are of general type; one-cut chains
  need K ≤ O(6). *Status:* *unchecked* (adjunction, mild singularities). *Depends on:* singularity assumptions per
  target. *Rules out:* cut chains on E_K, H_A, Z_EQ, … . *Audit:* —.
- **S80.1** — Component lemma: a P-point of a twist lies on a stratum component C with G ⊆ N(Stab C); A_9 acts on no
  rationally connected variety of dimension ≤ 3 (**not for PSL(2,8)**: SL(2,8) ⊂ Cr_3, S90.3). *Status:* *unchecked*
  (short); literature: Prokhorov J. Algebraic Geom. 21 (2012) Thms 1.1, 1.3, 1.5, Rem. 1.6; Dolgachev–Iskovskikh
  Progr. Math. 269 (2009) Thm 3.8 (read by the S115.5 audit). *Rules out:* quadric surfaces, scrolls, small special
  subvarieties (S79–S80). *Audit:* **confirmed** (S115.5; "rationally connected" = the smooth projective model is
  RC).
- **S85.2** — Real curves of genus 0, 2–5, non-bielliptic 6 over P have dense P-points. *Status:* *unchecked* (fact 3
  + canonical models). *Depends on:* F3. *Rules out:* (as a P-point source) nothing, but it is a source.
- **S85.3** — On twisted targets, P-rational curves of genus ≤ 2160 (A_9) / ≤ 6 (PSL(2,8)) need an S-faithful family
  or serve finitely many K. *Status:* *unchecked*. *Depends on:* S80.1, Hurwitz. *Rules out:* curve sources on
  twisted targets.
- **S86.1–S86.3** — P(i) has no solvable extensions; torsion images over P(i) are 1 or SL_2(F_ℓ), ℓ ≥ 11; genus-one
  P-points dense unless the period meets B(Jac). *Status:* *unchecked* (short) + `[exact]` GAP. *Depends on:* Kummer,
  Dickson. *Rules out:* 2.A_5 / small ℓ as obstructions.
- **S87.1** — Sing(M̂_9) = 45360 simple elliptic points (charpoly ∝ T_9 ± 1); boundary smooth. *Status:* `[exact]` +
  `[numerical]` + *unchecked* (singularity type). *Rules out:* (with S87.2, S88.1) bounded first steps.
- **S87.2** — cov.gon(M_9) ≥ 12 and irr(M_9) ≥ 12, for every K. *Status:* *unchecked* (short); BDELU
  (arXiv 1511.01359) Def. 1.1, Ex. 1.2(i), (iv), Thm 1.10 read by the S114.5 audit; degree 8 optimal for the h-method
  `[exact mod p]`. *Depends on:* S87.1, BDELU (stated for smooth projective; applied on the resolution). *Rules out:*
  bounded first steps over uniruled bases, curve sources of gonality ≤ 11 on M_{9,K}. *Audit:* **confirmed** (session
  114, fresh agent, S114.5); possible improvement to ≥ 22 by Cayley–Bacharach, *unchecked*, not adopted.
- **S88.1** — geometric π_1^ét(M̂_9) = 1; no dominant map from M_9 to a curve of genus ≥ 2. *Status:* *unchecked*
  (short) + literature (SGA 2 Exp. X 2.2, 3.4(ii), 3.10 / XII 3.5, read by the S113.8 audit; the earlier citation of
  arXiv 2608.27246 Prop. 3.4 assumes R_2 and does not cover M̂_9). *Depends on:* S87.1 (normal CI **and** the
  simple-elliptic local type, which is load-bearing). *Rules out:* S88.2(b), S88.3, S88.4. *Audit:* **confirmed with
  minor gaps** (S113.8: citation and wording only).
- **S88.2(b)** — A_9, PSL(2,8) act trivially on any uniruled S-image of M_9 (images have dimension ≤ 2). *Status:*
  *unchecked* + literature (Cr_2 list: Prokhorov 2012 Thm 1.1 after Dolgachev–Iskovskikh; Castelnuovo; Tsen for the
  ruled case). *Depends on:* S88.1 (g(B) ≥ 2 only). *Rules out:* S88.3, S89.1. *Audit:* **confirmed with a minor
  gap** (S115.5: the curve image ℙ¹ is not written out; finite subgroups of PGL_2(ℂ) settle it).
- **S88.3** — No S-uniform first step on M_9 by a one-parameter engine (trinomials, radicals, T_D = b). *Status:*
  `[exact]` descent + *unchecked* (short). *Depends on:* S88.1, S88.2(b). *Rules out:* uniform one-parameter steps.
- **S89.1** — A uniform step by any engine is an S-equivariant dominant map to the engine's S-labelled root tuples.
  *Status:* *unchecked* (short). *Depends on:* S88.2(b). *Rules out:* S89.4.
- **S89.4** — With base M_9/S, a uniform multi-parameter step ⟺ Theorem 43.1's problem over k(M_9/S) for a padded
  Galois S-algebra. *Status:* *unchecked* (short). *Depends on:* S89.1, S43.1. *Rules out:* uniform steps as a route.
- **S90.1** — Real-fibre lemma; no genus-0 PSL(2,8) family (9 points) has a totally real fibre; minimal real ones:
  four real branch points, root genus 1, closure genus 43. *Status:* *unchecked* (short) + `[exact]` enumeration.
  *Depends on:* Riemann–Hurwitz. *Rules out:* rigid PSL(2,8) families for r = 9.
- **S90.3(c)** — No equivariant image of a rationally connected PSL(2,8)-variety in M_9 (would be ℙ¹ or a rational
  surface with faithful PSL(2,8)-action); images in D_K overdetermined. *Status:* *unchecked* (short) + `[exact]`
  Molien counts; heuristic for D_K. *Depends on:* PGL_2, Dolgachev–Iskovskikh. *Rules out:* equivariant maps into
  point targets.
- **S93.1** — Coupled isotropy lemma: p_j ≡ 0 on Π for j ≤ 2m ⇒ Π + … + Π^m isotropic and ⊥ 1, dim ≤ Witt index of
  K_0 (⌊(n − 1)/2⌋ over ℂ; s over P). *Status:* *unchecked* (short, complete) + `[numerical]`. *Depends on:*
  polarisation. *Rules out:* P-lines in V_4 for decics (S93.2); linear first steps in (1b). *Audit:* **confirmed**
  (session 117, fresh agent, S117.5).
- **S93.2** — (Corrected wording, S117.5: for a real decic field K over P, every P-line in V_4(K) is a split or
  unitary Laurent line, or a trinomial line when Q has a double root; complex lines of V_4 ⊂ ℂ^{10} are Laurent
  `[numerical]` only.) Every line of V_4 in degree 10 is a Laurent line; a decic field over P has a P-line in V_4 only
  if r = 2 and K is a Möbius image of a split or unitary Laurent decic (2 dials) or a trinomial field, all already T1
  or fact-2 fields. *Status:* *unchecked* (short, complete) + `[exact]` (`lau93.gp`, `span93.gp`, `unit93.gp`) +
  `[numerical]`. *Depends on:* S93.1, F2, T1. *Rules out:* the V_4 → V_5 line chain for decics (plan (1a)). *Audit:*
  **confirmed with minor gaps** (S117.5): wording (above); the unitary fifth root κ ∈ P(i) needs cos(θ/5) ∈ P
  (fact 3); the case κ = ∞ (y = 1 − 1/σ); deg t > 3 in the normal form; rank 8 also in the double-root normal form.
- **S94.2–S94.3** — Engine S (5, 1) has no chain: Z_K = {Tr ζ^k = 0, k ≤ 3} ⊂ T_K is exactly its target (S94.1,
  `[exact]`); rotation preserves the conditions, Hermitian-isotropic lines are rotation orbits, the affine plane
  ⟨1, τ*⟩ absorbs Tr ζ = 0 at degree 36 (irreducible over ℚ) and is then exhausted. *Status:* `[exact]` (`engS94.gp`,
  `de94.gp`, `de94k.gp`, `plane94.gp`) + *unchecked* (short). *Depends on:* S75.3 (conic lemma), T7. *Rules out:*
  low-degree chains for Engine S (5, 1) (plan (1a′)); instance of W1. *Audit:* —.
- **S94.4** — Canonical-class census: K = O(m) with m = (n − 4)(n − 3)/2 − n (V_{n−4}), (n − 5)(n − 4)/2 − n
  (V_{n−5}), (n − 2)(n − 1)/2 − n − 1 (M_{n,K}), ((p − 2)(p − 1)/2 − 1)(H1 + H2) (Engine S (p, 1), n = 2p);
  cov.gon ≥ m + 2 ≥ n for n = 11 and n ≥ 13. *Status:* **audited session 118: gap** (S118.4): V_{n−4}, V_{n−5}
  confirmed (V_k smooth); M_{n,K} has discrepancy 3 − d and Engine S (p, 1) discrepancy 5 − p at μ_p-doubled points,
  so those rows are unproven for n ≥ 11 and p ≥ 6 pending an S87.2-type correction; very ampleness not needed
  (birational Segre pullback), root polytope reflexive and normal; the one-step reduction needs dim I = dim T or an RC
  base. *Depends on:* BDELU (S87.2), S87.3. *Rules out:* one-step constructions of degree < n over uniruled bases
  (plan (1b), one level). *Audit:* — (gap recorded).
- **S95.2** — Kummer descent: χ_{θe}(x) = χ_{βe^N}(x^N) in A = E[θ]/(θ^N − β); homogeneous engine points of A are
  descended-target points of E; every unbounded engine descends to the list; the power × conic rows add only the odd
  tetranomials {0, a, (a + b)/2, b} (dominated). *Status:* *unchecked* (short) + `[exact]` (`desc95.gp`, `exc95.gp`,
  `desc95b.gp`). *Depends on:* T7, F2, F4, F7, row catalogue. *Rules out:* (1c) closed (graded algebras: W3); Route
  3b escape "graded fibre algebras" closed. *Audit:* —.
- **S95.3** — p_N ≢ 0 on every nonzero graded subspace; weight orbits give p_ℓ ∈ P[t^N] of degree ⌊ℓ(N − 1)/N⌋ and
  absorb one condition per torus. *Status:* *unchecked* (short) + `[exact]` sample. *Depends on:* S82.1, S86.1
  (radicals in P). *Rules out:* (1c) closed. *Audit:* —.
- **S95.4** — Chain-stall lemma: V_k (complete intersection, K = O(k(k + 1)/2 − n)) is uniruled only while
  k(k + 1)/2 < n; cuts of any degree along rational curves need uniruledness at the point, so chains off the
  rational-curve locus reach at most V_{k₀+1}; T1 chains close exactly n ≤ 9. *Status:* *unchecked* (canonical
  singularities assumed). *Depends on:* Miyaoka–Mori / BDPP, regularity of p_1, …, p_n. *Rules out:* power-sum chains
  with radical or bounded cuts (plan (1b), (1c)); explains S48 / S51 / S93. *Audit:* **gap** (S119.7): V_k is smooth
  for every k ≤ n − 1 (no singularity hypothesis; K nef ⇒ not uniruled by Miyaoka–Mori, BDPP not needed); thresholds
  n ≤ 9 (T1), n ≤ 8 (fact 4) confirmed. **Corrected reading:** a chain cutting one power sum per step along P-rational
  curves can leave V_j (j ≥ k₀ + 1) only from a point of R(V_j); this does not show chains fail for n ≥ 10 (R(V_j) is
  not known to miss any algebraic point, Bogomolov's question; genus ≥ 1 curves, multi-condition steps along rational
  subvarieties of dimension ≥ 2, other intermediate varieties are not covered) nor that they close for n ≤ 9 (closure
  at n = 9 is S48, r ≤ 3).
- **S96.1** — Realisation varieties R_{A,D} (fixed fibre algebra A, class D of degree d on C of genus g) are twists of
  Ĩ_D ⊂ C^d: only curves of genus ≥ g; K ≡ π*O(2g − 2) for d ≥ 2g + 1, independent of d. *Status:* *unchecked*
  (short) + `[exact]` (deg Δ = 2d + 2g − 2 and monodromy S_d for one genus-2 curve, d = 5, 6). *Depends on:*
  Riemann–Hurwitz, adjunction for fibres of C^d → Pic^d. *Rules out:* Route 3c closed (Moret-Bailly freedom
  cancelled). *Audit:* **confirmed** (S120.6: exact criterion h⁰(K − Z_red) = 0; singular locus of dim ≤ g − 1 gives
  codim ≥ 2 for d ≥ 2g + 1; K ~ π*O(2g − 2) as linear equivalence; deg Δ rechecked g = 2, 3).
- **S96.2** — Rational curves on the Moret-Bailly incidence {(Z, y) : y ∈ T(A_Z)} lie in one engine target or are
  engine root curves (along a nonconstant rational curve in the dial space) dominating C. *Status:* *unchecked*
  (short). *Depends on:* S96.1, the engines are linear in their dials. *Rules out:* Route 3c closed; reduces the route
  to S96.3–S96.4. *Audit:* **gap** (minor, S120.6: needs y(t) to generate A_{Z(t)} (restrict to I°, χ_y squarefree)
  and only the moving part of Z(t) dominates C; conclusion unchanged).
- **S96.3** — Gonality transfer: Ĉ → C dominant over P and h of degree m on Ĉ ⇒ C has a P-rational pencil of degree
  ≤ m; root curves of x-degree ≤ 8 add nothing beyond fact 3. *Status:* *unchecked* (short, standard). *Depends on:*
  F3, rational curves in Pic-torsors are constant. *Rules out:* Route 3c closed (with the heuristic S96.4 for m ≥ 9).
  *Audit:* **confirmed** (S120.6: the span is P-rational, spanned by φ_*h*(s), s ∈ P).
- **S98.1** — Fields F ⊇ L: D_w ∩ G_F = 1 at every finite place; one ordering (fact 2); Bogomolov/Northcott fail;
  vcd ≤ 1. So local, archimedean, height and cohomological invariants cannot separate P from ℝ_alg. *Status:*
  *unchecked* (short; standard inputs: solvable Kummer approximation, Artin–Schreier, Serre II.4). *Depends on:* F1,
  F2. *Rules out:* Route 5 closed. *Audit:* —.
- **S98.2** — Composition-factor fields F_𝒮 = ℝ ∩ ℚ^{(𝒮)}: degree-≤ 8 closure ⊂ F_{𝒮_8}; fact 2 forces
  𝒮 ⊇ cyclic ∪ alternating; then F_𝒮 is PRC (fibre lemma); so F_𝒮 closed under fact 2 ⇒ F_𝒮 = ℝ_alg. *Status:*
  *unchecked* (short) + `[exact]` inputs. *Depends on:* F2, F3 (PSL(2,7) only), S91.2, Osada (S_n trinomials). *Rules
  out:* Route 5 closed; S98.3. *Audit:* —.
- **S98.5** — Square-discriminant trinomials over the w-line: monodromy A_n; X_{PΓL(2,8)} genus 30, X_{M_11} genus
  777, all exotic X_M of genus ≥ 2; so fact 2 meets exotic groups only finitely often over each number field
  (Faltings). *Status:* `[exact]` (GAP monodromy, genera; scans) + identification of the branch cycles *unchecked*
  (short). *Depends on:* F2. *Rules out:* S98.2 (kill is non-constructive); Route 4 cut. *Audit:* —.
- **S99.1–S99.6** — Route 4: the (2,2,2,3) PSL(2,8) Hurwitz curve (unordered 2A points) is ℙ¹_ℚ (18 covers per
  configuration, one braid orbit, unique width-7 cusp); members are plane cubics with f = cubic polynomial; exact
  C_3-symmetric member over ℚ(√−3); 4 real covers over t³ − 3t + 1, all with a totally real interval, monodromy
  PSL(2,8); not in the Bézier × y = x³ row with X linear in t; containment would leave P-points on twists of a
  non-rational surface. *Status:* `[exact]` (S99.1, S99.3 dessins) + `[numerical]` (S99.4, S99.5) + *unchecked*
  (S99.2, S99.6). *Depends on:* S90.1 (real-fibre lemma); Dolgachev–Iskovskikh, Castelnuovo (S99.6). *Rules out:*
  Route 4 closed; nothing in the frontier rests on it. *Audit:* —.
- **S100.3–S100.4** — **Audited session 122: gap (S122.5); hypothesis to read: a real Galois S-extension N/K in P
  with K/ℚ Galois (e.g. K = ℚ), equivalently S a composition factor of the closure over ℚ; generic S_n proved for
  trinomials (all n), fact 4, T1, and at sampled degrees otherwise.** Composition-factor lemma: an exotic simple S
  (not alternating, not a section of S_8) is a composition factor of the closure of a tower field only if some step
  is special (dial point in its engine's Hilbert thin set) with S a factor of its group. Generic groups S_n:
  trinomials, fact 4, T1, fact 7 with gcd(n, q) = 1, Engine S (5, q) and its odd variant; fact 7 with gcd > 1 is a
  composite. Along the fact-7 pencil c ↦ T_9 + aT_q + c, X_{PΓL(2,8)} has genus 346. *Status:* *unchecked* (short:
  subdirect products and normal subgroups keep composition factors) + `[exact]` (`gen100.gp`, `spec100.g`). *Depends
  on:* F2, F3, F7, T1, T7; Hilbert irreducibility over number fields; crossing rows' generic groups *unchecked*.
  *Rules out:* explains Route 4 (S90, S99); Route 6 first test; Route 3b group half. *Audit:* — (gap recorded).
- **S101.1–S101.4** — W3 as a theorem, calibrated. (1) Dominated-locus theorem: bounded-data curve towers dominate
  only a locus of dimension ≤ dim B_δ in M_g. (2) Frontier targets are twists of one ℚ-variety per degree, so (1) is
  vacuous on them. (3) Uniform constructions with ≤ N-dial steps give RD(n) ≤ N, so RD(n) → ∞ ⟹ no uniform
  construction for large n; unconditionally Hilbert-13-hard; offset towers escape. (4) Every crossing row tested has
  generic group S_n. *Status:* (1)–(3) *unchecked* (standard ingredients; literature for RD); (4) `[exact]`
  (`gen101.gp`, `pow101.gp`, `off101.gp`). *Depends on:* de Franchis–Severi; Hom schemes; Farb–Wolfson (RD); S91.2;
  S100.3. *Rules out:* Route 3b (closed); uniform constructions with bounded-dial steps, conditionally. *Audit:* —.
- **S103.1–S103.4** — Special covers in degree 9: over a dial curve with family group A_9 or S_9 every component of
  X_{PΓL(2,8)} has genus ≥ 1 (genus 1 only for (1 2⁴, 1 4², 1 2 6), A_9), so rational curves with exotic generic
  group need a PSL(2,8)-subfamily (any engine). Fact 7: defect ≥ 4 only at (0, ±1); local types at infinity listed;
  no outer types 1³3², 1 2 6; no line except a = 0, no conic a = κ(c² − 1); expected dimension of PSL(2,8)-subfamilies
  negative. P-density needs P-gonality ≤ 8 (≥ 14 geometrically for the genus-346 pencil cover outside finitely many
  a, S104.2). *Amended S105.2:* over the totally real region every point over a P-dial value is already a P-point, so
  P-density is automatic and carries no exotic information; the meaningful invariant is gonality over ℚ (points of
  bounded degree). *Status:* `[exact]` (`cls103.g`, `exact103.g`, `def103.gp`, `psl103.g`) + *unchecked* (reduction,
  Newton polygons, heuristic count). *Depends on:* F3 (gonality criterion), F7. *Rules out:* Route 6 rational-curve
  test; genus-lowering along A_9/S_9 dial curves. *Audit:* **S103.1 confirmed; S103.2 confirmed with minor gaps**
  (S123.4: the two-segment Newton case sits at the c-direction point, which can also carry 1 2⁴ and 1²7, with parity
  conditions m even (q = 7), k − m even (q = 2) missing from the text; S103.3's "a-direction point with a 7-cycle" is
  wrong for q = 7 but its conclusion holds; `psl103.g` misses the genus-2 datum (2,2,2,2,2), harmless;
  "transversally" should read "odd contact"; type set {1 2⁴, 3³, 9, 1²7} and all consequences unchanged).
- **S104.1–S104.2** — Belyi maps and 3-point fibres are the curve form (W3); goal ⟺ every 3-point cover over a number
  field in P is absorbed. X_{PΓL(2,8)} along the fact-7 pencil (q = 1, 2, 4, 5, 7, 8) has geometric gonality ≥ 14 for
  all but finitely many a: dual graph of the a → 0 admissible cover has a K_15 minor. *Amended S105.2:* the payoff is
  finiteness of points of degree ≤ 6 over ℚ on X_a (Frey), not P-density, which is automatic. *Status:* `[exact]`
  (`deg104.g`, `tw104.py`, `cert104.py`) + cited (Baker specialization 2008; van Dobben de Bruyn–Gijswijt 2020) +
  *unchecked* (admissible limit, Belyi argument). *Depends on:* F3, F7; MS-C (S91.2). *Rules out:* Route 6 closed
  (fact-3 pencils on special covers of one-dial engines; Belyi items). *Audit:* — (**queue item 17**).
- **S105.2–S105.3** — For an engine whose real roots in its readout range are absorbed (fact 7, Engine S), every point
  of a special cover X_{E,M} over a P-dial value with a totally real fibre is a P-point; so X_M(P) is dense over the
  totally real region, and exotic content lies in ℚ-points and bounded-degree points. No member with group
  ⊆ PΓL(2,8) of small height in fact 7 over ℚ, ℚ(√2), ℚ(√5) or in the odd Engine S (5, q). *Status:* *unchecked*
  (short) + `[exact]` (`triv105.gp`; searches `srch105.gp`, `srchQ105.gp`, `srchS105.gp`) + cited (Frey 1994).
  *Depends on:* F3, F7, T7; S102.2 (at most four real roots outside [−1, 1]). *Rules out:* corrects the payoff of
  S103.4 and S104(b); Route 7 first test. *Audit:* —.
- **S106.1–S106.2** — Isogeny transport for (T) is W3 (ℓ ∈ B(E) is a prime-to-ℓ isogeny invariant). **(T) at an odd
  prime ℓ ⟺ the parabolic 3-point cover X_0(4ℓ) → X_0(4) ≅ ℙ¹_u is absorbed** (j(u) = 256(u² − 3)³/(u² − 4), real
  surjective, absorbs the elliptic points; branched only at three cusps of type (ℓ, 1); r = 2; root genus (ℓ − 3)/2).
  **ℓ = 11 is open.** *Status:* *unchecked* (short, standard modular curves) + `[exact]` (ramification, mod-p control
  `iso106.gp`) + `[numerical]` (`mono106.gp`, `ctl106.gp`). *Depends on:* F3; S86.2 (B(E), (d)); S104.1 (absorbed
  covers). *Rules out:* Direction 1 (research plan §4b). *Audit:* — (queue item 18).
- **S109.1–S109.4** — The trinomial incidence I_{C,n,m} is, birationally, a bundle with rational fibres over
  𝒢_C = (Cⁿ × Γ_n)/S_n (Γ_n: smooth complete intersection (2, …, n − 2) of ordered trinomial roots); K_{𝒢_C} ample
  with canonical singularities for g ≥ 2, n ≥ 5, every m; at reduced degenerate points I is a cone over Γ_{A_0} and
  every arc leaving it has a trinomial generator of A_0 as leading term; non-reduced degenerate points are smooth and
  étale-local, and P-rational curves through them are S96.2 root curves through the dial origin. *Status:*
  *unchecked* (short) + `[exact mod p]` (`gam109.sing` n ≤ 8, `cone109b.sing`) + `[exact]` (genus identities).
  *Depends on:* F1, F2; S91.2 (Γ_A as the projective C_E); S96.2; Reid–Tai. *Rules out:* Direction 2 (research plan
  §4b); Dropped entry session 109. *Audit:* — (queue item 20).
- **S110.2–S110.3** — Model field T (facts 1–3, no fact 7). One-step lemma: a real cyclic field K of prime degree
  p ≥ 11 lies in T ⟺ some trinomial step F → F(α) has K ⊄ F, KF ⊂ F(α). Parity lemma: a real Galois layer of degree d
  in F(α) splits the roots into d blocks preserved by complex conjugation, so a step with fewer than d real roots has
  even block size; for trinomials n ≡ 0 mod 2d and both real roots share a block. Hence K ⊂ T ⟺ a T-point (real F,
  K ⊄ F, off the discriminant) on a block curve Z_{K,m} (m even), the twist of Γ_n/(S_m)^p, geometrically integral
  with smooth real points; genus 1.05·10¹⁷ for p = 11, m = 2. Hölder's subfield rigidity fails for trinomials:
  x⁶ + 49x − 49 (C_2 ≀ C_3) carries ℚ(2cos 2π/7). *Status:* *unchecked* (short) + `[exact]` (`blk110.py` genus table;
  `sx110.gp`, `ex110.gp`, `ex110b.gp`). *Depends on:* F1–F3 (definition of T); S109.1 (Γ_n, its branch cycles);
  Moret-Bailly (real points ⇒ points over fields with one real place). *Rules out:* Direction 4 (research plan §4b);
  Dropped entry session 110. *Audit:* — (queue item 21).
- **S111.1–S111.5** — Offset towers read by a line: metric normal form E = c + ℓ′·c(t) + Σ_k δ_k ℓ′·G_k^{−1}Jc′/√(c′ᵀG_kc′)
  (an order-free sum of single offsets in j metrics; every metric choice is a tower); readout = residue field of a
  closed point of the fibre product D_j of the square-root covers; generic group S_D; dial count 3j + 2 in ℙ^D and 3j
  modulo Möbius (parabola), 3j + 4 and 3j + 2 (cubic Bézier); natural special families harmless; square-class
  reduction: a step brings in only P(u), a square-closed sub-tower zero (per target: a P-point on the twisted n-point
  cover of the dial space). *Status:* `[exact]` (`norm111.gp`, `grp111.gp`, `grp111b.gp`, `dial111.gp`, `dial111b.gp`,
  `spec111.gp`) + literature (uniform position) + *unchecked* (reduction, automorphism remark). *Depends on:* S100.3,
  S101.3, S101.4 (extended to towers). *Rules out:* Direction 5 at its stop rule; W1 for towers. *Audit:* — (queue
  item 22).
- **S106.3–S106.4** — A modular subfamily of a degree-12 engine needs an 11-cycle germ; none at finite dials (Hajós),
  on the boundary only for trinomials, fact 4, fact 7 q ∈ {1, 11}, Engine S (6, 5); fact 7 has no finite point of
  defect ≥ 6 except (0, 1). Trinomials excluded on the X_0(4) route; fact 7 lines and conics excluded except the
  X_0(2)-conic datum (undecided). *Status:* `[exact]` (`def106.gp`) + cited (Hajós) + *unchecked* (Newton,
  Riemann–Hurwitz). *Depends on:* F2, F4, F7, T7; S100.3. *Rules out:* Dropped (S106): isogeny transport, the
  excluded subfamilies. *Audit:* — (queue item 18).
- **S112.1–S112.3** — G_{P(i)} projective (Br = 0 over finite extensions of P(i)); for ℓ ∈ B(E): H²(P, E[ℓ]) = 0,
  H¹(P, E) ℓ-divisible, H¹(P, E[ℓ]) ≅ Hom_{F_ℓ[Γ]}(E[ℓ], N^×/N^{×ℓ}); **(G1) ⟺ (T) ∨ (A)** ((A): every affine
  E[ℓ] ⋊ Γ extension of P is of point type); converse of S86.3 = ¬(A), open. Minimal instances of (T)_11:
  f(x) = x¹² + 22x¹⁰ − … − 237699 (PGL(2,11), r = 2, no intermediate real field); (T)_11 for all E ⟺
  j: X_0(11)(P) ∩ A → ℙ¹(P) onto for an arc A of X_0(11)(ℝ). *Status:* *unchecked* (short) + `[exact]`
  (`spec112.gp`, `fib112.gp`, `grp112.g`). *Depends on:* S86.1–S86.3, S98.1 (local completions), S100.3, S106.2.
  *Rules out:* Main line G1, Phase A (M-A, second form); Phase B input. *Audit:* — (queue item 23).
- **S113.2–S113.6** — Dichotomy: every proper subgroup of PGL(2,11) containing complex conjugation (always outer) is
  solvable, so over real F ⊂ P either Gal(f/F) = PGL(2,11) or x ∈ P. Entry lemma: (T)_11 at E ⟺ a P-point over j(E)
  on X_0(11) ⟺ X_ns^+(11) ⟺ X_{S4}(11) ⟺ X_s^+(11) (genera 1, 1, 1, 2; degrees 12, 55, 55, 66; real points per real
  j 2, 5, 5, 6); common j-image J(P); (T)_11 for all E ⟺ J(P) = ℙ¹(P). Block lemma for coset actions; trinomial
  entries only at d ∈ {12, 132} (m odd) or m even. Γ_12/PGL(2,11) genus 59 009. Corrects the real-place column of
  S112.3(b). *Status:* *unchecked* (short) + `[exact]` (`grp113.g`, `blk113.g`, `mod113.g`, `gam113.g`) + literature
  (level-11 models: Ligozat, Halberstadt, Zywina). *Depends on:* S82.1 (real solvable layers), S86.1, S86.2(d),
  S100.3, S110.2(b). *Rules out:* Main line G1 Phase B1; B4 seed on X_ns^+(11). *Audit:* — (queue item 24).
- **S114.3–S114.4** — X_ns^+(11) = 121b1 has CM by ℚ(√−11), so B(E_ns) = ∅ and E_ns(P) is divisible with all real
  torsion; B4 closure lemma: group law, division, Hecke T_p, isogenies and twists act inside J(P) = {j : fibre field
  ⊂ P}, so B4 cannot generate J(P). *Status:* `[exact]` (j = −2¹⁵, a_p) + *unchecked* (short). *Depends on:* S86.1,
  S113.4. *Rules out:* Dropped: B4 as a generation mechanism, Hecke closure (Section 6, session 114). *Audit:* —
  (queue item 25).
- **S116.2** — No nonsolvable subgroup of PΓL(2,8) misses PSL(2,8); over a real F ⊂ P a nonic with group inside
  PΓL(2,8) has group ⊇ PSL(2,8) or real roots in P; K ⊂ P ⟺ Ω ∩ P ≠ ℚ. *Status:* `[exact]` GAP + *unchecked* (short).
  *Depends on:* S82.1, S97.1. *Rules out:* (frames) main line P8. *Audit:* — (queue item 27).
- **S116.3** — Genus-7 index lemma: genus ≤ 7, smooth real point, P-divisor of degree 8 ⟹ dense P-points (genus ≤ 8
  with degree 9 and ≤ 3 real points per fibre, via S48); S115.1 extends to genus ≤ 7. *Status:* *unchecked* (short,
  complete). *Depends on:* F3, S48, S115.1. *Rules out:* P8 Phase A. *Audit:* — (queue item 27).
- **S116.4** — PSL(2,8)-curves of genus ≤ 30: only (2,3,7) (genus 7) and (2,3,9) (genus 15); the rigid (2,3,7) nonic
  has one real root on every real fibre, so Mac_K(ℝ) = ∅ for totally real K. *Status:* `[exact]` (GAP, Singular,
  PARI) + *unchecked* (short). *Depends on:* S80.1, S85.3, S116.3. *Rules out:* Macbeath carriers for r = 9;
  low-genus curve sources for totally real PSL(2,8). *Audit:* — (queue item 27).
- **S117.2** — A real degree-9 family with PSL(2,8) ⊆ G ⊆ PΓL(2,8) and only real branch points has G = PSL(2,8)
  (extended monodromy generated by reflections; involutions of PΓL(2,8) are inner); genus-0 totally real PΓL(2,8)
  families exist on the monodromy level (signature (2⁴1, 3²1³, 2⁴1, 3²1³), outer pair complex conjugate). *Status:*
  `[exact]` (`cyc117.py`, `pgl117.py`) + *unchecked* (short, complete). *Depends on:* S90.1 (global form), orbifold
  group of a disc with mirror arcs. *Rules out:* (frames) P8 Phase B2 (genus-0 seed); with S90.1, the real-family
  census. *Audit:* — (queue item 28).
- **S117.3** — Pencils of the D_K dial space (X fixed) carry only three-point exotic families, never totally real.
  *Status:* *unchecked* (short). *Depends on:* S117.2 (types), S90.1, Riemann–Hurwitz. *Rules out:* Dropped: D_K
  pencils as carriers (S117.3). *Audit:* —.
- **S118.1** — Nielsen class of (2⁴1, 3²1³_out, 2⁴1, 3²1³_out) in PΓL(2,8): 48 elements, two pure-braid orbits of 24;
  each Hurwitz component over the modulus line has genus 3. *Status:* `[exact]` (`niel118.py`). *Depends on:* S117.2
  (types), Riemann existence. *Rules out:* (frames) the size of the ℚ-side of the genus-0 PΓL(2,8) family (S118.3).
  *Audit:* — (queue item 29).
- **S118.2** — The family's covers φ = x·B²/A² exist with monodromy of order 1512 (14 computed at m = e^{1.4i}); the
  ramification shape also has A_9 components. *Status:* `[numerical]` (`sys118.py`, `orb118c.py`, `cmono118.py`,
  `rsys118.py`). *Rules out:* (frames) Phase B2 seeds. *Audit:* — (queue item 29).
- **S118.3** — Genus 2–3 of the reduced Hurwitz curve H′ allows only finitely many covers over ℚ; covers over P are
  dense among real covers when H′ is over P with a real point; neither adds numbers to P. *Status:* *unchecked*
  (short). *Depends on:* S118.1, Faltings, Coombes–Harbater (as recalled), S116.3, S115.7. *Rules out:* (frames) Phase
  B2 planning. *Audit:* **superseded** (S119.1: H′ has genus 0).
- **S119.1** — The reduced Hurwitz curve H′ of the genus-0 PΓL(2,8) family (2⁴1, 3²1³_out, 2⁴1, 3²1³_out) is
  irreducible of genus 0: ι (x ↦ m/x) swaps the two components H_0, H_1 of S118.1, H′ = H_0/τ_0 (τ_0 relabels the inv
  pair, braid σ₁σ₂σ₁), a degree-24 cover of the μ-line with passport (9·3³·2²·1², 2¹⁰1⁴, 9·7²·1) and monodromy A_24.
  *Status:* `[exact]` (`niel119.py`, `h119.py`). *Depends on:* S118.1, S117.2. *Rules out:* (frames) S119.2. *Audit:*
  — (queue item 30).
- **S119.2** — H′ ≅ ℙ¹_ℚ,
  μ = R(S) = 1 + S⁹(S − 1)(7S² + 7S + 4)⁷ / (2(2S + 1)³(S² + S + 1)(7S² + S + 1)³(7S² + 4S + 1)²); real covers with
  real inv points ⟺ S ∈ (0, 1), totally real type ⟺ S ∈ (0, S*), S* ≈ 0.85907 (double root of R + 1). *Status:*
  `[numerical]` (150 digits; exact rational recognition) + `[exact]` (genus 0, R + 1 identity). *Depends on:* S119.1.
  *Rules out:* (frames) S119.4, S119.5, Phase B2. *Audit:* — (queue item 30).
- **S119.4** — For S ∈ ℚ the cover's base is the conic X² + 3Y² = 6/(1 + R(S)) (C/ι = ℙ¹ branched at the ι-fixed
  points; outer pair over ℚ(√−3) by the branch-cycle lemma); C_S(ℚ) ≠ ∅ ⟺
  (2S + 1)(7S⁴ + 14S³ + 12S² + 2S + 1) ∈ N(ℚ(√−3)^×); over P every S ∈ (0, S*) gives P-members on the totally real
  interval. *Status:* *unchecked* (short) + `[exact]` at S = 2/3. *Depends on:* S119.2, branch-cycle lemma. *Rules
  out:* (frames) S119.5; M-P0 targets. *Audit:* — (queue item 30).
- **S119.5** — Two totally real PΓL(2,8) (9T32) nonic fields over ℚ (S = 2/3, two ℚ-points λ of C_S). *Status:*
  `[exact]` (polgalois, polsturm; polynomials in `runs119.log`). *Rules out:* (frames) M-P0 test fields. *Audit:* —
  (queue item 30).
- **S120.2** — The S119 members x·B² − λA² are the crossings of the graph of A/B with the parabola pencil x = λy²;
  real normal form with Ã, B̃ real quartics, interlaced real roots, defined over P for S ∈ P ∩ (0, S*). *Status:*
  *unchecked* (short) + `[exact]` (identity). *Depends on:* S118.2 normal form, S119.3–S119.4. *Rules out:* reduces
  uniform containment to a toolkit question (rational-function graphs); **answered no** (Arya, Dec 10): graphs of
  degree > 1/1 rational functions are not drawable, route closed. S121.1: interlacing confirmed `[numerical]`.
  **S122.1–S122.2: S121.2 was a float slip; "defined over F" restored, `[exact]` at S = 2/3 (Z_{2/3} over
  F = ℚ(√169971) certified).** *Audit:* — (queue item 31).
- **S120.3** — Base changes of the S119 family with rational base and rational root curve: only φ (k = 1) and ψ
  (k = 2 at the inv pair). *Status:* *unchecked* (short, Riemann–Hurwitz). *Depends on:* S118.1 local types. *Rules
  out:* pencil test S120.4. *Audit:* —.
- **S120.4** — No pencil of power curves, lines or polynomial level sets on a polynomially parametrised toolkit curve
  realises φ or ψ. *Status:* *unchecked* (short) + `[exact]` (cusp series). *Depends on:* S120.3. *Rules out:*
  Dropped entry session 120 (pencils as uniform carriers). *Audit:* —.
- **S121.3** — D_K members C³ + A are norms of w − C(t) from the genus-one curves E_A: w³ = −A(t); D_K fields =
  residue fields of degree-9 points of some E_A cut by a cubic graph w = C(t). *Status:* `[exact]` (resultant) +
  *unchecked* (short). *Depends on:* S77.1. *Rules out:* (frames) frames C1/C2 for D_K. *Audit:* — (queue item 32).
- **S121.4** — Uniform containment of the S119 family in D_K (X moving) or fact 5 along any dial curve has negative
  expected dimension (section degree d: −8d − 3 for d ≤ 8; lines 29 conditions vs 10, conics 53 vs 17); Fano rows
  contain every family over ℂ(λ) (Tsen–Lang) but do not close fields. *Status:* *unchecked* (dimension counts;
  excess solutions not excluded). *Depends on:* S77.1, S76.4, S120.3. *Rules out:* Dropped entry session 121 (C1 W1
  for closing rows). *Audit:* — (queue item 32).
- **S122.2** — Z_{2/3} exactly over F = ℚ(√169971): ℓ′ = X·B̃²/Ã², disc_X = c·ℓ⁴(ℓ² − ℓ + p)⁴, 3²1³ over the outer
  pair, both embeddings interlaced; S119.5 points ℓ′ ∈ F, N(ℓ′) = p. *Status:* `[exact]` (`cert122.gp`,
  `cert122_2.gp`). *Depends on:* S119.2, S119.5, S120.2. *Rules out:* (frames) C2 input for the two S119.5 fields.
  *Audit:* — (queue item 34).
- **S122.3** — Q₄-line lemma: a real 2-plane in the trace-zero space with 6p₄ − p₂² ≡ 0 has orthonormal z = u + iv with
  |z_j| constant and χ_z = g(x³); so no P-line on Q₄_K = 0 for totally real K with primitive group over P(i).
  *Status:* *unchecked* (short: Cauchy–Schwarz, Fourier modes, Newton) + `[numerical]` (`lines122.py`). *Depends on:*
  S77.1 (D_K equations), S116.2. *Rules out:* Dropped entry session 122 (Q₄-lines as P-point source). *Audit:* —
  (queue item 34).
- **S122.4** — Real lines on Q₅ = 0 form a primitive 6-dimensional family with Q₄ real-rooted on most; a P-line on Q₅_K
  with a real root of Q₄, or a 4-secant P-line of D_K (a P-rational 0-cycle of length ≤ 8 with a real point), gives
  K ⊂ P. *Status:* `[numerical]` + *unchecked* (short; fact 3: no real extension of P of degree ≤ 8). *Depends on:*
  S121.3, fact 3. *Rules out:* (frames) frames C2 for D_K; line census (session 123). *Audit:* — (queue item 34).
- **S123.1** — The ideal of the Tschirnhaus variety of a row R (irreducible, not in the discriminant) is I(R)·ℂ[z];
  its lowest degree is the lowest weight of I(R). *Status:* *unchecked* (short: Chevalley freeness, associated
  primes) + `[exact mod p]` check on D_K. *Depends on:* Chevalley. *Rules out:* (frames) S123.2–S123.3 census.
  *Audit:* — (queue item 35).
- **S123.2–S123.3** — The S122.4 linear-space mechanism needs a₃ ∈ I(R) with codimension 2 and residual weight ≤ 8, or
  a hypersurface row of degree ≤ 8; no closing row qualifies (D_K weights 4, 5; G3_S > 43 for T_6, > 24 for ten
  special S; fact 5 > 30; row G > 28; a₃-rows of codimension ≥ 4). *Status:* *unchecked* (short) + `[exact mod p]`
  (`wid123.gp`, `rank123.py`). *Depends on:* S123.1, S122.3, S122.4, F3. *Rules out:* Dropped entry session 123.
  *Audit:* — (queue item 35).

### 2.5 Scope (i), over ℚ
- **S63.3–S63.4** — Totally real nonics (decics) over ℚ close from one ℚ-point u ∉ ℚ of the Fano V_K (W_K) by one
  crossing with a ℚ-quintic graph. *Status:* *unchecked* + `[exact]` identity. *Depends on:* R2 (ℚ-quintic graphs
  allowed, Arya Nov 20). *Audit:* —.
- **S64.1–S64.2** — V_K has smooth ℚ_v-points at every real place and every unramified prime, for every K. *Status:*
  *unchecked* + `[exact]` counts. *Depends on:* Chevalley–Warning. *Audit:* —.
- **S65.3** — No Brauer–Manin obstruction on any twist V_A. *Status:* *unchecked* + literature (SGA 2). *Audit:* —.
- **S65.4** — Under Colliot-Thélène's conjecture, locally soluble V_A has dense ℚ-points. *Status:* conditional:
  **not a milestone** (Arya, Nov 21). *Depends on:* S65.3. *Audit:* —.
- **S67.1** — X_A = {Tr a = Tr a³ = 0} has 126 ordinary nodes and satisfies the Hasse principle (Hooley IV). *Status:*
  `[exact]` + literature. *Depends on:* Hooley IV hypotheses (n ≥ 9, isolated ODPs). *Audit:* —.
- **S70.2–S70.3** — RHJ_10 is false over a valued 3-field: no field-independent transfer X_A → V_A. *Status:*
  *unchecked* (short). *Audit:* —.
- **S108.2–S108.4** — The unconditional fibration method needs a fibration with rationally connected generic fibre; on
  V_A (V_K, W_K) hyperplane pencils have rank 0 but Calabi–Yau fibres, and an RC fibration needs a maximal
  singularity; none over the ordinary blow-ups of the nodes (n ≤ 4) or singular lines (n ≤ 2); general (3,5) Fano
  6-folds are superrigid, V̄ not covered. Supports the Dropped entry "fibrations of V_K, W_K themselves" (session
  108). *Status:* *unchecked* (standard) + `[exact mod p]` + `[source]`. *Depends on:* S65.2 (terminal), factoriality
  (SGA 2 XI 3.14), Noether–Fano. *Audit:* — (queue item 19).

### 2.6 Audit queue: verdicts to date

Items 1–16 are **done**; 17–35 are open, in priority order. (Full check lists live in the ledger itself.)

1. **S81.1** — **confirmed** (session 92, S92.1).
2. **S82.1** — **confirmed** (session 97, S97.1).
3. **S43.1** — **gap**, corrected to S43.1′ (session 102, S102.1; automatic for r ≥ 5, S102.2).
4. **S91.1–S91.3, S92.2** — **confirmed** (session 107, S107.1; minor dependency corrections).
5. **S48.1 + S48.2** — **confirmed** (session 112, S112.4; minor remarks only).
6. **S88.1** — **confirmed with minor gaps** (session 113, S113.8: cite SGA 2 X directly; geometric π_1; S87.1's local type is load-bearing).
7. **S87.2** — **confirmed** (session 114, S114.5).
8. **S80.1** and **S88.2(b)** — S80.1 **confirmed**, S88.2(b) **confirmed with a minor gap** (session 115, S115.5).
9. **T3 for n = 9** (S25.1) — **confirmed** (session 116, S116.5; signature condition now a theorem; last non-exact input is generic reducedness of D_Y).
10. **S93.1–S93.2** — S93.1 **confirmed**, S93.2 **confirmed with minor gaps** (session 117, S117.5; ledger wording corrected).
11. **S94.4** — **gap** (session 118, S118.4: V_k rows confirmed; M_{n,K} and Engine S rows need a discrepancy correction; reduction needs dim I = dim T).
12. **S95.4** — **gap** (session 119, S119.7: V_k smooth, thresholds confirmed; "close exactly n ≤ 9" overstated).
13. **S96.1–S96.3** — S96.1 **confirmed**, S96.2 **gap** (minor), S96.3 **confirmed** (session 120, S120.6).
14. **S98.2–S98.3** — both **confirmed with minor gaps** (session 121, S121.5: E-rational pencil choice; "subdirect product of normal subgroups of S_d"; "PRC, i.e. (MS-C)" only through the chain or Prestel).
15. **S100.3** — **gap** (session 122, S122.5: hypothesis needs K/ℚ Galois; counterexample via T_9 + (3/7)T_1 + 2/11; S_n generic groups only at sampled degrees; composition-factor step, S_8 sections and generic-over-F_j step confirmed).
16. **S103.1–S103.2** — S103.1 **confirmed**; S103.2 **confirmed with minor gaps** (session 123, S123.4; details in 2.4).

Open items (top of queue first; each names the claim and what the fresh agent must check):

17. **S104.2** (gonality ≥ 14): admissible-cover limit a → 0, Baker specialization, tw ≤ dgon, closedness of {gon ≤ 13}. Rerun `deg104.g`, `cert104.py`. **Next in queue.**
18. **S106.2–S106.4**: X_0(4ℓ) as normalised fibre product, Abhyankar at j = 0, 1728, the u-model of X_0(4), Hajós's lemma, Newton types q = 1, 11. Rerun `mono106.gp`, `def106.gp`.
19. **S108.2–S108.3**: factoriality of V̄, integrality of hyperplane sections, Noether-Fano for RC fibre spaces. Rerun `ord108.py`.
20. **S109.1–S109.4**: smoothness of Γ_n, the bundle description of I, Reid-Tai ages, the arc and generation lemmas. Rerun `gam109.sing`, `cone109b.sing`.
21. **S110.2–S110.3**: one-step and parity lemmas, converse (e), irreducibility of Y_lab, RH bookkeeping in `blk110.py`. Rerun `blk110.py`, `ex110b.gp`.
22. **S111.1, S111.5**: PᵀJP = det(P)·J and the normal form, realisation of every metric/weight choice, Kummer splitting, genus formulas for D_j. Rerun `norm111.gp`. Low priority.
23. **S112.1–S112.3**: Br(K') = 0 over P(i), Sah's lemma, Weil-pairing identification, that (A) is the complement of the converse, the fold argument. Rerun `spec112.gp`, `fib112.gp`, `grp112.g`.
24. **S113.2–S113.6**: subgroup census of PGL(2,11), determinant −1 of complex conjugation on E[11], P-points of X_H as fixed cosets, Ω_f.P = P(i), Rolle bounds, genera vs literature. Rerun `grp113.g`, `mod113.g`.
25. **S114.3–S114.4**: CM image abelian for every n, divisibility, closure of residue fields under the five operations. Rerun `top114.gp`. Low priority.
26. **S115.1–S115.3**: solvable extensions of F lie in P(i), the degree-2 density argument, B(E) bookkeeping, exact C-W hypotheses, Grunwald-Wang with real places split. Low priority after S115.7.
27. **S116.2–S116.4**: subgroups of PΓL(2,8) missing PSL(2,8), Hurwitz census to genus 30, uniqueness of the rigid (2⁴1, 3³, 71²) cover, one real root on every fibre, Mac_K(ℝ) = ∅ step, S116.3 density. Rerun `grp116.g`, `rig116.sing`.
28. **S117.2–S117.3**: extended fundamental group generated by k reflections, N_{S_9}(PSL(2,8)) = PΓL(2,8), real cover existence, fibre types at λ = ∞ of a D_K pencil. Rerun `pgl117.py`. Low priority.
29. **S118.1–S118.3**: Nielsen count in GAP, monodromy over M_{0,4}, the genus, field of moduli = field of definition for mere covers. Rerun `niel118.py`. Low priority.
30. **S119.1–S119.4**: relabelling quotient in GAP, the base orbifold, independent recomputation of R(S), the conic and its norm criterion. Rerun `niel119.py`, `h119.py`.
31. **S120.2–S120.4**: real structure x ↦ κx̄, interlacing, P-rationality of the inv pair and of Ã, B̃, the k ≤ 2 bound, the f = L1^a/L2^b case analysis. Low priority unless a row passes the uniform test.
32. **S121.2–S121.4**: resultant identity, dimension counts, p_a of the root curves. (S121.2 resolved in session 122; Z_{2/3} certified exactly, S122.2.)
33. **S100.3 follow-up** (from S122.5): generic group S_n in every degree for fact 7 with gcd(n, q) = 1 (Serre, *Topics in Galois Theory* 4.4), Engine S (p, q), crossing rows in general degree, fact 6, offset towers of depth ≥ 2, Engine O; status of algebraic dial functions.
34. **S122.3–S122.4**: the Fourier computation, the twisted orthonormalisation step, primitivity over P(i), dimension 6 of the Q_5 line family. Rerun `lines122.py`.
35. **S123.1–S123.3**: associated primes and harmonic decomposition, cost (deg H)! for lines through a point, degree-3 forms in I(V_R) are a_3 and a_2 H_1 only. Rerun `wid123.gp`.

## 3. Retractions & Corrections

### 3.1 Formal retractions (ledger §7)

| Retracted | By | What it affected |
| --- | --- | --- |
| S49.4, S50.3; closures in S49.2–S50.2 for n ≥ 10 and by padding | S51.1 | degree 10–12 closures, A_9 r = 5, A_10 r = 6; the 49–50 archive still states them (frozen) |
| RHJ_10 as a route (S68.3) | S70.2–S70.3 | the scope (i) field-independent transfer |
| "the planes of S78 are genuine" | S79.1 (block planes) | the S78 plane mechanism |
| the repo's "≤ 8 real crossings" for egg × quintic | S73.4 | T5 reach |

Also stated in `Start here.md` §8: **"The 49–50 archive's degree ≥ 10 and padding conclusions are retracted
(S51.1)."** The archive text is frozen and still contains the retracted statements, so nothing may be quoted from it
without S51.1.

### 3.2 Corrections, gaps and supersessions (with what replaced them)
- **S43.1 → S43.1′** (S102.1, audit **gap**). Original claim: goal ⟺ every M_{n,K} has a P-point. Fault: fact 7
  reads off only real roots **in [−1, 1]**, and M_{n,K} has real points (r = 1, 3) with every real conjugate outside
  that interval. Replacement: S43.1′ requires a P-point with σ(y) ∈ [−1, 1] for some real place σ. By S102.2 (at most
  four real roots of T_n + ax + c outside [−1, 1]), S43.1 = S43.1′ for r ≥ 5, so **every open case, the totally real
  forms and all geometric statements on M_{n,K} are unaffected** (S102.3). **Arya (Dec 6): no hyperbolic readout
  exists in the toolkit (the catenary y = cosh(pφ) is not constructible; no constructor gives it), so S43.1′ is
  final.**
- **S81.4 → restricted** (S92.2). The field with G_F ≅ ℤ_ℓ ⋊ ℤ/2 violates fact 2; given fact 2, (B) ⇒ (A) needs no
  fact 7. The example survives only as evidence that (B) ⇒ (A) is not formal.
- **S93.2 → corrected wording** (S117.5, audit confirmed with minor gaps). For a real decic field K over P, every
  P-line in V_4(K) is a split or unitary Laurent line, or a trinomial line when Q has a double root; complex lines of
  V_4 ⊂ ℂ^{10} are Laurent `[numerical]` only. Minor gaps: the unitary fifth root κ ∈ P(i) needs cos(θ/5) ∈ P
  (fact 3); the case κ = ∞ (y = 1 − 1/σ); deg t > 3 in the normal form; rank 8 also in the double-root normal form.
- **S112.3(b) → real-place column corrected** by S113.6 (real points per real j on X_0(11), X_ns^+(11), X_{S4}(11),
  X_s^+(11) are 2, 5, 5, 6).
- **S118.3 → superseded** (S119.1). S118.3 assumed the reduced Hurwitz curve H′ had genus 2–3; in fact H′ has
  **genus 0**, so the family is rational over ℚ rather than finite over ℚ.
- **S121.2 → float slip** (S122.1–S122.2). S121.2 reported that the leading-constant-1 model of Z_{2/3} was not
  F-rational, with F = ℚ(√(3·53·1069)); the cause was θ₀ evaluated in double precision. Replacement `[exact]`:
  Z_{2/3} is exactly F-rational with F = ℚ(√169971), certified in PARI (discriminant identity, 3²1³ at the outer
  pair, interlacing at both embeddings, S119.5 points ℓ′ ∈ F, N(ℓ′) = p).
- **S120.2 "Field" → restored** (S122.2), i.e. "defined over F" holds at S = 2/3; and the **S120.2 route itself was
  closed by Arya (Dec 10)**: the toolkit cannot draw the graph of a rational function y = A(x)/B(x) of degree > 1/1,
  so the crossing form does not put the S119 family into P. The weaker form (a drawable curve plus a pencil
  restricting to φ) remains a computation on the project's side, Phase C1.
- **S103.4 / S104(b) payoff → amended** (S105.2). P-density of X_M(P) over the totally real region is automatic, so
  the meaningful invariant is gonality over ℚ / points of bounded degree (Frey), not P-density.
- **S94.4 → gap** (S118.4). V_{n−4}, V_{n−5} rows confirmed (V_k smooth); **M_{n,K} has discrepancy 3 − d and
  Engine S (p, 1) discrepancy 5 − p at μ_p-doubled points**, so those rows are unproven for n ≥ 11 and p ≥ 6 pending
  an S87.2-type correction. Very ampleness not needed (birational Segre pullback); root polytope reflexive and normal;
  the one-step reduction needs dim I = dim T or an RC base.
- **S95.4 → gap** (S119.7). V_k is smooth for every k ≤ n − 1 (no singularity hypothesis needed; K nef ⇒ not
  uniruled by Miyaoka–Mori, BDPP not needed); thresholds n ≤ 9 (T1), n ≤ 8 (fact 4) confirmed; **"T1 chains close
  exactly n ≤ 9" is overstated**. Corrected reading recorded in §2.4 above: chains may leave V_j only from a point of
  R(V_j); failure for n ≥ 10 is not shown (R(V_j) missing algebraic points is Bogomolov's question), and closure at
  n = 9 is S48 for r ≤ 3 only.
- **S100.3 → gap** (S122.5). The example "a real Galois S-extension of a number field inside P" is false without
  K/ℚ Galois (counterexample through T_9 + (3/7)T_1 + 2/11); S100.4(a) needs the same restriction; S_n generic groups
  were shown only at sampled degrees. Hypothesis to read: **a real Galois S-extension N/K in P with K/ℚ Galois (e.g.
  K = ℚ), equivalently S a composition factor of the closure over ℚ.** Composition-factor step, S_8 sections (GAP:
  A5, L(2,7), A6, A7, A8) and generic-over-F_j step confirmed; with the wording fixes, confirmed with minor gaps.
- **S96.2 → minor gap** (S120.6): needs y(t) to generate A_{Z(t)} (restrict to I°, χ_y squarefree) and only the
  moving part of Z(t) dominates C; conclusion unchanged.
- **S48.1 → minor remarks** (S112.4): Q_{f0} ≠ 0 implicit, singular fibres harmless, primitivity of K unnecessary.
- **S81.1 → caveat** (S92.1): a ℚ^{tr}-based proof must not use Σ = {σ0} over a non-totally-real field (the original
  does not).
- **S115.7 → correction of S115.1–S115.3's significance.** The genus-one points produced lie in the **real solvable
  closure**, already inside P, so S115 adds **no number** to P: the results are statements about curves (density),
  not about new algebraic numbers. Consequence: Phase B′ (milestone M-B′1) was **suspended** and session 116 re-planned
  the line around number-bearing targets.
- **S105.3's search status:** "no member with group ⊆ PΓL(2,8) of small height" is a finite negative search (12.5
  million over ℚ), not a theorem; likewise S117.4 (71.8 million, 3.1 million totally real).
- **S123.4's corrections to S103.2** (audit): parity conditions m even (q = 7), k − m even (q = 2) missing from the
  text; the "a-direction point with a 7-cycle" claim is wrong for q = 7 though its conclusion holds; `psl103.g`
  misses the genus-2 datum (2,2,2,2,2) (harmless); "transversally" should read "odd contact". Type set
  {1 2⁴, 3³, 9, 1²7} and all consequences unchanged.

### 3.3 Route closures that are not retractions (the Dropped list)

These were **negative results by design**, not errors: Route 2 (unbounded P-parameter families; answered Dec 1: no
toolkit family has unboundedly many P-parameters with linear degree growth and no curve-combining operation), Route
3a (S91), Route 3b (S101), Route 3c (S96), Route 4 (S99), Route 5 (S98), Route 6 (S104), Route 7 first test (S105.3,
parked); plus B4 as a generation mechanism and Hecke closure (S114.4), D_K pencils as carriers (S117.3), fibrations
of V_K/W_K themselves (S108), Q₄-lines as a P-point source (S122.3), and the S123 closing-row census. All are
**scoped**: each says a named mechanism cannot work, never that "no mechanism exists".

---

## 4. Controlled Totally Real Points / Taylor-Type Landscape & MathOverflow Question

### 4.1 The exact statement needed (`Landscape` §1)

K is a degree-n extension of P, defined over a number field F0 ⊂ P with its real place σ0 (P ⊂ ℝ).
X = M_{n,K} is the Chebyshev moment surface (S43.1; smooth, geometrically irreducible, real points for every
signature, S81.2).

**Wanted:** a point of X over a field L that embeds in P. By S81.1 it suffices that L be **totally real over σ0**
**and P-tame**; by S82.1 "P-tame" means the Galois closure of L/F0 is built from layers P absorbs:
- **cyclic layers** (real cyclic layers are Chebyshev roots, fact 7 with a = 0);- **layers with a subgroup of index ≤ 8** (fact 3; composition factors among A_5, A_6, PSL(2,7), A_7, A_8);- **layers cut out by the engines** (fact 7, real trinomial roots, toolkit crossings).

**Everything else in the chain is proved (S81.1, S82.1). This is the whole remaining gap over P.**

### 4.2 What is known: the literature boundaries

**Reality control, no group control.** Moret-Bailly (Ann. Sci. ENS 1989; form quoted in arXiv 1509.05941, Thm 2.1): a
smooth, geometrically irreducible X over a number field has a point over some finite L split at prescribed places
(real places included). Equivalently ℚ^{tr} is PRC (Pop 1996; Green–Pop–Roquette 1995). Used in S81.1. **L's Galois
group is the monodromy of a generic projection, typically S_N** — this is exactly the missing group control.

**Group control, no reality control.**
- **Curves:** solvable points for genus ≤ 4 over any field (Pál, Canad. J. Math. 2004); genus one over ℚ with
  semistable Jacobian, locally soluble (Çiperiani–Wiles, Duke 2008); genus ≥ 5 open, tied to Bombieri–Lang (Rawson,
  arXiv 2211.10367: varieties parametrising points over extensions with a fixed solvable group are of general type).
- **High dimension:** Wooley (arXiv 1501.01789, Thm 1.1): smooth geometrically integral X over a field algebraic over
  ℚ has a solvable point once dim X ≥ 2^{2^{deg X}}, through towers of steps of degree ≤ deg X; a totally real variant
  for odd-degree X (Cor. 4.6), motivated by Çiperiani–Wiles Remark 2.8.2 on totally real solvable extensions.
- **Resolvent-degree methods** (polar cones, Sylvester obliteration: Heberle–Sutherland; Gómez-Gonzáles–Wolfson):
  points over bounded-RD extensions in large ambient dimension (S42.4).

**Both controls: open.** Taylor asked whether ℚ_{tot,S} ∩ ℚ_solv is PSC ("extremely important consequences";
Bary-Soroker–Fehm, arXiv 1106.1310). Whether ℚ_solv is PAC is a long-standing open question (same survey). **The case
S = {∞} of Taylor's question implies the goal** (*unchecked*, short): totally real solvable numbers lie in P; if
ℚ^{tr} ∩ ℚ^{solv} is PRC, the S81.1 argument with ℚ^{tr} ∩ ℚ^{solv} in place of ℚ^{tr} gives P real closed. **Our goal
asks for less than Taylor's question** (P also has trinomials, Chebyshev roots, crossings); **no result in between is
known to us.**

**Measured in this project.** Gap-free targets are of general type (S76 census; M_{9,K} is a general-type surface);
P-dense targets are Fano or CY but leave a rationality gap. Every natural finite map measured has large degree and
full monodromy (65, 180, 198, 1680, ≥ 2638).

### 4.3 Is the goal false? (Landscape §3, discussion of Nov 30)
- **A disproof of P as defined is out of reach unconditionally** (*unchecked*): P is closed under exp, log and trig,
  so showing α ∉ P needs transcendence results at Schanuel strength. Chow ("What is a closed-form number?", Amer.
  Math. Monthly 1999, arXiv math/9805045) shows Schanuel's conjecture settles which algebraic numbers are reachable
  with exp and log (radical ones only, as recalled); **unconditionally this is not known even for an S_5 quintic**, as
  far as we know. Purely algebraic closures (the trinomial closure of the MO question; P without exp/log/trig) can in
  principle be disproved.
- **Counterexample shape (algebraic version):** a real field F ⊂ ℝ_alg closed under the operations, not real closed.
  It has proper totally real extensions (S81.1), whose Galois groups have only simple quotients with **no subgroup of
  index ≤ 8** (S82.1). Essential dimension and resolvent degree do not apply (a single number field has essential
  dimension 0), which is why every obstruction found was a **real-signature** one.
- **Real-root counting can never be the obstruction** (*unchecked*, short): a field in which every extension has 0 or
  ≥ 4 real places would be closed under real roots of every polynomial with ≤ 3 real roots (trinomials included), but
  no such non-real-closed field exists: if F has a totally real extension E, choose α generating E positive at exactly
  one real embedding (approximation for finitely many orderings); then F(√α) has exactly 2 real places. If F has no
  proper totally real extension, it has an extension with exactly one real place (S81.4 shows such fields exist
  without fact 7). **So a counterexample, e.g. for the trinomial closure, must use the shape of the engine polynomials
  (Galois and ramification structure), not their real-root counts.**
- **Assessment:** the goal is more likely true than false (fact 7 reaches every signature in every degree; only the
  controlled Skolem step is missing), and proving it is probably near research-frontier difficulty.

### 4.4 The five open paths, with assessment (Landscape §4, §6–§11)

1. **P-tame maps (main line).** If a variety dominating the target has a map to ℙ^d that factors as a tower of P-tame
   covers (degree ≤ 8, radical, Chebyshev or trinomial pullbacks), real points over P-points of the base climb the
   tower: Theorem G (repo) from curves to surfaces. Opening up Moret-Bailly's proof lands here too: its points come from
   fibres of a finite projection, so its point fields have that projection's monodromy. **Status: no support yet**
   (natural maps have full monodromy). A uniform-in-K version would be a resolvent-degree-type bound; **per-field maps
   using K's own structure are not ruled out**.
2. **Curves on the target (Pál / Theorem G).** Explored (sessions 53–58): degrees too large; Rawson's result suggests
   general-type settings are where this fails.
3. **High dimension (Wooley, Brauer–Birch).** P absorbs steps of degree ≤ 8 and the target equations have degree ≤ 7,
   but M_{9,K} has 9 variables against Wooley's ~2^{2^7}. Needs a target whose dimension grows without bound (an
   engine whose parameter count grows); none found among fixed-shape engines (S51, S73–S76).
4. **Rationally connected targets.** Fano targets (V_K, W_K) spread one point to many over large fields (Kollár, as
   recalled, *unchecked*), but whether P is large (ample) is open (S41.2), and these targets carry the extra
   rationality condition (S76 trade-off).
5. **Literature (cheap).** Read Çiperiani–Wiles Remark 2.8.2; look for any result on Taylor's question for
   S = {∞}; check the MO thread (trinomial closure) for responses.

**Picture.** The problem sits **between Taylor's question (above it) and resolvent degree (beside it)**. The lever
neither literature has: **P absorbs far more than solvable layers.** The most distinctive thing to look for is a
**P-tame map** on a variety over the target; paths 3 and 4 are ways around it.

**Updates after sessions 85–90** (Landscape §6–§11):
- **Path 5 (literature):** done except the MO thread (fetch tool blocked; Arya checks by hand). No newer result on
  Taylor's question or on "ℚ_solv PAC?". Wooley's Cor. 4.5/4.6 need dim ≥ exp(2^{d+2}(log d)²); **Cor. 4.6 (odd
  degree, totally real K) gives a point over K itself.** Fichou–Monnier–Quarez (arXiv 2607.03408, 2026) define the
  *monoreal closure* (exactly one real root in every real closure); not relevant to the goal. No real-root-controlled
  resolvent-degree literature found.
- **Path 2 with real control** (S85.2): over P a curve needs only one real point in a fibre of a degree-≤ 8 map, so
  real curves of genus 0, 2–5 and non-bielliptic genus 6 have dense P-points (canonical maps; the dP5 conic bundle for
  g = 6). This is where P beats ℚ^{tr} ∩ ℚ^{solv} (which needs totally real fibres) and Pál's solvable points (g ≤ 4,
  no reality). **Genus one: P-points ⟺ index ≤ 8, open.**
- **But** (S85.3): on any twisted target, a P-rational curve of genus ≤ 2160 for A_9 (≤ 6 for PSL(2,8)) must lie in a
  parameter family on which the simple group acts faithfully (component lemma S80.1 + Hurwitz), or serves finitely
  many K. So low genus does not escape the S80 pattern on M_{9,K}. For path 1 this is a filter: a P-tame structure can
  only live on A_9-faithful families that are rationally connected of dimension ≥ 4, or that have their own P-point
  mechanism (e.g. lines and conics on the Fano targets).
- **Genus one** (§7): P(i) has no solvable extensions (Kummer, S86.1), so Galois images over P(i) are perfect. For an
  elliptic curve E/P the image on E[ℓ] over P(i) is trivial or SL_2(F_ℓ) with ℓ ≥ 11 (S86.2), and a real genus-one
  curve over P has dense P-points unless its period meets B(Jac) = {ℓ : full image} (S86.3). So over P the Taylor-type
  problem on curves stops exactly at genus one with "big" Jacobian torsion: **the real division values of an elliptic
  period (test object: real 11-torsion of y² = x³ + x + 1, degree 12 with two real places, PGL(2,11))**. These layers
  are **never totally real** (complex conjugation fixes two lines of E[ℓ]), so they are not instances of (RG_S); they
  are implied by the goal and by nothing smaller that we know. They are the elliptic analogue of the trig closure
  (circle division, cos(θ/n)), which P has by fact 7 with a = 0.
- **Path 1, first level, on M_{9,K}** (§8): M̂_9 has 45360 simple elliptic singular points (charpoly ∝ T_9 ± 1) and a
  smooth boundary; with K = O(18) the BDELU criterion gives covering gonality ≥ 12 and degree of irrationality ≥ 12
  (S87.1–S87.2). So no covering curve family of gonality ≤ 11 and no dominant map of degree ≤ 8 to a uniruled surface
  exists on M_{9,K}; curve sources (S85.2, S86.3) give P-points only on countably many curves. **Where path 1 can still
  live:** an unbounded first step on M_{9,K} (trinomial, Chebyshev or radical covers of degree ≥ 12 over a uniruled
  base), towers through non-uniruled surfaces, or bounded first steps on the Fano and CY targets (cov.gon 1 or ≥ 2),
  where every positive chain so far has lived.
- **Unbounded first step, uniform in K** (§9): a trinomial x^D + ax + b has one scale-invariant parameter
  j = a^D/b^{D−1}, so its root field over k(Y) is pulled back from a curve. For S ∈ {A_9, PSL(2,8)}, an S-equivariant
  first step onto a uniruled Y by such an engine would make M_9 dominate a curve of genus ≥ 2 on which S acts
  faithfully. But M̂_9 is a complete intersection, hence simply connected (SGA 2), and dominates no curve of genus ≥ 2
  (S88.1, S88.3). Radicals and T_D(x) = b fall the same way. **What survives on M_9:** uniform steps by engines with
  ≥ 2 essential parameters (fact 7 with a ≠ 0, fact 4), tested against the quasi-étale covers M̂_9 → M̂_9/S (S88.2);
  per-K trinomial steps, which are fibrations of M_{9,K} over curves of genus ≤ 1 (S88.4); towers through auxiliary
  covers; and the Fano/CY targets (S87.3).
- **Uniform two-parameter engine** (§10): a uniform step by any engine is an S-equivariant map from M_9 to the
  engine's S-labelled root tuples, so the S-cover M_9 → M_9/S is a pullback of the engine's labelled-subset cover
  (S89.1). The quasi-étale test of S88.5 passes (the discriminant transpositions never reach the S-quotient; infinity
  only constrains pole orders, S89.3). With base M_9/S the step is equivalent to Theorem 43.1's problem over the
  function field k(M_9/S) for the padded Galois S-algebra (S89.4), and the same holds for fact 4 and any engine.
  **Uniform (S-invariant base) constructions restate the problem; path 1 has to work per K with the twisted
  P-structure.**
- **PSL(2,8)-specific window** (§11): the component filter S80.1/S85.3 does not cover PSL(2,8), which acts on a
  rational threefold (Prokhorov). One-parameter PSL(2,8) families are blocked by reality, since a totally real fibre
  needs two real involution branch points (S90.1). Rigid (Belyi) families never qualify, although the Hurwitz-group
  dessin is itself a Bézier × y = x³ crossing over ℚ (S90.2). The minimal real families have four real branch points,
  genus-1 root curves and Galois closures of genus 43. Equivariant maps from rationally connected PSL(2,8)-varieties
  cannot reach M_9 and are overdetermined into D_K (S90.3).

### 4.5 The MathOverflow post (draft; thread posted Nov 30, 2026)

**Title:** *Is the field obtained from the real solvable numbers by iterating real roots of $x^n+ax+b$ real closed?*

**Tags:** open-problems, field-theory, galois-theory, real-algebraic-geometry, nt.number-theory.

**Definitions.** Let $L = \mathbb{R}\cap\mathbb{Q}^{\mathrm{solv}}$ be the field of real algebraic numbers whose Galois
closure over $\mathbb{Q}$ has solvable Galois group. Let $M$ be the smallest subfield of $\mathbb{R}$ such that

- $L \subseteq M$, and
- if $a, b \in M$, $n \ge 2$, and $\tau \in \mathbb{R}$ satisfies $\tau^n + a\tau + b = 0$, then $\tau \in M$.

So $M$ consists of the real numbers reachable from $L$ by field operations and by repeatedly adjoining *real* roots of
trinomials $x^n + ax + b$ whose coefficients were already reached.

**Question.** Is $M$ the field $\mathbb{R}\cap\overline{\mathbb{Q}}$ of all real algebraic numbers?

**What the draft can show.**

1. *Reduction to odd degree.* $M$ is Euclidean: if $m > 0$ is in $M$, then $\sqrt m$ is a root of $x^2 - m$. So $M$
   has a unique ordering, and by Artin–Schreier the question is equivalent to: *every odd-degree polynomial over $M$
   has a root in $M$.*
2. *One step is not enough.* A real trinomial $x^n + ax + b$ has at most 3 real roots, since its derivative has at
   most 2. Let $f$ be a totally real quintic over $\mathbb{Q}$ with Galois group $S_5$ and root $y$. The largest
   solvable subextension of its splitting field is $\mathbb{Q}(\sqrt{\operatorname{disc} f})$, so $f$ stays
   irreducible over $L$, and $L(y)$ has five real embeddings over $L$. A generator $\tau$ of $L(y)$ would then have
   five real conjugates over $L$, so $\tau$ is not a root of any trinomial over $L$. In other words,
   $L(y) \neq L(\tau)$ for every real trinomial root $\tau$ over $L$ — **which is why the question is about towers.**
3. *Degree 5 with one real root.* Classical Bring–Jerrard works over $L$ in this case. On the trace-zero part of
   $K \otimes L$ (with $K = \mathbb{Q}(y)$), the trace form has signature $(2, 2)$. Since $L$ is Euclidean, the quadric
   $\operatorname{Tr}(\tau^2) = 0$ contains an $L$-rational line. The binary cubic $\operatorname{Tr}(\tau^3)$
   restricted to that line has a real root, which lies in $L$. This gives (generically) a generator with
   characteristic polynomial $x^5 + c_4x + c_5$, so $y \in M$. The same argument removes three coefficients in any
   degree $D$ whenever the field has at least 2 complex places, but the draft does not see how to continue.
4. *Relation to the complex version.* If the answer is yes, then $M(i) = \overline{\mathbb{Q}}$. Then
   $\overline{\mathbb Q}$ is also obtained from $\mathbb{Q}$ by iterating (complex) roots of trinomials, since cubics
   and radicals reach $\mathbb{Q}^{\mathrm{solv}}$. So this question is a **real-roots-only strengthening of the tower
   form** of [Expressing every algebraic number using roots of trinomials?](https://mathoverflow.net/questions/214693),
   which asks the one-step version over $\mathbb{Q}$ with complex roots allowed.

**What the draft would like to know.**

- Is this known, or does it follow from known results? The complex tower version is not settled either. It seems to
  sit near Hilbert's 13th problem and resolvent degree, but resolvent degree concerns generic polynomials, and its
  upper or lower bounds do not visibly apply to individual algebraic numbers.
- The first cases the draft cannot settle: **is a real root of an $S_5$ quintic with 3 or 5 real roots in $M$?**
- A weaker variant: allow $M$ to be closed under real roots of all polynomials of degree $\le d$ over $M$ for some
  fixed $d$, in addition to trinomials.

**Motivation (verbatim sense):** this came up in studying which real numbers a family of geometric constructions can
reach. The constructions intersect curves, so they can only produce real points. They are known to reach $L$ and to be
closed under real roots of $x^n + ax + b$ and of polynomials of degree $\le 8$, so a yes answer (even for the $d = 8$
variant) would show they reach every real algebraic number.

**Project-side status of the MO items.**

- The thread was **posted Nov 30**; the fetch tool cannot reach MO, so **replies are unknown** and Arya checks by
  hand. This is an open question in `Start here.md` §7.
- A **second, shorter MO question** was proposed (Dec 6, after session 110; optional, awaiting Arya): *is
  2cos(2π/23) in the smallest subfield of ℝ closed under real roots of trinomials x^n + ax + b and of polynomials of
  degree ≤ 8?* Session 110 shows it is equivalent to a point on one twisted curve Z_{K,m} over a field of that kind,
  that complex conjugation gives only a parity condition (n ≡ 0 mod 22, both real roots in one block), and that
  Hölder's casus-irreducibilis argument breaks for trinomials: 2cos(2π/7) = (20α⁵ + 24α⁴ − 21α³ + 91α² − 7α + 623)/581
  with α a real root of x⁶ + 49x − 49. A specialist in Galois theory of trinomials or in PRC fields might know an
  invariant.
- A **third suggestion** (S100.5(C), Dec 5, optional): after 100 sessions the cleanest open statement is short — a
  field F ⊂ ℝ_alg containing ℚ and closed under real roots of x^n + ax + b (all n; a, b ∈ F): is F real closed?
  Equivalently (S91.2, S98.3): is F PRC? Would Arya add the PRC equivalence to the MO post (or post it separately)?
  Experts on PRC and ample fields may know whether fields closed under one special family can be PRC.

### 4.6 Weakest sufficient statements (the ladder the project actually uses)

From weakest/cleanest to strongest:

1. **P real closed** (the goal).
2. **(MS-2):** every polynomial over P of degree n ≥ 10 with exactly 1 (n odd) / 2 (n even) real roots has its real
   roots in P (S91.1; needs facts 1, 3 and S48). Moves every open case to signature r ≤ 2.
3. **(MS-C):** every geometrically integral curve over P with a smooth real point has a P-point (S91.2; needs facts 1,
   2). Equivalent to P PRC; a disproof is a non-dense P-point set on a curve of genus ≥ 6 with P-gonality ≥ 9.
4. **(MS-Sym):** P absorbs real roots of large-degree S_d polynomials over number fields inside P (S98.3).
5. **(RG_S)** for the 21 simple groups with m(S) ≥ 9; the totally real nonic cases need only (RG_{A_9}) and
   (RG_{PSL(2,8)}) (S82.4).
6. **P-tame point on M_{n,K}:** a point over L ⊂ P that is totally real over σ0 and whose Galois closure over F0 is
   built from cyclic, index-≤ 8 and engine layers (Landscape §1; everything else in the chain proved).
7. **Taylor's question** for S = {∞}: ℚ^{tr} ∩ ℚ^{solv} is PRC (implies the goal; strictly stronger).
8. **Solvable-point statements on curves:** (Sol_ℝ) for genus one (S115.1) and Pál's genus ≤ 4 — sufficient only for
   density on curves, not for new numbers (S115.7).

---

## 5. Ruled-Out Mechanisms & Scoped Obstructions

Each entry names the mechanism killed and the scope of the kill. None of these says "no mechanism exists"; the project
records them precisely because "no known mechanism" is the problem itself.

### 5.1 Uniform constructions on the target M_{9,K} (S87–S89)
- **Bounded first steps over uniruled bases** — killed by cov.gon(M_9) ≥ 12 and irr(M_9) ≥ 12 for every K (S87.2,
  audited S114.5; 45360 simple elliptic points, K = O(18), BDELU). Scope: covering curve families of gonality ≤ 11,
  dominant maps of degree ≤ 8 to a uniruled surface, degree-≤ 8 curve sources.
- **One-parameter engines, uniformly** — killed by geometric π_1^ét(M̂_9) = 1 (M̂_9 a complete intersection; SGA 2)
  plus: no dominant map M_9 → curve of genus ≥ 2 (S88.1, audited S113.8 with minor gaps). Trinomials, radicals and
  T_D(x) = b all fall the same way (S88.3).
- **Uniform steps by any engine** — they are S-equivariant maps to the engine's labelled root tuples (S89.1), hence
  equivalent to Theorem 43.1's problem over k(M_9/S) for a padded Galois S-algebra (S89.4). Scope: any S-invariant
  base. Progress must use the **twisted P-structure per K**.
- **PSL(2,8) equivariant images of rationally connected varieties into M_9** — impossible (would be ℙ¹ or a rational
  surface with faithful PSL(2,8)-action); into D_K overdetermined (S90.3(c)). Note the component filter S80.1 does
  **not** cover PSL(2,8) (SL(2,8) ⊂ Cr_3), so this is a separate argument.

### 5.2 PSL(2,8)/PΓL(2,8) carriers for r = 9 (line P8, sessions 116–123)
- **Rigid (2,3,7) Macbeath carriers** — dead: the rigid PSL(2,8) nonic has exactly one real root on every real fibre,
  so Mac_K(ℝ) = ∅ for totally real K (S116.4 `[exact]`). Genus-≤ 30 PSL(2,8)-curves are only (2,3,7) genus 7 and
  (2,3,9) genus 15.- **(2,3,9) carriers** — dead by S90.1: no three-point PSL(2,8) family is totally real (S117.1).
- **PΓL(2,8) with only real branch points** — impossible: the group collapses to PSL(2,8) (S117.2). Only a
  genus-0 family with an **outer order-3 conjugate pair** (signature (2⁴1, 3²1³, 2⁴1, 3²1³)) survives; this is the
  family eventually built in S118–S119.
- **D_K pencils (X fixed)** — carry only three-point exotic families, never totally real (S117.3); no ℚ-member with
  group inside PΓL(2,8) among 71.8 million (3.1 million totally real) tested (S117.4 `[exact]`).
- **Pencils on a polynomially parametrised toolkit curve** — realise neither base change φ nor ψ (S120.4); ψ is the
  only other rational-root-curve base change (S120.3).
- **Rational-function graphs y = A(x)/B(x)** — **not drawable** in the toolkit (Arya, Dec 10): only degree 1/1
  (affine images of `power_law 1 (−1)`) is reachable; projective maps unusable, no constructor builds the zero set of
  y·B(x) − A(x) or divides graphs, no warp preset does v·u. Single points are reachable via `inter_x`/`inter_y`, not
  the curve. So the S120.2 crossing route is **closed**; the weaker form (a drawable curve plus a pencil restricting to
  φ) remains a computation, Phase C1.
- **Uniform containment in D_K (X moving) or fact 5** — negative expected dimension along every dial curve (section
  degree d: −8d − 3 for d ≤ 8; lines 29 conditions vs 10; conics 53 vs 17), W1 (S121.4). Fano closing rows would
  contain every family over ℂ(λ) (Tsen–Lang) but do not close fields.
- **Q₄-lines as a P-point source** — real lines on Q₄ = 6p₄ − p₂² = 0 are imprimitive (|z_j| constant,
  χ_z = g(x³), Cauchy–Schwarz), so no P-line on Q₄_K for primitive totally real K (S122.3).
- **Closing rows via the linear-space mechanism** — need a₃ ∈ I(R) of codimension 2 and residual weight ≤ 8, or a
  hypersurface row of degree ≤ 8. **No closing row qualifies**: D_K weights 4, 5; G3_S degree > 43 for T_6 and > 24
  for ten special S; fact 5 > 30; row G > 28; a₃-rows have codimension ≥ 4 (S123.2–S123.3 `[exact mod p]`).

### 5.3 Routes of the research plan (all closed or parked)
- **Route 2 (unbounded P-parameter families; curve-combining).** Closed Dec 1: no toolkit curve family has
  unboundedly many P-parameters with linear degree growth, and no curve-combining operation exists; general
  P-linear maps are reachable from axis scalings and 45° rotations (`scripts/shear91.py`).
- **Route 3a** — negative (S91). **Route 3b** — closed (S101): dominated-locus theorem rigorous but vacuous on the
  frontier (targets are twists of one curve per degree); uniform constructions with ≤ N dials give RD(n) ≤ N, so
  RD(n) → ∞ kills them, and unconditionally the problem is Hilbert-13-hard; offset towers escape. **Route 3c** — closed
  (S96): realisation varieties are twists of Ĩ_D with K ≡ π*O(2g − 2) independent of d, so Moret-Bailly freedom is
  cancelled; only curves of genus ≥ g lie on them; rational curves through the incidence are engine root curves or
  reduce to fact 3.
- **Route 4** — closed (S99): the (2,2,2,3) PSL(2,8) Hurwitz curve is ℙ¹_ℚ and explicit, but the tested row does not
  contain it; even containment leaves P-points on twists of a non-rational surface.
- **Route 5** — closed (S98): **no soft invariant survives.** Local, archimedean, height and cohomological invariants
  are void on fields containing L (S98.1: D_w ∩ G_F = 1 at finite places, one ordering, Bogomolov/Northcott fail,
  vcd ≤ 1). Composition-factor fields closed under fact 2 are PRC, hence equal ℝ_alg (S98.2). Parameter and
  branch-count invariants are vacuous (S101). **The only remaining disproof shape is a non-dense P-point set on a
  curve of genus ≥ 6 with P-gonality ≥ 9.**
- **Route 6** — closed (S103–S104): rational curves on special covers force PSL(2,8)-subfamilies of the engine; fact 7
  branches only at (0, ±1) and ∞, no line or conic works, expected dimension negative; X_{PΓL(2,8)} along the fact-7
  pencil has geometric gonality ≥ 14 for almost all a (K_15 minor, Baker specialization, tw ≤ dgon), so fact 3 cannot
  make it P-dense. Belyi maps and 3-point fibres are the curve form (W3).
- **Route 7** — **parked** after a negative first test: no member with group ⊆ PΓL(2,8) of small height in fact 7 over
  ℚ (12.5 million), ℚ(√2), ℚ(√5), or in odd Engine S (5, q) (S105.3).
- **Direction 1 ((T) at ℓ = 11)** — reduction recorded, **open**: (T)_ℓ ⟺ absorption of X_0(4ℓ) → X_0(4). Only five
  degree-12 engines have 11-cycle germs, all on the dial boundary; trinomials fail on the X_0(4) route; fact 7 lines
  and conics fail except the X_0(2)-conic datum (**undecided**); rest is W1 (S106).
- **Direction 3 (fibrations of V_K, W_K)** — stop rule met (S108): no RC generic fibre / no maximal singularity over
  ordinary blow-ups (nodes n ≤ 4, singular lines n ≤ 2); general (3,5) Fano 6-folds superrigid (Pukhlikov); V̄ not
  covered. Only an auxiliary Y ⇢ V_A with cubic-type fibres survives, parked.
- **Direction 2 (trinomial incidence)** — stop rule met (S109): birationally a rational-fibre bundle over
  𝒢_C = (Cⁿ × Γ_n)/S_n with K ample; the degenerate locus is a cone over Γ_{A_0}, so arcs need a P-point of Γ_{A_0}
  (the frontier curve again).
- **Direction 4 (2cos(2π/23) in the trinomial closure)** — stop rule met (S110): reduces to a T-point on Z_{K,m}
  (genus ≈ 1.05·10¹⁷ at p = 11, m = 2), an (MS-C)-shaped problem; parity only.
- **Direction 5 (offset towers)** — stop rule met (S111), **W1 confirmed for towers**: tower steps are
  order-free sums of single offsets, readout fields are residue fields on D_j, generic group S_D, square-class
  reduction needs genus-one layer curves for degree ≥ 10. Offset towers add no numbers.
- **Genus-one Phase B ((T)_11)** — **parked** at the session-115 checkpoint (M-B1, M-B2 not reached); B4 cannot
  generate J(P) (S114.4); hence entry steps B2/B3 are required, and the line was re-planned.
- **Genus-one Phase B′ (solvable side)** — **suspended** by S115.7 (no new numbers).
- **Chain-stall reading** — corrected (S119.7): does **not** show chains fail for n ≥ 10; R(V_j) missing algebraic
  points is Bogomolov's question. Closure at n = 9 is S48 for r ≤ 3 only.

### 5.4 Toolkit / repo-level obstructions (hard limits, not mathematics)
- **No hyperbolic readout:** the catenary y = cosh(pφ) is not constructible and no constructor in `Pptc/Defs.lean`
  gives it; nothing adds two curves; `exp_two` gives one exponential. Drawable: the hyperbola (from
  `power_law 1 (-1)`, scaled, rotated 45°, one half-branch), curves rational in eᵗ, and the numbers cosh c, sinh c.
  Hence the a = 0 case of fact 7 is covered by numbers, a ≠ 0 is not, and **S43.1′ is final**.
- **No rational-function graphs** (degree > 1/1), no curve-combining, **no Serret curves**, no quintic graphs with P
  coefficients, ℚ-graphs only up to degree 6.
- **No elliptic-logarithm inverse:** the first-kind elliptic logarithm is P-constructible
  (`ellipticF_Pconstructible_of_pos`), but its inverse (`jacobiAm_Pconstructible`) is open, reachable only at dyadic
  multiples and sums; the missing repo item is a drawing route for z ↦ log z on a circle or line. So the toolkit does
  not divide by 11 directly.
- **Offsets of any curve with P parameters are drawable** (since Nov 19): genus-1 curves are drawable, e.g. offsets of
  ellipses (genus 1, *unchecked*: the offset is birational to w² = b²cos²θ + a²sin²θ). Open on the project's side:
  whether some ellipse offset with a toolkit pencil realises a (2,2,2,3) PSL(2,8) member E ∩ {g = t} (S99.2).
- **No git repo with push access for `scripts/`** (would free most of the 2 MB project knowledge budget; 1.6 MB used).

### 5.5 The general shape of the obstruction (why the problem is hard)
- **Real-root counting is never the obstruction** (Landscape §3): a field whose every extension has 0 or ≥ 4 real
  places would be closed under real roots of all polynomials with ≤ 3 real roots but cannot be non-real-closed
  (F(√α) with α positive at exactly one embedding has exactly 2 real places). Counterexamples must use Galois and
  ramification structure of the engine polynomials.
- **Every obstruction found is a real-signature one**, and essential dimension / resolvent degree do not apply to an
  individual number field (essential dimension 0).
- **Gap-free targets are general type; P-dense targets are Fano/CY with a rationality gap** (S76 trade-off): the two
  desirable properties never coexist on the targets the project can reach.
- **Natural maps have full monodromy** (degrees 65, 180, 198, 1680, ≥ 2638 measured), so no P-tame tower has been
  found; only per-K, twisted constructions remain.

---

## 6. Open Questions & Immediate Next Steps

### 6.1 Immediate next steps (as of session 123)

1. **Session 124: checkpoint of main line P8.** Decide the next phase after the negative line census (S123.3):
   Phase C2 continues per member at the ι-symmetric end and at members with extra automorphisms (the plan set at
   S121); the alternative is a new target. Checkpoint criteria: milestones M-P0 (one totally real exotic nonic field
   over ℚ in P), M-P1 (the test object), M-P2 (all over ℚ), M-P3 (r = 9 over P). **M-P0/M-P1 were not reached at
   session 120.**
2. **Audit queue item 17: S104.2** (gonality ≥ 14), run in parallel by a background agent; inputs `deg104.g`,
   `cert104.py`. Then items 18–35 in order.
3. **Continue Phase C2 per member** with the S122.4 frame: a P-line on Q₅_K with a real root of Q₄, or a 4-secant
   P-line of D_K (a P-rational 0-cycle of length ≤ 8 with a real point), would put K in P — the core sits on a
   twisted Fano scheme. The S123 census rules out the linear-space (cubic-type) sub-case; a **hypersurface row of
   degree ≤ 8** would still close all totally real targets, and none was found among D_K, G3_S, fact 5, row G.
4. **Resolve the open ledger gaps that touch the current line:** S94.4's discrepancy correction (M_{n,K}: 3 − d;
   Engine S (p, 1): 5 − p) if a one-step bound is needed; S100.3's generic-group statements in every degree
   (queue item 33); S121.2 is already resolved.
5. **Keep the test object ready:** the r = 9 PSL(2,8) nonic polynomial of `Start here.md` §8 and the two S119.5
   totally real PΓL(2,8) nonic fields at S = 2/3 (polynomials in `runs119.log`), with Z_{2/3} over
   F = ℚ(√169971) certified (`cert122.gp`, `cert122_2.gp`).

### 6.2 Open mathematical questions (frontier-level)

- Are the four open nonic cases over P settled by (RG_{A_9}) and (RG_{PSL(2,8)}) alone (S82.4)? The A_9/S_9 and
  PSL(2,8)/PΓL(2,8) totally real nonics over ℚ remain open (scope (i)).
- Decics over P: all of A_10 r = 2, 6, 10 and S_10 r = 4, 8 are open. Degree 10 is exactly where the canonical-class
  census fails (V_5, Y_K, V_C, Engine S (6, 1)), and where every line of V_4 is Laurent (S93.2) — the first degree
  not reachable by the T1 chain.
- (T) at ℓ = 11 (and ℓ = 13, from S107.2's PGL(2,11) degree 12, PSL(2,13) degree 14): is X_0(4ℓ) → X_0(4) absorbed?
  Equivalently, is J(P) = ℙ¹(P) for the common j-image of X_0(11), X_ns^+(11), X_{S4}(11), X_s^+(11)? The X_0(2)-conic
  datum is undecided (S106).
- Is there a P-line on Q₅_K with a real root of Q₄ (S122.4)? Does any closing row have a cubic in its Tschirnhaus
  ideal plus one equation of degree ≤ 8 (S123.2)? Both would close all totally real targets.
- Is there a **P-tame map** on a variety dominating M_{n,K} (Landscape §4 path 1)? Equivalent structural question:
  can Moret-Bailly's point fields be controlled beyond their generic-projection monodromy?
- Does the **Taylor-type statement** hold: is a point of M_{n,K} reachable over a field L ⊂ P that is totally real
  over σ0 and P-tame? The S = {∞} case of Taylor's question (ℚ^{tr} ∩ ℚ^{solv} PRC) implies the goal but is open.
- **Trinomial closure (MO):** is M = ℝ ∩ ℚ̄? The first unsettled cases are S_5 quintics with 3 or 5 real roots; the
  d = 8 variant suffices for the geometric-constructions motivation. Companion question: is 2cos(2π/23) in the
  trinomial-plus-degree-≤ 8 closure? (Session 110 reduces it to a point on Z_{K,m}, genus ≈ 10¹⁷, and shows
  x⁶ + 49x − 49 carries ℚ(2cos 2π/7), killing Hölder's rigidity argument.)
- **Disproof shape:** a real field F ⊂ ℝ_alg closed under the operations, not real closed, whose proper totally real
  extensions have simple quotients with no subgroup of index ≤ 8. By Route 5, a disproof must exhibit a curve of
  genus ≥ 6 with P-gonality ≥ 9 and non-dense P-points; no soft invariant can do it.

### 6.3 Open questions addressed to Arya (`Start here.md` §7, with answers noted)

- *(Answered Dec 10, after session 120: **no**.)* Can the toolkit draw the graph of y = A(x)/B(x), A and B quartics
  with P-coefficients, four real roots each, interlaced (the plane quintic y·B(x) = A(x))? No constructor builds the
  zero set of y·B(x) − A(x) or divides graphs; only axis-aligned affine maps plus integer-degree rotation; degree 1/1
  is the limit. The S120.2 route is closed; the weaker form (a drawable curve plus a pencil restricting to φ) stays a
  computation (Phase C1).
- *(Dec 9, after session 116; information only.)* The line now targets totally real PSL(2,8)/PΓL(2,8) nonics; if Arya
  would rather it target A_9/S_9 or return to (T)_11, say so.
- *(Answered Dec 9, after session 115.)* Which numbers depend on genus one? S115.7: none — Phase B′ suspended.
- *(Answered Dec 6, after session 105.)* Attack the open problems directly: the five directions of research plan §4b
  replace options A–D.
- *(Answered Dec 7, after session 111.)* One hard problem over many sessions; main line G1 chosen.
- *(Answered Dec 6, Direction 1(c).)* The first-kind elliptic logarithm is P-constructible; its inverse is open,
  reachable only at dyadic multiples and sums. So the toolkit does not divide by 11 directly.
- *(Dec 6, after session 110; optional.)* A second, shorter MO question: **is 2cos(2π/23) in the smallest subfield of
  ℝ closed under real roots of trinomials and of polynomials of degree ≤ 8?** Would Arya post it?
- **MathOverflow thread on the trinomial closure: any replies?** (Posted Nov 30; the fetch tool cannot reach MO.)
- *(Answered Dec 6, after session 102.)* Fact 7 comes from crossing two `sine` curves; every crossing θ is read out on
  its own, so each real root in [−1, 1] is covered whatever the other roots are. Roots outside [−1, 1] are **not**
  covered: the hyperbolic readout needs y = cosh(pφ), an affine catenary, which no constructor gives. So a = 0 is
  covered by numbers, a ≠ 0 is not, and **S43.1′ stands** (no change for r ≥ 5).
- **A git repo with push access for `scripts/`?** (Would free most of the 2 MB knowledge budget, 1.6 MB used.)
- *(Dec 5.)* The parallel thread calls 9 the current rational degree bound, but the project's table has totally real
  rational nonics open. Does a closure for them exist, and what does it use? (Plan §6.)
- *(Dec 5, optional, S100.5(C).)* Would Arya add the PRC equivalence to the MO post (or post it separately)? A field
  F ⊂ ℝ_alg containing ℚ and closed under real roots of x^n + ax + b: is F real closed? Equivalently (S91.2, S98.3): is
  F PRC? Experts on PRC and ample fields may know whether one special family suffices.
- *(Answered Dec 5.)* Offsets of any curve with P parameters are drawable, so genus-1 curves are drawable (e.g.
  offsets of ellipses). Still open, project side: whether some ellipse offset, with a toolkit pencil cutting it,
  realises a (2,2,2,3) PSL(2,8) member E ∩ {g = t} (S99.2).
- *(Answered Dec 1.)* No toolkit curve family has unboundedly many P-parameters with linear degree growth, and no
  curve-combining operation exists; Route 2 closed. General P-linear maps are reachable from axis scalings and 45°
  rotations (`scripts/shear91.py`).

### 6.4 Where to read more (authoritative follow-ups)

- Per-session proofs and context: `claude/Condensed summary - plan and progress.md` Sections 0–8 (sessions from 111
  on in full until archived), and `claude/Sessions <a>-<b> results (frozen).md` (25–110; 49–50 retracted by S51.1).
- Notation, key facts, workspace setup and **numerical pitfalls** (read before trusting any numerical result):
  `claude/Workspace and pitfalls.md`.
- Running state of the current line: `claude/Main line P8 - totally real PSL(2,8) (working notes).md` §5 State (read
  first in every session of the line). Closed previous line: `claude/Main line G1 - genus one (working notes).md`.
- Method lessons (one paragraph per session from 41 on): summary Section 5. Dropped list: summary Section 6. Scripts
  with command lines and runtimes: summary Section 7.
- Original plan: `Research plan trinomial generators over the real solvable closure (SR).md`. Current plan:
  `claude/Research plan - weakest sufficient statement.md` (written Dec 1, revised Dec 5; §4b holds the five
  directions; §7 assesses the parallel-thread notes).
- Setup for scripts: `pip install cypari mpmath sympy numpy scipy`; `apt-get install singular msolve pari-gp
  pari-galdata macaulay2`; GAP via `passagemath-gap`. Workspace: 2 cores, 2-minute foreground commands; run long jobs
  in the background with `python3 -u` and a log file.

