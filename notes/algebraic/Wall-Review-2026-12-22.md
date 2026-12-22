# Wall-Review (2026-12-22): were the sessions since the last review on track, and what changes?

2026-12-22, Claude Code. Jason asked: "Have the latest sessions been on the right track? Do we need to reorient at all?"
This review covers the work after `Wall-Review-2026-12-19.md`: the offset line (Wall-Offset-Certificate through
Wall-Odd-Towers-General) and the R5 line (Wall-Loop3, Wall-Tschirnhaus-Stable through Wall-Engine-S-Conductor and
Wall-Entry-Steps). Sources: PLAN-wall §§0, 3–4 and its log, `ledger/LOG/2026-12.md` from 2026-12-19 to 2026-12-22, CLAIMS,
and the notes named below. **No new mathematics and no computation.** Nothing here changes the status of the wall.

---

## 1. Verdict

**Discipline held, direction drifted in two places.** Every session ran the relevance gate, pre-registered a failure, saved
its scripts and tagged its claims. No session reopened a degree front, ran a census or framed one instance as progress.
But two lines drifted in ways the current rules do not catch, and the rate of unaudited building has risen sharply. A
partial reorientation is needed (§4), not a restart.

## 2. The two lines

### 2.1 R5 line: an engine census of one-step exclusions (drift)

R5's assigned question (`Wall-Review-2026-12-19.md` §3) was: **find a measure that strictly decreases around the W3 loop**,
or a step whose auxiliary field is already known to lie in the field. The four R5 sessions of 2026-12-22 were:

| Session | Statement | Exception left | Breaks at |
| --- | --- | --- | --- |
| Tschirnhaus-Stable | no low-degree pencil on $V_{D-m-1}$ ($m=2,3$) over $\mathfrak S_D$-fields | non-canonical $A_D$-stable surfaces | (c′) |
| Tschirnhaus-Adjoint | same, $S_D$-stable surfaces under $(\star)$ | chiral / discriminant-contact surfaces | (c″) |
| Chebyshev-Moment | same for the Chebyshev engine (Thm Ch) | the Engine S model is non-normal | (ES-c) |
| Engine-S-Conductor | same for Engine S (Thm Ch$_S$) | $A_n$-stable surfaces | (ES-s) |

Each result is a **one-step** exclusion: one engine, one step, curves on that engine's Tschirnhaus variety. Each note's own
"not covered" list says *towers*. PLAN-wall §0.2 already records that W1 settles single steps and that the live question
is towers. So:
- Even closing (c″) and (ES-s) completely would leave every wall-map node where it is. A complete one-step no-go for every
  engine is still W1, sharpened.
- "The next engine" has taken the place of "the next degree". Each session met the letter of §0.1 (a strictly smaller break
  point), because the break point was an exceptional set of a one-step obstruction, and those can always be shrunk.
- No measure on the loop was tested in these four sessions.
- What has standing value: the S94.4 repair (S118.4 gap) for $M_{n,K}$ and Engine S, and Remark R (the TS engines never
  reach totally real targets). Both are corrections of earlier claims, not progress on R5.

**Exception: Wall-Entry-Steps Theorem C** is about *every* tower. The step at which the Galois closure $N$ of $f$ enters has a
carrying constituent of degree $m\ge n$. If $m=n$ ($n\ne6$) it adjoins a root of $f$. If it adjoins no root, then
$m\ge2n$ ($n\ge7$, $n\ne8$) and the constituent group is non-generic. That is the kind of statement R5 needs.

### 2.2 Offset line: back at (B-ar) (milder drift)

The offset line is a genuine route: square certificates for all totally real $S_n$ inputs give $P=\mathbb R_{\rm alg}$
(Wall-Offset-Ampleness Thm A, (MS-Sym/Q)). Its sessions since Elliptic Shifts:
- **Method no-gos around one point** (3 sessions): Governing Field (density methods), Helper Nodes (families need a nodal
  stratum of heuristically negative dimension), Helper Gonality (low-weight generators). Each is a decided statement. Together
  they map the obstacle; none attacks it.
- **Positive reductions** (2 sessions): Odd Narrow and Odd Towers General. Under odd $h^+(K)$ the open step becomes (HJ):
  enough points on $C^+_{s^2}:v^2=\prod_j(x+s_j^2)$, genus $\lfloor(n-1)/2\rfloor$, over one-step odd-tower fields, with $s$ and
  the fields moving together.
- **(HJ) has the shape of (B-ar):** points on fixed-genus curves, unbounded in number, over fields inside the field that grow
  without bound. It is also of the same kind as "$\mathbb Q^{\rm solv}$ is ample", which Ampleness Ladder advised not to
  attack directly. This is a **convergence**, not a reformulation: the offset line arrived independently at the main
  arithmetic break point. That is informative (the offset line has no shortcut past (B-ar)). It also means more method
  no-gos at (HJ) are mapping, not attacking.
- **The one lead pointing somewhere new: Prop. E.** A conjugate quadratic pair of shifts is honest at $s$ iff $s$ comes from
  $E_t(K)$, an elliptic curve over $\mathbb Q$. Genus one is the only genus where solvable-point and rank-growth results
  exist. Limits already proved: a *fixed* shift set of size $m\ge3$ is honest at only finitely many $s$ (Lemma F, genus
  $1+2^{m-1}(m-2)$), so the quadratic layer gives two forms per fixed pair. Any use of it for $n-3$ forms must choose the
  shifts *after* $s$.

## 3. Process

1. **The §0.1 criterion is being gamed.** "Strictly smaller break point" is satisfied by trimming the exceptional set of an
   obstruction whose complete proof would not move the wall. §4 R-a adds a clause.
2. **Building outruns auditing.** About ten research sessions landed on 2026-12-22. CLAIMS has 106 lines tagged `[proof-review]` and
   9 `[proof-audited]`. Recent corrections: the Sha status changed twice in one day; Helper Gonality's "=" became "≤" after a
   failed check; Chain Check found F1. Results are being stacked on unaudited results again, the failure the 2026-12-19
   review named ("unaudited building").
3. **Two recommendations of the 2026-12-19 review were never carried out:** R3 (one consolidated write-up of the
   unconditional results, every proof audited) and R4 (the constructive attack on (B-ord), budget two sessions).

## 4. Reorientation

**R-a. Gate clause (AGENTS §5.7, PLAN-wall §0.1).** A smaller break point counts as a session result only if a complete
proof at that point would settle a node of the wall map, or a uniform statement about towers. Trimming the exceptional set
of a one-step (single-engine, single-step) no-go does not count. Per-engine one-step exclusions are allowed only as an
explicitly labelled repair of an existing claim (such as S94.4).

**R-b. R5: pause the engine census; restart from Entry-Steps Theorem C.** Open (c″) and (ES-s) stay recorded and are not
the next session. The R5 question is a measure on towers. Suggested first attempt (write first):
- Candidate measure: for a target $f$ with group $\supseteq A_n$ and no root in the current field, the degree $m$ of the
  entry-step constituent, and its non-generic group $H$ (with an $A_n$ quotient, not $\supseteq A_m$).
- Question: does a root-free entry (degree $\ge2n$, non-generic group) produce a new target of degree $\ge2n$ that again has
  no root in the base, so that the loop of §3 of the 2026-12-19 review gets a monotone invariant? Or can a root-free entry
  be followed by a *direct* entry for the original $f$ at lower cost?
- Pre-registered failure: imprimitive entries of degree between $2n$ and $2^{n-2}$, the open case of Entry-Steps Remark 3.4
  (question (DE); primitive disjoint entries are already $\ge2^{n-2}$). Such an entry is cheap enough that the degree bound
  may give no leverage on the next turn.
- Entry-Steps §5 Next 3 ((R5-dir): does Loop3 Theorem F$_\mathfrak S$ hold for direct entries over any base?) is a short
  first item, since it is about all towers.

**R-c. Offset line: one session on the quadratic layer, then decide.**
- Record in PLAN-wall that (HJ) has the shape of (B-ar).
- The single session: can shifts chosen **after** $s$, from quadratic layers $\mathbb Q(\sqrt q)$ with $q$ varying, make
  $\ge n-3$ forms honest at one generator? First check overlap with Audit-Reciprocal-Lift-4 Prop. A (degree-$k$ points on
  $C_D$) and Joint Families, which may already cover it.
- Pre-registered outcomes: (i) a bounded number of forms per generator, proved: stop the offset line at (HJ) and record the
  scope; (ii) a mechanism giving an unbounded number: continue with rank growth for $E_t$ over $K$ (Odd Towers §3 remark).
- No further method no-gos at (HJ) (density, family, gonality variants) unless they settle (HJ) itself.

**R-d. Audit before more building.** Before a line continues, the results it rests on get an independent audit. For R-b:
Entry-Steps Theorems A and C and Prop. 3.2. For R-c: Odd Towers General Theorem C′ and Prop. E, and the non-Lean parts of
Elliptic Shifts Theorem 1. Then do R3 of the 2026-12-19 review.

**R-e. Try R4 once**, with its two-session budget and pre-registered stop as written in the 2026-12-19 review §3. It is the
only constructive attack the reviews recommended that nobody has tried.

**R-f. Cadence.** Fewer sessions, each followed by an audit of its main claim, in preference to many unaudited sessions per day.

**Suggested order:** R-d (audit Entry-Steps A/C) → R-b → R-c → R-e, with R3 when a line stops.

## 5. Not checked

- The classification in §2 is from the notes' own gate sections, scope lines and "not covered" lists; I did not re-derive
  any theorem.
- The claim that (HJ) "has the shape of (B-ar)" is a comparison of problem types, not an equivalence. No reduction in either
  direction is proved.
- The candidate measure in R-b is a suggestion. Whether it is monotone is exactly the open question.
