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
  without bound. This is a **convergence**, not a reformulation: the offset line arrived independently at the main
  arithmetic break point, so it has no shortcut past (B-ar), and more method no-gos at (HJ) are mapping, not attacking.
  *(Corrected in §6: the first version also called (HJ) "of the same kind as $\mathbb Q^{\rm solv}$ ample". That was loose.
  $C^+_{s^2}$ is hyperelliptic over $\mathbb Q$, so it has plenty of $\mathbb Q^{\rm solv}$-points; the difficulty in (HJ) is
  the restriction to one-step odd-tower fields, imposed by Odd Narrow to keep $h^+$ odd.)*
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

**Suggested order:** R-d (audit Entry-Steps A/C) → R-b → R-c → R-e, with R3 when a line stops. *(Superseded by §6.)*

## 5. Not checked

- The classification in §2 is from the notes' own gate sections, scope lines and "not covered" lists; I did not re-derive
  any theorem.
- The claim that (HJ) "has the shape of (B-ar)" is a comparison of problem types, not an equivalence. No reduction in either
  direction is proved.
- The candidate measure in R-b is a suggestion. Whether it is monotone is exactly the open question.

---

## 6. Addendum (same day): one program, square certificates

Jason asked why the sessions treated Ampleness Ladder's "do not attack $\mathbb Q^{\rm solv}$ ampleness" as a rule. He then left
the choice of direction to this review: "Whichever you think will be more effective in getting us to our goal. If you think
that attacking square certificates is more effective and should take all of our effort, I am fine with that too."

### 6.1 The Ampleness Ladder assessment, re-read

Its §3 gave three reasons. (1) "Famous open problem": not a reason under this project's goal; the wall is one too. (2) "No
foothold": every known point-producing mechanism (local conditions, low-gonality fibres, special points, finite formula lists)
is blocked on $C_f$. This is real but scoped to those mechanisms. (3) "Overshoots": full ampleness (A2) is order-free and about
all varieties. This one is sound, **for (A2) only**. Its positive recommendation, to prefer (CV) because density machinery has
the right shape, lost its premise one day later: Governing Field Theorem GF shows density methods succeed only on families
where the character vanishes identically. Nobody re-opened the assessment, and PLAN-wall §4 had copied it as an instruction
("Do not attack …") while the PLAN entry itself said "assessment, for Jason's decision". So it acted as a rule it never was.

**What stands now.**
- Full ampleness (A2) stays not recommended, by reason (3) alone.
- (A4), solvable points on the certificate curves, is **not** a separate target and is not excluded. By Entry-Steps Theorem A
  with $F=\mathbb Q(z)$ and $E=\mathbb Q^{\rm solv}$ (so $N\not\subseteq\hat E$): if $\alpha-z\in\mathbb Q^{\rm solv}(\alpha)^{\times2}$,
  then $\alpha-z\in c\,\Lambda\,F(\alpha)^{\times2}$ with $c\in F$. So (A4) is exactly the base-field (projective) certificate
  problem with solvable residue fields, a special case of the inductive problem, whose residue fields may be any fields that
  IH$(<n)$ puts in $P$. Solvable-point mechanisms are welcome inside the program below.

### 6.2 Decision: all wall effort on square certificates

**Reasons.**
1. It is the wall in its most explicit form. Over $P$, enough points on $C_f$ (or $S_f$) for all totally real $S_D$-polynomials
   is **equivalent** to the wall (Certificate Theorem P, Ampleness Ladder §1.2), and one family of explicit curves is the object.
2. The drawing side is done and audited: Nearby Poles Theorem 1 ($n-3$ positive definite square forms suffice) passed an
   independent audit, and the chain ES → Nearby Poles → `Pptc/Defs.lean` drawing passed an end-to-end check.
3. Entry-Steps Cor. 4.1 splits the remaining freedom into exactly two arenas (below). Each is a uniform, positive question.
4. What R5 has that matters (root-free entry steps, Entry-Steps Theorem C) is Arena E below. The loop-measure question itself has
   produced one-step exclusions but no candidate measure; it is set aside, not declared dead.

**Arena B: base-field points, generator moving.** Projective witnesses over the shift field, with the generator $s$ of $K$ moving
and the shift fields drawn from the fields IH$(<n)$ puts in $P$ (solvable fields, totally real $S_k$-fields with $k<n$, their
composita). Known limits: finitely many per fixed generator in low degree (Frey; Audit-Reciprocal-Lift-4 Prop. B); no rational
or genus-one families (Joint Families); no density method (Governing Field). Not limited: residue degrees beyond Frey's range,
and sporadic points with $s$ and the field moving together. Live leads: the quadratic layer (Odd Towers Prop. E; R-c) and
solvable-point mechanisms in genus one (Çiperiani–Wiles is the only unconditional one known).

**Arena E: entangled auxiliary fields.** Fields $E\subseteq P$ whose closure contains $N$. By Entry-Steps Theorem C every
construction of such a field has a root-free entry step of degree $\ge2n$ with non-generic monodromy (break point (NE)).
Example 2.3's $J_t$ makes every generic shift honest but is as hard as the target. The positive question: can an engine equation
(trinomial, Chebyshev, Engine S, offset intersection) over a $P$-base, with non-generic group, realise **some** entangled witness
field cheaply? First test: Entry-Steps §5 Next 1 (non-generic loci with an $A_n$ quotient, per engine family).

**Session rules for the program.**
- Each session names a positive mechanism that would produce points or forms, writes the attempt first, and pre-registers how it
  could fail.
- A method no-go counts only if it settles a mechanism that was proposed as a route. Mapping no-gos around a break point do not.
- The main claim of each session is audited before the next session builds on it (R-d, R-f).
- Not scheduled: R5 per-engine exclusions, R5 loop measures, R4 ((B-ord) is a methods node), full ampleness (A2).

**Order.** R-d audit (Entry-Steps Theorems A and C, Prop. 3.2; Odd Towers General Theorem C′ and Prop. E) → Arena B, R-c
(quadratic layer, one session, then stop or continue) → Arena E, Entry-Steps Next 1 → alternate between the two arenas by
which has a named positive mechanism.

