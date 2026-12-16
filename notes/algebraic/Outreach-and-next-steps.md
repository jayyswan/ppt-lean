# Outreach and next steps (2026-12-15)

Strategy note written after the class-condition ideation (`Class-conditions-kummer.md`). It covers two
questions: is the wall pinned down well enough to state as a conjecture and attack on its own, and how
to get outside help. Status figures were read on 2026-12-15 through the Stack Exchange API and `gh`.

## 1. Is the wall identified?

Yes, but in its general form a conjecture about it would only restate the problem. It would not be an
independent target.

- **General form.** For any $F \subset \mathbb{R}_{\mathrm{alg}}$ closed under real roots of
  $x^n + ax + b$: $F$ is real closed $\iff$ $F$ is PRC (`S98.3`, audited `S121.5`). So
  "$P = \mathbb{R}_{\mathrm{alg}}$" is the same statement as "$P$ is PRC". This is a known hard kind of
  problem in field arithmetic. Taylor's question about $\mathbb{Q}^{\mathrm{tr}} \cap \mathbb{Q}^{\mathrm{solv}}$
  is a strictly stronger relative of it.
- **Two meta-results limit what can work.**
  - No soft invariant can disprove it: local, archimedean, height, cohomological, real-root-count and
    composition-factor invariants are all void (`S98.1`–`S98.2`).
  - No uniform or bounded construction can prove it. The decisive curves have gonality $\ge 630$ for
    quintics over $M$ and $\ge 56{,}307$ for nonics in $M_8$, and the map obstruction requires
    $24217 \mid N(N-1)$ (`decisive-curves.md`, `LeadB-M8-benchmark.md`).
- **The recent sessions fit that prediction.** Lead A (sparse auxiliaries), Lead B ($M_8$ benchmark),
  Lead C (smooth cubic), the twisted-cubic locus, the Eckardt divisor and the class conditions each ended
  the same way: a point is needed on a curve that has no source of points. All of them looked for a
  clever auxiliary variety with dense points, which the meta-results predict will fail.

**Consequence.** More ideation of that shape has low value. Useful work either targets the *smallest
concrete instances*, or uses an idea the meta-results do not rule out:
- positive side: constructions that are unbounded or chosen per field;
- negative side: an invariant that is not soft.

### Smallest concrete instances

- **For $M$ (MO 518307): the Humbert class question.** Take a totally real $S_5$ quintic field
  $K = M(\theta)$ and an admissible class $u$ that is not a square. Is there an $s \in M$, in an interval
  of fixed sign, with $u(s - \theta) \in M^\times K^{\times 2}$?
  - Curves of genus $\le 5$ otherwise have dense $M$-points (`real-points.md` Thm A, `[proof-review]`).
    So this is the first place $M$ can fail, and a single counterexample answers MO 518307 negatively.
  - `Class-conditions-kummer.md` reduced it to two-cover descent on $w^2 = \pm f(x)$ and handled square
    classes. That handling is conditional on the quintic theorem and was checked numerically. The open
    piece is the non-square class.
  - The realistic direction is the positive one: find an $M$-point. Proving that none exists would need
    an invariant that is not soft.
  - **Prerequisite:** the audit of `real-points.md` §§2–4, still queued.
- **For $P$:** a $\mathbb{Q}$-point on $V_A = \{p_1 = p_3 = p_5 = 0\}$ for $q_3$. Colliot-Thélène's
  conjecture already gives one conditionally.

## 2. Outside channels: status on 2026-12-15

| Channel | Status |
| --- | --- |
| [MO 518307](https://mathoverflow.net/questions/518307) (posted 2026-11-29) | Score +6, 269 views, 0 answers, 0 comments, no activity after the first day. **Out of date:** it lists the 3-real-root quintic as open (now settled, `[proof-review]`) and does not mention the real-closed $\iff$ PRC equivalence. Tags: nt.number-theory, polynomials, galois-theory, real-algebraic-geometry. |
| [MO 214693](https://mathoverflow.net/questions/214693) (posted 2015-08-13) | Score +13, 401 views, **0 answers**. It asks: "Let $L$ be the splitting field over $\mathbb{Q}$ of all trinomials $AX^n + BX^m + C$. Is $L$ algebraically closed?" **We have a negative answer** (§3.1). Also an open entry on lefttosolve: <https://lefttosolve.com/p/mo-214693>, where a proof could be contributed after the audit. |
| lefttosolve proposal [#229309](https://github.com/lefttosolve2/open-math-agents/pull/229309) (and the Taylor proposal #229150) | Unlabelled and untallied, stuck behind the backlog: 552 of 636 open proposals are untallied because `proposal_vote.py` times out. Your fix, [#257775](https://github.com/lefttosolve2/open-math-agents/pull/257775), passes all CI and has had no review. The maintainers merge infrastructure PRs daily. |

## 3. Plan for outside attention, in order

### 3.1 Answer MO 214693 (highest leverage)

Source: `notes/imports/codex-2026-12/workspaces/2026-12-11_co/outputs/trinomial-ramification.md`, plus
`.../2026-12-12_cont/outputs/trinomial-rounds.md` and `check.py`. Ledger alias **MO-214693** in
`ledger/CLAIMS.md`, tagged `[proof-review][exact]` and **never independently audited**.

- **Local theorem.** For odd $p$ and finite $K/\mathbb{Q}_p$, wild inertia in the splitting field of any
  trinomial $AX^n + BX^r + C$ has derived length $\le 6$ ($\le 4$ if $\gcd(n, r) = 1$).
- **Witness.** Let $\alpha$ be the real root of $X^{27} + 2X^9 - 1$ and $\beta = (1 + \alpha)^{1/3}$, of
  degree 81. Then $\beta \notin T$, the field generated by all complex roots of all rational trinomials.
  So $T \ne \overline{\mathbb{Q}}$, and each fixed number of rounds gives a proper subfield.

Why it comes first:
- an answer to an 11-year-old question with +13 votes gets read;
- it earns the reputation needed for a bounty on 518307 (a bounty needs 75 reputation);
- it can end by pointing to 518307 as the open real-roots tower version.

Before posting:
1. Run an independent adversarial audit of the local theorem.
2. Recompute exactly that the wild inertia at 3 of $\beta$'s Galois closure exceeds the bound, using
   Wolfram or PARI.
3. You write the answer in your own words. MathOverflow does not allow AI-generated posts (check the
   current rule on meta), so the answer must be one you have checked and can defend. Agents provide
   the audit, the computations and a draft to rewrite.

A wrong answer would cost more than no answer, so steps 1 and 2 are not optional.

### 3.2 Revise MO 518307

A substantial edit bumps the question to the front page. Add:
- the 3-real-root case is settled (`real-points.md` §2, secant trick on the twisted Bring curve), so the
  first open case is a **totally real $S_5$ quintic**;
- the **real-closed $\iff$ PRC equivalence** for fields closed under real trinomial roots. It turns the
  question into one about field arithmetic that model theorists recognise; add the `model-theory` tag;
- the sharp first case, the Humbert class question of §1, once the `real-points.md` audit passes;
- a pointer to the 214693 answer.

Then add a bounty once there is enough reputation.

### 3.3 One narrow spin-off question (new, not elsewhere in the ledger)

*Triaged 2026-12-16 (`Triage-Fi-PAC.md`): same wall. $F(i)$ PAC gives only conjugate pairs. Turning
them into points on a genus-$g$ curve costs `(MS-2)` in degree about $g+1$. The
$\mathbb{Z}/2 * \hat{\mathbb{Z}}$ remark below is wrong, because PRC is not a property of the Galois
group. What remains is the trinomial-free question (Q-a) of that note, to ask experts.*

> **Question.** Let $F \subset \mathbb{R}$ be closed under real roots of $x^n + ax + b$, and suppose
> $F(i)$ is PAC. Must $F$ be real closed?

- **If yes, then $M = \mathbb{R}_{\mathrm{alg}}$ follows from the conjecture that $\mathbb{Q}^{\mathrm{solv}}$
  is PAC** (Fried–Jarden Problem 10.16(a), long open; see Bary-Soroker–Fehm, arXiv:1106.1310). Proof
  sketch:
  - $\mathbb{Q}^{\mathrm{solv}} = L(i)$, since real and imaginary parts of solvable numbers are solvable;
  - $M(i)$ is algebraic over $L(i)$;
  - algebraic extensions of PAC fields are PAC (Field Arithmetic Cor. 11.2.5);
  - so $\mathbb{Q}^{\mathrm{solv}}$ PAC $\Rightarrow$ $M(i)$ PAC $\Rightarrow$ (by the question) $M$ real closed.
- This would put our problem *below* a famous conjecture. At present we only know the reverse direction:
  "$L$ is PRC" implies "$\mathbb{Q}^{\mathrm{solv}}$ is PAC" (Prestel; see the (SR) research plan in
  `notes/imports/RealAlgebraicsProject/`).
- **Caveat.** An $F(i)$-point on a curve gives an $F$-rational conjugate *pair*. That is the same
  pairs-to-points gap as the Humbert case. So the answer may be "no" or "unknown", and the question may
  be equivalent to the wall. A field-arithmetic expert could still settle it quickly. A counterexample
  (such an $F$ that is not real closed) would show exactly what trinomials must contribute beyond PAC.
- First, a literature check: is "$K(i)$ PAC + $K$ has a unique ordering $\Rightarrow$ $K$ PRC" known to
  be true or false? Unique ordering alone is not enough for "PRC $\Rightarrow$ real closed": fixed fields
  of $\langle\tau, \sigma\rangle$ with group $\mathbb{Z}/2 * \hat{\mathbb{Z}}$ appear to be counterexamples.
  That is a recollection, not checked.

### 3.4 Preprint, Lean Zulip, direct emails

- **arXiv preprint** bundling the solid results:
  - the 214693 answer (the headline);
  - quintics with 1 or 3 real roots over $M$;
  - real closed $\iff$ PRC for trinomial-closed fields;
  - the $n \ge 2m$ obstruction;
  - the open problem with its sharp first case.

  It gives experts something to cite. A first-time submitter in math.NT may need an endorser; an expert
  contact could help.
- **Lean Zulip post.** "PowerPoint can construct every real algebraic number of degree $\le 8$ and every
  real solvable number, Lean-verified" is a good hook that reaches number theorists. Mention the open
  question. This is a write-up of existing Lean results, not new formalization.
- **Short emails** with a two-page PDF, to the closest literature:
  - resolvent degree: Gómez-Gonzáles–Sutherland–Wolfson (arXiv:2510.10272) on solvable points on
    intersections of hypersurfaces, very close to our Bring–Jerrard-over-$L$ arguments; Farb–Wolfson;
  - field arithmetic: Bary-Soroker–Fehm (the ample-fields open-problems survey);
  - two-cover descent: Hast (arXiv:2009.10313), for the Humbert instance.

Agents draft everything. Jason sends.

### 3.5 lefttosolve

One polite comment on #257775, addressed to the maintainer who is actively merging infrastructure PRs.
Fixing the tally unblocks every queued proposal, including ours. No further effort beyond that.

## 4. Agent budget (Astra / Opus): one checkable task per session

Ideation sessions are paused: the meta-results predict they fail, and six in a row did. Each session
gets one task with a clear pass/fail result.

1. **Audit of the MO-214693 proof.** Fresh context, adversarial; Wolfram or PARI for the $\beta$ inertia
   computation. Gate for §3.1.
2. **Audit of `real-points.md` §§2–4** (genus 2–5 density over $M$, the Humbert exception). Already
   queued. Gate for the Humbert parts of §3.2.
3. ~~**The $F(i)$-PAC question (§3.3)**~~ *Done 2026-12-16 (`Triage-Fi-PAC.md`): the literature
   does not settle it, and it is the same wall.* Original item: a literature search first, then a
   proof attempt. If the
   literature settles it, that is itself worth citing or posting.
4. **The Humbert class question as a finite computation.** *Done 2026-12-16
   (`Humbert-class-search.md`): no hits. The premise below fails, because bounded-degree misses are
   expected for any genus-5 curve.*
   - Set-up: for $x^5 - 5x^3 + x^2 + 3x - 1$ and a non-square class $u$, search small solvable number
     fields $F \subset L$ (quadratic, cubic, radical) for $s$ with
     $u(s - \theta) \in F^\times (FK)^{\times 2}$. Whether a given $s$ works is decidable in PARI.
   - A hit would be the first positive evidence in the hard case. Systematic misses would justify a
     focused MO question.

**Option for $P$ only (parked 2026-12-01; triaged 2026-12-16, negative, see
`Triage-arc-length-division.md`).** Arc length is $P$'s one non-algebraic
tool. Dividing a period of a non-CM elliptic curve or Jacobian gives fields with groups such as
$\mathrm{GL}_2(\mathbb{F}_\ell) \supseteq \mathrm{PSL}_2(\ell)$, nonsolvable in every degree. The
"arc-length elliptic division" line was parked, and `Jacobi.lean` records why first-kind integrals
resist (Serret curves are not available). A triage would ask whether any $P$-drawable curve has an
arc-length differential that is holomorphic on a non-CM curve. This does not help MO 518307.

## 5. Decisions for Jason

- Start the MO-214693 audit (§4.1)?
- Draft the revised 518307 text, the spin-off question and the 214693 answer?
- Comment on lefttosolve #257775?
- ~~Unpark the arc-length division triage?~~ Done 2026-12-16: negative, stays parked
  (`Triage-arc-length-division.md`).
