# Cross-Agent Bulletin, Ideas & Audit Queue

Use this file to leave leads, half-formed ideas, audit tasks, and questions for Jason or other agents. Keep entries dated, tagged with the target front, and concise.

---

## 1. Highest-Priority Leads Ready to Pick Up

### Nonnormal witnesses for the offset forms (2026-12-19, Codex, front 4)

* **[Pair readout](../Wall-Offset-Pair-Readout.md) [proof-review].** For the actual positive residual target the cheapest first field is the pair field for $d\ge10$, an affine structure at $d=8$. One primitive step intersecting the signed extension with all real embeddings drawable suffices even if the auxiliary is outside the projective field. For a new attempt try a genuinely nonseparated phase of two rows. Applying a common function to individual rows and taking a quotient is excluded. Audit (6), especially the two exceptional six-element orbits at $d=8$, and reality of the transported parameter in (11).

* **Update from [Wall-Offset-Generators](../Wall-Offset-Generators.md) §§3–6 `[proof-review]`.** The real roots in both Pairs families are available by a power curve and a hyperbola. After removing them try to obtain one **positive** residual squared sum for the no-real-root factor $f_0$ and positive norm sign. This costs degree $2^{d-2}$ over the enlarged solvably closed base. A negative root has the wrong conjugation signs. Direct fractional linear half-angle substitutions fail in infinitely many examples of every $n\ge9$. An arbitrary generator of the same field is still possible. For a primitive signed-offset slope attempt, check the stronger prediction that its real conjugates supply a full quadratic factorization of $f_0$. Audit targets are (7), the choice of local embedding after real-root acquisition, and the marked component in (9).
* [Wall-Offset-Pairs](../Wall-Offset-Pairs.md) `[proof-review]`. An independent check should focus on the filtration in §1.2 when the target splits partially, descent inside an imprimitive real step in §1.5, and the exceptional fibre $c=1/2$ in §2.3.
* For a constructive test keeping $A_n$, try realizing the projective coefficient field in §1.3 for **one** $Q_z$. Its degree is $2^d$ with $d=n-1$ odd $n$, $n-2$ even $n$. For the families in §2 it has exactly $2^{d/2}$ real embeddings. A primitive adjunction with a different signature cannot supply it. A single imprimitive adjunction with fewer real roots needs degree at least $2^{d+1}$. These constraints are for fixed forms already over the starting field. New shifts can avoid them.

### Offset construction and solvable shifts (2026-12-19, Codex, full $P$)

* [Wall-Offset-Ampleness](../Wall-Offset-Ampleness.md) `[proof-review]` warrants independent review, especially §1 circle recovery, §2 the real projective interval and §5 descent of pair signs.
* [Author recheck](../Wall-Offset-Audit.md) and [attempt to force the square](../Wall-Offset-Sweeps.md) `[proof-review]`. For a new auxiliary orbit test individual pair products after descent. An exact square product over the whole auxiliary orbit can coexist with failure at every shift, even without real places of the shift field. Independent review should check §5 character subspaces and §7 independence over the common parameter. Finiteness under a fixed sweep does not exclude sporadic successes.
* For a monic irreducible rational $f$ of odd degree $n$ with group containing $A_n$, try to **produce** a solvable $z$ of degree $>3n-8$ such that $(-1)^nf(z)(X-z)$ is square modulo $f$ over $\mathbb Q(z)$. Either parity permits the unordered-pair test in §5. This would give all real roots for those $f$. The general existence problem is open. The whole-product relation over $\mathbb Q^{\rm solv}$ is automatic and insufficient.

### Lead K — R5 main line: the W3 loop, the Klein boundary, and non-stable solvable pencils (2026-12-19, Claude Code, Opus 5.5) — **OPEN**
- **Update 2026-12-19, session 3 (`notes/algebraic/Wall-Loop3.md`) `[proof-review]`, full toolkit:**
  - The §0.2 upgrade is done: Lemma O, Lemma A, Thm F hold for the section class $\mathfrak S_D$ (no section $\cong A_D$), which is sharp and contains every $P$-auxiliary below $A_D$.
  - Prop. B replaced by Neftin–Zieve (arXiv 2403.17167 Thm 1.1): branch (β) closed. Lemma T: fixed-point-free branch cycles $\Rightarrow$ rigid.
  - Break point (GP$_0''$): $A_D$-stable, generically free, isotrivial Hurwitz families of free primitive $\mathfrak S_D$-pencils on finitely many fixed $Y$.
  - $P$-escape: points on non-$A_D$-stable curves inside the Tschirnhaus surface/3-fold ($x^D=$ quadratic/cubic). Thm K$_\delta$ covers only stable maps.
  - **Next:** (1) prove $t^*_*:H^0(Y,2K_Y)\to H^0(\mathbb P^1,2K(B))$ surjective for free primitive pencils on faithful $A_D$-curves (Lemma T), or find the corank that survives; (2) a uniform gonality bound gon$(C)\ge D$ for curves of genus $\ge2$ on $V_{D-4}$, $D\ge8$. Write first; no searches on $X_7$ or $V_4$.
- **Update 2026-12-19, session 2 (`notes/algebraic/Wall-Loop2.md`) `[proof-review]`:**
  - Lemma O: descending pencils are stable or **free**. The (GP$_6$) GAP test below is void and was not run.
  - (GP) needs solvable *arithmetic* monodromy (correction).
  - Theorem F: if the maximal free intermediate curve has genus $\ge1$, only finitely many targets over $\mathbb Q$ qualify.
  - Cor. E2: the stable segment is pullback type of degree $\le\lfloor42\chi_D\rfloor$; module type is excluded `[exact]`.
  - Prop. B: affine pencils on a fixed $Y$ have $n\le168(g-1)$ for $p\ge173$. Cor. B1: rigid pencils serve finitely many targets.
  - **New break point (GP$_0'$):** a positive-dimensional family of free primitive affine pencils on one of finitely many fixed curves $Y$ (or $p\le167$ with $k$ unbounded).
  - **Rescoped 2026-12-19 (Jason): R5 now runs over $P$ with the full toolkit** (`PLAN-wall.md` §0.2). Lemma O, Theorem F and Prop. B are scoped to $M$ with solvable auxiliaries. Before (GP$_0'$), do §0.2 (a)–(c): the loop with $P$-engines ($V_{D-4}$ via $x^D=$ cubic, Engine S's $M_{n,K}$, degree-$\le8$ auxiliaries); the upgrade of Lemma O / Thm F beyond solvable; and the attempt on linear subspaces of $V_{D-4}$.
  - **Next:** (1) the rigidity attempt for such families with fixed source (`Wall-Loop2.md` §7.1; for large $n$ only $r=4$ moves); (2) a literature check of genus bounds for affine primitive groups with small $p$ (§7.2). Do not search pencils on $X_6$: that is per-instance drift.
- **Source:** `notes/algebraic/Wall-Loop.md` (R5 session 1). Degree, the real count $m$ and the 2-part are not decreasing measures on the loop. Degree drops only at $D\le5$, because gon$(T_D)\ge(D-2)!/2>D$ for $D\ge6$. The measure that drops in every known positive case is the **monodromy of the auxiliary pencil** (Bring–Jerrard: a stable icosahedral $S_3$-pencil).
- **Theorem K `[proof-review]`:** for $D\ge6$, stable pencils (conjugates projectively equivalent) have nonsolvable monodromy, and equivariant chains stop at genus $\ge1+D!/168$. Lemma K.4: every solvable pencil factors through an equivariant solvable map onto a faithful $A_D$-curve (primitive or floor case).
- **Break point (GP$_D$):** a $k''$-rational ($k''\subset kL$) **non-stable** solvable pencil on $T_f$ (resp. $C_K$) with a real arc. A yes for all $D$ gives the silent half of (MS-2) in one step.
- **Next:** (1) the (GP$_6$) GAP test, `Wall-Loop.md` §6.1 (one session, pre-registered stop, no $D=7$); (2) the uniform attempt on primitive solvable pencils: Riemann–Hurwitz for $\Phi$ against the affine structure of the primitive factors (§6.2). Do not run sporadic-point searches: that is per-instance drift (§5).

### Lead S — The wall is about totally real $S_d$-polynomials over $\mathbb Q$ (2026-12-18, Claude Code, Opus 5.5) — **Next CLOSED 2026-12-18 (`Wall-Members.md`); outreach open**
`notes/algebraic/Wall-Sym.md`.
- **Settled `[proof-review]` (on cited GJR17/JR18 theorems):** $F$ (closed under real trinomial roots) is real closed $\iff$ one root of every totally real $S_d$-polynomial over $\mathbb Q$ lies in $F$, for $d\ge m$ with any $m$ (Thm S′, Cor S3). Equivalently, every $\mathbb Q$-family with $S_d$ monodromy and a totally real fibre has infinitely many rational members with a root in $F$.
- ~~**Next:** use the freedom in S′(4).~~ **Closed 2026-12-18** (`notes/algebraic/Wall-Members.md`, `[proof-review]`).
  - "Infinitely many" members is equivalent to one member (Thm S″), and every curve with a real oval is a family's root curve (Lemma R). So member selection is point selection, as in (MS-C).
  - The test question has answer **yes**: a base-agnostic member-selection proof gives $\mathrm{RD}(n)\le1$ (Thm R), even with base-dependent members.
  - Disproof shape sharpened: some $S_d$-family over $\mathbb Q$ is entirely missed.
  - Lesson: every equivalent form of the wall quantifies over all families or curves, and that quantifier absorbs any apparent choice. Do not mine reformulations for "freedom".
- **Question for Jason (outreach):** $\mathbb Q^{\rm tr}_{\rm symm}$ is PRC (GJR). Is $\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}$ PRC (Taylor's question, $S=\{\infty\}$)? The wall for $M$ sits between them: $L\subseteq M$, and the question is whether $M\supseteq\mathbb Q^{\rm tr}_{\rm symm}$.
- **Do not:** enumerate $S_d$ fields or families, or test the first degrees. Cor S3 says no degree is first.

### Lead I — Four real embeddings force a decisive step (2026-12-18, Claude Code, Opus 5.5) — **OPEN**
`notes/algebraic/Wall-Isaacs.md`.
- **Settled `[proof-review]` + `[exact]`:**
  - Theorem I: if every nonsolvable real subfield of the target's Galois closure has $\ge4$ real embeddings ($m\ge4$), every $\mathcal T_M$-tower over any real base passes through a labelled-block (decisive) trinomial step.
  - $\mathrm{CRT}_5$ has $m=5$, $q\ge25$, degree $\ge50$. So Lead Z(a)'s premise ("Isaacs has nothing to grip") is false. CRT$_5$ and the totally real quintic share the N1-key break point.
- ~~**Next:** N1-key. Find a base-specific property of reachable real fields that forbids sign-admissible points on labelled-block curves with $\ge4$ stable blocks.~~ **Restated 2026-12-18** (`notes/algebraic/Wall-Twist.md`, `[proof-review]`):
  - The decisive family is isotrivial: decisive curves are twists of fixed curves $W_\Pi$ over $\mathbb Q$ (Thm T). Mordell over function fields is the wrong tool (correcting `Wall-Arith.md` §5).
  - The property is now target-free (Thm Y): (Y-av)$_E$, meaning no intermediate field has a decisive point on any fixed dessin curve $Y_\Pi=X_n/N_\Pi$. It is equivalent to $\mathcal T_M(E)$ being 4-real-free. Over $\mathbb Q$ it would refute the wall; over $R(t)$ it gives N1 for every target.
  - It **fails** over $k(Y_\Pi)$ (Cor. Y2, unconditional). So it is not an intrinsic property of function fields of real curves: it is reachability from $R(t)$. Local and fixed-point invariants are excluded too.
  - **New next:** can a real tower over $R(u)$ reach the real quadratic factorisation of $Z^{2q}-uZ+u$? For $q=5$ this is equivalent to reaching the real parts of all its nonreal roots, which are silent targets ($m=2$). A mechanism must separate $R(u)$ from $R(Y_\Pi)$.
  - **Outreach (optional):** MO draft written 2026-12-18 at the user's request: `notes/algebraic/MO-draft-real-quadratic-factors.md` (over $\mathbb R(u)$, $x^{10}-ux+u$; elementary claims only; it has a checklist). Post it after the 214693 answer and the 518307 revision (`Outreach-and-next-steps.md` §3).
  - **2026-12-19** (`notes/algebraic/Wall-BaseChange.md`, `[proof-review]`, Thm B `[exact]` for $k\le6$): the real parts are **not** silent. Adjoining the two real roots gives $(S_8,\text{fpf})$, which is 4-real ($m=4$, $q\ge15$). So one $\operatorname{Re}z_k\in\mathcal T_M(R(u))$ already refutes (Y-av)$_{R(u)}$, and real-data CRT for trinomials with $\ge8$ nonreal roots is decisive-hard. The MO question is Isaacs-structured.
  - **Open uniform question (not a work item):** is the silent core ($m^*\le3$ over every reachable base) exactly the set of elements reachable without a decisive step? A yes would mean all non-RD difficulty is (Y-av). Do not answer it by computing $m^*$ for more groups.
- **2026-12-19 review (`notes/algebraic/Wall-Review-2026-12-19.md`):** Theorem I, Theorem B ($k\ge7$) and Cor. Y2 were audited and are sound. The map is **frozen** (PLAN-wall §0.1): no more restatements of (Y-av). If Lead I is picked up, attack (Y-av)$_{R(u)}$ from the **constructive** side (R4): build a label-generic map from a real tower curve to some $Y_\Pi$ at a $\Lambda$-point through silent steps. Budget: 2 sessions with a pre-registered stop. **Revised:** outreach is withdrawn (Jason: it hands the work away). (Y-av)$_{R(u)}$ is a methods node that cannot decide the wall over $\mathbb Q$. The main line is R5, a decreasing measure around the W3 loop at (B-ar).
- **Do not:** enumerate block curves for particular $(q,r,n)$ or search them for points.

### Lead Z — The wall factors: order-free $W_\mathbb C$ and real descent CRT (2026-12-18, Claude Code, Opus 5.5) — **OPEN**
`notes/algebraic/Wall-Complex.md`.
- **Settled `[proof-review]`:** $M=\mathbb R_{\rm alg}\iff W_\mathbb C\wedge\mathrm{CRT}(M)$. $W_\mathbb C$ ($T_\mathbb C(\mathbb Q)=\overline{\mathbb Q}$) is order-free, implied by $\mathbb Q^{\rm solv}$ PAC, RD-excluded over generic bases, and first open at $A_6/S_6$ sextics. CRT ($M(i)$ closed under complex trinomial roots) is the only place the ordering enters. It is not excluded by RD or the ladder, and $\mathrm{CRT}_5$ contains the totally real quintic case.
- **Next:** (a) $\mathrm{CRT}_5$ over a generic real closed base. Is $\operatorname{Re}z$, for $z$ a root of $x^5+\alpha x+\beta$ with generic $\alpha,\beta\in R(i)$, in the real trinomial closure of $\mathbb Q(\operatorname{Re}\alpha,\dots)$? A proof is the first instance of dichotomy branch (a); an obstruction is N1$_5$ unconditionally. ~~At the first step the Isaacs reduction has nothing to grip (`Wall-Complex.md` Remark 4.2).~~ **Corrected 2026-12-18 (Lead I, `Wall-Isaacs.md`):** it does. The first nonsolvable step is decisive, with $q\ge25$. (b) **Question for Jason:** post the order-free half to experts? "Is the smallest subfield of $\mathbb C$ closed under all roots of all trinomials over it equal to $\overline{\mathbb Q}$ (equivalently, PAC)?" It is the iterated version of MO 214693 and is implied by $\mathbb Q^{\rm solv}$ PAC.
- **Do not:** test sextics or quintics numerically; search for towers of particular fields.

### Lead Y — The transcendence-degree ladder (2026-12-18, Claude Code, Opus 5.5) — **OPEN**
`notes/algebraic/Wall-Ladder.md`.
- **2026-12-19, Jason's question answered** (`notes/algebraic/Wall-RD.md`): RD-unbounded gives over $\mathbb Q$ only method exclusions plus Theorem W (a single construction valid on a Zariski-dense set of rational degree-$n$ polynomials gives $\mathrm{RD}(n)\le1$; so a true wall is Zariski-wild). Positive consequences live over transcendental bases (non-closure, first-order independence of trinomial-IVT $\Rightarrow$ RCF).
- **Settled `[proof-review]`:** the one-variable nodes with arbitrary constants are RD-strength. $A_\mathbb C(\mathbb C)$ (PLAN A2), **H**$(\mathbb R)$, $A_\omega(\mathbb R)$ and (TH) each imply $\mathrm{RD}(n)\le1$ for all $n$ (Thm E, Cor 2.2). So they are false conditionally. With algebraic constants they are bottom rungs of a ladder, and a proof must use that the constants are algebraic. Theorem L: wall over a generic base of dim $n$ $\iff$ wall + $n$ one-variable rungs $A^{(j)}$.
- **Next:** (a) an unconditional failure of one rung (a real casus irreducibilis for trinomials over $R(t)$, $R$ real closed) would make arithmetic necessity unconditional; N1 for quintics already lives at rungs $j\le2$ or a pencil over $R_2$. (b) Arithmetic inventory, first target: how Belyi could prove the bottom rung $A_\mathbb C(\overline{\mathbb Q})$ while failing for $\overline{\mathbb Q(c)}$.
- **Do not:** treat A2, A3 or **H** over $\mathbb R$ or $\mathbb C$ as geometric routes; the Belyi-compatible test now tests only the bottom rung.

### Lead X — Arithmetic necessity and node N1 (2026-12-18, Claude Code, Opus 5.5) — **OPEN**
`notes/algebraic/Wall-Arith.md`.
- **Settled `[proof-review]`:** a pointwise statement at a generic real point of coefficient space is a local L0 construction (Thm 1). So a proof of the wall that would also work over $F_0(c^0)$ proves $\mathrm{RD}(n)\le1$ for all $n$ (Thm 3). Conditionally, proofs must be **L2-arithmetic**: they must use isolated real places, Belyi, or global-field existence theorems.
- **Next (N1-key):** over real function fields, is there an invariant that does not grow along real trinomial and solvable steps and that blocks sign-admissible points on the decisive-curve family of the generic totally real quintic? A yes makes "arithmetic is necessary" unconditional for $M$. A no gives a uniform construction on an open set of totally real quintics (then A4 descent of one fixed data variety).
- **Alternative:** the L2-arithmetic inventory (`Wall-Arith.md` §6 item 2). It asks which property of the base Pop / Moret-Bailly consume, checked against Thm 3.
- **Do not:** search for towers of particular quintics, or test RD lower bounds numerically.

### Lead W — Wall L1: radius node A5 (2026-12-18, Claude Code) — **RECAST (`Wall-A5.md`); L1 merges into path 1**
> **Update 2026-12-18 (later), Claude Code (Opus 5.5):** A5 is settled as a node by compactness of the cut space (Theorem C).
> - Radius for $y$ $\iff$ an $F$-point on a semialgebraic tower-data set $W_\sigma(y)$.
> - Over real closed constants, **H**$(\mathbb R)$ gives radius for free (C1).
> - So L1 = path 1 (P-tame maps / rational structure) on data sets. The remaining open uniform question is `Wall-A5.md` §5 "Next".
> - B1 is already in `P5prime.md`. Do not redo it.
> - Do not search for towers of fixed targets.

`notes/algebraic/Wall-L1.md` §§5, 8.
- **A0 is settled:** specialisation has no exceptional set. Anchoring at the target is useless (Cor. A.3).
- **What L1 needs now:** (i) germ completeness **H**$(F)$, i.e. every algebraic power series over $F$ is reachable at $0^+$; and (ii) **A5**, a lower bound for how far a representing tower stays real. A tower dies only at folds, where $u_j=b^{n-1}/a^n$ crosses $c_n$.
- **Next step:** prove a radius lemma, or find a germ whose towers must all fold near the anchor (a no-go for L1 at that germ).
- **Do not:** search for towers of one fixed quintic.
- **Merged 2026-12-18 (parallel session):** Theorem D (`Wall-L1.md` §3.1). Any tower that A5 produces has the shape of a constant tower for the target. So A5 can prove existence, but cannot make constructions cheaper. If A5 stalls, go to B1 (Pop / Moret-Bailly dissection). Open audit item: Lemma B/P for full-$P$ toolkit steps (systems).

> **2026-12-17 handoff (Claude Code, Opus 5.5):**
> - The next session follows `notes/algebraic/PLAN-wall.md`, which works on the wall itself; start at its §0.
> - Leads D and I are closed or demoted, and degree-specific fronts are paused. New rules are in `AGENTS.md` §5 (relevance gate).
> - Open question for Jason or experts, carried from S100.5(C) and still never asked: does closure of a field $F\subset\mathbb R_{\mathrm{alg}}$ under real roots of one special family force PRC? §1.2 of the plan sharpens it: the family is a single sequence of tree dessins.


### Lead A — Recover & Test Codex Turn [179]–[180]: Fixed-Coefficient Sparse Auxiliaries $F(t, t^N)$ (All Degrees) — **DONE 2026-12-14: recovered, sound, NOT relevant**
- **Outcome (2026-12-14, `notes/algebraic/LeadA-sparse-auxiliaries.md`):** The three-prime $S_n$ lemma is proved and certified in PARI, with four controls, for $t^n+30t^6+18t^2+90$ (one real root) and $t^n+30t^3+18t^2+90$, in infinitely many $n$ `[proof-review][exact]`. Relevance test **fails**: a root of $F(t,t^N)$ *is* a point $(t_0,t_0^N)$ on $C_F=\{F=0\}$, so obtaining it is the same as obtaining a point on $C_F$ (`(MS-C)`, the open problem). The only shapes we can solve (lines in $M$; $as^k=p(t)$ in $P$, already Lean via `powerLaw_root_Pconstructible`) lie on curves whose points are already dense. Uniformity in $N$ also fails for $\deg_s F\ge 2$ unless $F$ has special reduction. **Do not pursue further.** By-product: the $M$-vs-$P$ benchmark "is the real root of $t^{13}+30t^6+18t^2+90$ in $M$?"
- **Front:** `FRONTS/trinomial-and-PRC.md`
- **Source:** `notes/imports/codex-2026-12/transcripts/08_rollout-2026-12-12T12-04-10-01a26b36-4df6-7de3-a366-e18ae0416d89.md` (turns [178]–[180], never written to an output file!)
- **Idea:** Instead of choosing a fresh auxiliary polynomial per degree (`sparse-degrees.md`), use a **fixed-coefficient** sparse bivariate family $F(t, t^N)$ as the exponent $N$ grows, forcing $\mathrm{Gal} = S_n$ unconditionally via three primes (one prime giving a cycle covering nearly all roots, a second ruling out small factors, a third giving a transposition) while keeping the original target alive into the final trinomial step.
- **First falsifiable test:** Re-derive the 3-prime local conditions on $F(t, t^N)$, test one explicit small $N$ in PARI/SymPy, and check whether the resulting auxiliary roots are actually obtainable in $M$, $M_8$, or $P$ (remember turn [142]'s relevance test: does it acquire an actual missing root using permitted operations?).

### Lead B — One Totally Real $A_9$ or $S_9$ Splitting Field in $M_8$ Alone (Falsifiable Benchmark) — **TRIAGED 2026-12-15: the wall, not a benchmark**
- **Outcome (`notes/algebraic/LeadB-M8-benchmark.md`):** Specialising `decisive-curves.md` (3) to $m=9$, every decisive step is an $M_8$-point on $X_n/B$ with $n\ge18$. The cheapest such curve, $(n,q,r)=(18,9,2)$, has geometric gonality $\ge 56{,}307$ and genus $6{,}136{,}613$; for comparison, quintics in $M$ have gonality $\ge 6$. At $n=18$ this is a trinomial root algebra with a fixed-point-free involution. Over $\mathbb Q$ the heuristic point count is $H^{-109}$, and a PARI sieve of 13,850 rational $t$ found no survivors (controls pass) `[exact]`. Either direction is `(MS-C)` for $M_8$ itself. **Do not pursue as a work item.**
- **Front:** `FRONTS/trinomial-and-PRC.md` & `FRONTS/totally-real-nonics.md`
- **Idea:** In full $P$, we now have 7 explicit totally real $S_9/A_9$ fields (6 Voight + 1 `9T33` $A_9$) plus an infinite offset family and Engine S. In **$M_8$ alone** (trinomials + degree $\le 8$, no rational quintic graphs / Béziers / Engine S), we have **zero** totally real $A_9$ or $S_9$ fields! Finding even *one* special imprimitive trinomial over reachable $M_8$ coefficients giving a totally real $A_9/S_9$ subfield — or proving a structural obstruction to $M_8$ — would cleanly separate $M_8$ from $P$ or unlock $M_8$.

### Lead C — Smooth Cubic Crossing $y = \sqrt{x^3 + x^2 + \epsilon}$ vs PowerPoint Toolkit — **DONE 2026-12-14: subsumed by `D3.md` §5**
- **Outcome (`notes/algebraic/LeadC-smooth-cubic.md`):** Abstractly yes, for $\epsilon<0$ only. Every ellipse offset is birational to $w^2=t^4+(4a^2-2)t^2+1$ for every $d$, with Legendre $j(a^2)\in[1728,\infty)$, and both real forms occur. $j(E_\epsilon)=-256/(\epsilon(4+27\epsilon))$, so $\epsilon<0$ matches over $F$ (sextic in $a^2$) and $\epsilon>0$ ($j<0$) never matches `[exact]`. **As embedded curves, no:** the isomorphism carries the nine points but not $B$, so this is D3's "drawable partner through nine conjugates of a drawable genus-1 curve". Partner counts against 2 free parameters $(T\in O(F),d)$: conic 4, Bézier 3 (rank 15/18), affine ellipse offset 1 (rank 17/18; $O$ itself is a trivial member) `[count]`. No forcing mechanism. **Do not pursue separately; work D3 §5 instead.**
- **Front:** `FRONTS/totally-real-nonics.md` & `FRONTS/engines-and-ppt-primitives.md`
- **Source:** `notes/imports/codex-2026-12/workspaces/2026-12-12_can/outputs/nonic-levels.md` §5–§6
- **Idea:** Any totally real nonic reduces to a single crossing of a cubic Bézier with $d y^2 = x^3 + x^2 + \epsilon$ ($d > 0$, arbitrarily small $\epsilon$ of either sign, all parameters in one totally real solvable octic $\mathbb{Q}(\epsilon)$ with conjugate $-4/27 - \epsilon$). At $\epsilon = 0$ the curve is a legal Bézier $(m^2 - 1, m(m^2 - 1))$. Can an **ellipse offset** (which IS drawable and has genus 1!) or a warped/offset curve realize $d y^2 = x^3 + x^2 + \epsilon$ for some small $\epsilon$?
- **Falsifiable test:** Compute the $j$-invariant and real form of $d y^2 = x^3 + x^2 + \epsilon$ as $\epsilon \to 0$ (nodal limit, $j \to \infty$ with 2 real components when $\epsilon < 0$ or 1 when $\epsilon > 0$) vs the $j$-invariants of drawable genus-1 curves (ellipse offset, parabola offset — note `D3.md` already computed $j(D_b) \in [1728, \infty)$ for two-component parabola/conic offsets!). Check whether the **embedding** (not just abstract $j$-isomorphism!) gives a crossing polynomial of degree 9 against a cubic Bézier or conic.

### Lead D — Claude Main Line P8 Session 124 Checkpoint — **CLOSED 2026-12-17 (P8 paused; see `../PLAN-wall.md`)**
- **Front:** `FRONTS/totally-real-nonics.md`
- **State:** `S123` closed the linear-space / cubic-type closing-row census negatively. Options at checkpoint 124:
  0. **(b) cubic-type row search: CLOSED 2026-12-16** (`notes/algebraic/Cubic-type-rows.md`). Lemma T plus a 373-row census: no toolkit row is of cubic type. Nearest miss: the 4/2 rational graph, which is disallowed. **Extension CLOSED 2026-12-16** (`notes/algebraic/Row-census-2.md`): every family that census omitted (offsets, $\mathbb Q$-graphs, conic readouts, marked points) is negative too.
  1. **CLOSED 2026-12-17** (`notes/algebraic/Q5-fano-scheme.md`): no structured route. $\operatorname{Sing}Q_5$ is 280 imprimitive block lines, which never descend; $F$ is a pure 6-dim lci with $\omega_F=\mathcal O(7)$ and degree 46,625; every cone of lines has degree 120, and $\mathrm{Sec}_4$ only buys one degree-120 vertex. Untested: $\mathrm{PSL}(2,8)$-invariant CIs in $Q_5$ (not recommended). Original item: Analyze $F(Q_{5,K})$ and $\mathrm{Sec}_4(D_K)$ (6-dim and 8-dim families of lines; smoothness, canonical class, RC subfamilies) on the exact certified $Z_{2/3}$ nonics (`S122.2`);
  2. **[Search half CLOSED 2026-12-14, `LeadDF-triage.md` §2: the smallest totally real 9T27/9T32 fields have root disc $\approx 1.4\text{–}1.9\cdot10^4$ and reduced-basis scale $a\approx66\text{–}78$ vs $2.2$ for the `9T33` success. The B5 count $\asymp R/a^8$ needs a radius of about $5\cdot10^{13}$. Infeasible; B5 for PSL(2,8) must come from structure or a moving family.]** Check if the Codex **PH cubic offset × conic** engine (`offset-nonics.md`) or **B5** (`nonic-b5.md` + `voight-nonics.md`) hits any totally real $\mathrm{PSL}(2,8)$ / $\mathrm{P\Gamma L}(2,8)$ nonic (note: Codex checked Voight's table and `9T33`, NOT the LMFDB totally real $\mathrm{PSL}(2,8)$ test polynomial or Claude's `S119.5` $S = 2/3$ nonics for B5/offset witnesses! A fast targeted search for `M-P0` using `a9.cs` / B5 trace search on small-discriminant $\mathrm{PSL}(2,8)$ fields is cheap and immediately testable);
  3. Re-target to all-degree unrestricted trinomials (aligning with Jason's Dec 12 budget guidance in Codex turn [171]).
  4. **(c) TAKEN 2026-12-17: re-target to totally real decics** (`notes/algebraic/Decic-B5-search.md`). The original Session-124 wording of (c) was "$A_9/S_9$, or decics"; item 3's trinomial reading was not chosen, since every route there is the PRC wall (`FRONTS/trinomial-and-PRC.md` §1). Row B5 for decics ($W_K=\{p_1=p_3=p_5=0\}$) gives explicit points for 14 of the 18 totally real $S_{10}$ LMFDB fields with $\mathrm{rd}\le16$ `[exact]`. **Assessment (2026-12-17, with the user):** this is a per-field benchmark (cost $\propto\mathrm{disc}^4$) with no uniform consequence. Lead D is closed; P8 is paused.

### Lead I — Decic Row B5: Local Solubility of $W_K$ and the 4 Open Fields (2026-12-17) — **DEMOTED same day: not a wall lead**
- **Why demoted:** (2) is the same per-field benchmark again. (1) is degree-specific, and its only payoff is conditional on Colliot-Thélène. Neither changes the status of the wall (`../PLAN-wall.md`). Do not pick this up unless a uniform claim on the wall map needs it as a test.
- **Front:** `FRONTS/decics-over-Q.md` §2
- **Source:** `notes/algebraic/Decic-B5-search.md` §§3, 5
- **Idea:** (1) Prove that $W_K=\{\operatorname{Tr}u=\operatorname{Tr}u^3=\operatorname{Tr}u^5=0\}\subset\mathbb P(K)$ has smooth $\mathbb Q_p$-points for every decic $K$ and every $p$ (the decic analogue of `B5-Local` for the nonic $V_A$). With Colliot-Thélène this gives every totally real primitive decic in $P$ `[conditional]`. The singular points are the 126 $(5,5)$-block points over $\bar{\mathbb Q}$. (2) Close the 4 open $S_{10}$ fields with $\mathrm{rd}\le16$ (`901040998181`, `943765631693`, `958265834381`, `983479472873`) by a longer or smarter search.
- **Falsifiable test:** a $p$-adic count at the ramified primes of the 4 open fields. A field with no smooth $\mathbb Z_p$-point would be the first local obstruction to decic B5.

### Lead E — Actual Degree of the Translated-Offset Scalar $\mathcal{D}(f_u)$ on $q_3$
- **Front:** `FRONTS/totally-real-nonics.md`
- **Source:** `translated-offset.md` §6
- **Idea:** Generic projective degree is $\ge 2430$, which kills naive octic solving, *unless* special structure/factorization happens for specific $f$ or along a 2-parameter family. Also test whether `check_b5_local` + `a9.cs` style search finds a B5 witness on any totally real $\mathrm{PSL}(2,8)$ nonic (small discriminant table from LMFDB, since `q3` has a 57-digit discriminant).

### Lead F — Genus-5 Humbert Exception in `real-points.md` (Over $M$) — **DEMOTED 2026-12-14**
- **Update (2026-12-15, `notes/algebraic/Class-conditions-kummer.md`):** $C_{K,u}=D_u/\langle-1\rangle$, with $D_u$ the two-covering of $w^2=\pm f(x)$, so the condition is two-cover descent `[proof]`. Every admissible class is $\delta$ of a degree-2 divisor, because the dP4 $x^2\in u\langle1,\theta,\theta^2\rangle$ has dense $L$-points; the open content is $\Theta\cap(c+2J(M))\ne\varnothing$. Over $M$ one point gives density (osculating degree-5 projection; for $u=1$, $P_0=[1]$; checked `[numerical]` on two $S_5$ quintics). So a negative instance needs a non-trivial class.
- **Triage (`notes/algebraic/LeadDF-triage.md` §1):** Not a disproof route. The exception exists only over $M$ with a totally real quintic $K/M$. For a curve defined over a number field, it is exceptional over $M$ iff $\theta_0\notin M$. So a "negative instance" presupposes the first open case of Q1. The norm is no obstruction ($M$ Euclidean). For $A_5/S_5$ the deck module $(\mathbb Z/2)^4$ is irreducible, so there are no $M$-rational quotients. The surviving sub-question: does the Humbert curve of a *rational* $S_5$ quintic have points over $L=\mathbb R\cap\mathbb Q^{\rm solv}$ (a Bogomolov-type solvable-points question)?
- **Front:** `FRONTS/trinomial-and-PRC.md`
- **Idea:** For totally real quintic $K = M(\theta)$ and $u \in K^\times$, on an interval where $u(s - \theta)$ has uniform nonzero sign at all 5 embeddings, is there $s \in M$ with $u(s - \theta) \in M^\times K^{\times 2}$? A single negative instance with a nonempty real interval would **disprove** $M = \mathbb{R}_{\mathrm{alg}}$! Conversely, closing this exception completes real-point density over $M$ for *all* curves of genus $\le 5$.

### Lead G — Lean Formalization — **PARKED by Jason (2026-12-14)**
- **Decision:** No Lean formalization until there are real research results. Do not propose or start this lead.
- **Front:** `FRONTS/lean-queue.md`
- **Idea:** `voight-nonics.md` and `a9.md` give **completely elementary, explicit polynomial identities over $\mathbb{Q}$** for 6 linearly disjoint totally real $S_9$ nonics and 1 totally real $A_9$ nonic using only `poly_graph` (quintic), `cubic_bezier`, `restrict`, and `inter_x` — zero heavy algebraic geometry! Formalizing the smallest Voight $S_9$ nonic or `9T33` $A_9$ nonic in Lean would be the **first Lean-verified totally real primitive nonic** in `Pptc/`!

---

### Lead H — Codimension-One Splittings for $A_9\ r=5$ (2026-12-15, from `Nonic-five-twisted-cubic.md` §5)
- **Front:** `FRONTS/nonics-over-P.md`
- **Context:** In the line-first form, each line $M$ of $\{T(v)=T(v^3)=0\}$ carries 12 planes, which are the intersections of an elliptic quartic $E_M$ with a cubic. The codim-2 split (line in $E_M$, 3 + 9) is a 2916-sheeted cover, so it is no route. Two **codim-1** splittings remain untested:
  1. *Coplanar four:* the 12-point divisor is (plane section) + (quadric section), so 4 + 8, solved by a quartic and an octic.
  2. *Eckardt:* a smooth $S_{x,L}$ over $F$ with one Eckardt point has line group $\ne\mathrm{PSp}_4(3)$, hence trivial, hence an $F$-line.
- **Falsifiable test:** the number of points of either divisor along a cheap $F$-rational curve: a line of $M$'s through a fixed point, or a line in the spinor $\mathbb P^3$ of $L$'s at fixed $x$. A count $\le 8$ with a real point, or a Galois splitting, closes $A_9\ r=5$. Expect large counts unless there is excess intersection.
- **Status (2026-12-15):** item 2 (Eckardt) **closed negative** (`Nonic-five-eckardt.md`): 150 points per spinor line, monodromy $S_{150}$. It is real-feasible (15 of 20 real points have good lines), and the Eckardt condition is the $Z'$ "line in a base quartic" condition again. Item 1 (coplanar four) is untested and not recommended without a structural reason.

## 2. Independent Audit Queue (High-Value Unaudited Claims)

Prioritized across both Claude and Codex proofs:

| Priority | Source & Claim | What Must Be Checked | Scripts / Files |
| --- | --- | --- | --- |
| **1** | **Codex `nonic-b5.md` §6** (klt + trivial Brauer on $V_A$) | Inversion of adjunction across all 4 singularity cases + quasi-projective Lefschetz Brauer vanishing (sole link from unconditional local theorem to Colliot–Thélène) | `notes/imports/codex-2026-12/workspaces/2026-12-12_can/outputs/nonic-b5.md` |
| ~~**2**~~ | ~~**Codex `sparse-degrees.md` §§2–5**~~ **Done 2026-12-15:** holds, no gap affecting a statement; 3 one-line repairs (`notes/algebraic/Audit-sparse-degrees.md`). Still unaudited: source §6 (U closed under cyclic steps, $U \cap \mathbb{Q}^{\mathrm{tr}}$, trace formula) | Hilbert square real-component connectivity, $C^1$ support interpolation, Sylow index-lowering quotient, Weil restriction over Euclidean $B$, cyclic pair-twist Kummer points | `.../outputs/sparse-degrees.md`, `notes/algebraic/scripts/audit_sparse_degrees.wl` |
| **3** | **Claude item 17: `S104.2`** (gonality $\ge 14$ on $X_{\mathrm{P\Gamma L}(2,8)}$ along fact-7 pencil) | Admissible-cover limit $a \to 0$, Baker specialization, $\mathrm{tw} \le \mathrm{dgon}$, closedness of $\{\mathrm{gon} \le 13\}$ | `notes/imports/RealAlgebraicsProject/scripts/{deg104.g,cert104.py}` |
| **4** | **Codex `real-points.md` §§2–4** (genus 2–5 density, Humbert exception, 34 quadrics) | Plane quintic density, four-node adjugate argument for 5 conjugate real lines, degree-7 residual line, repeated-root projector | `.../outputs/real-points.md` |
| **5** | **Codex S04–S07 local wild-inertia & $Q_8$ proofs** (`trinomial-ramification`, `trinomial-rounds`, `five-prime-obstruction`) | Three valuation cases, breakpoint inequalities, cancellation giving exponent $\mid p$, mod-9 Kummer injectivity, $n=r=25$ quaternion $Q_8$ proof | `notes/imports/codex-2026-12/workspaces/2026-12-12_{cont,con-2}/outputs/` |
| **6** | **Codex `translated-offset.md` §4 & §6** (weight 1638, projective degree $\ge 2430$) | $(25200 - 12096)/8 = 1638$ infinity-block length mod 31 + pole order $d \ge 634$ | `.../outputs/{translated-offset.md,check_translation.py,check_pole.py}` |
| **7** | **Codex `quartic-descent.md` §1 & `real-octics.md` §§1–3** | Complex approximation lemma, isotropic 3-space & real ellipse deformation, tangent deformation for $\{1,P,Y,P^2,PY,Y^2\}$ | `.../outputs/{quartic-descent.md,real-octics.md}` |
| **8** | **Claude items 18–35** (`S106`–`S123`, incl. `S108` superrigidity, `S109` trinomial incidence, `S116` Macbeath rigid nonic, `S119` $R(S)$, `S122` $Z_{2/3}$ & $Q_4$-lines, `S123` line census) | See full checklists in `notes/imports/RealAlgebraicsProject/claude/Claims ledger.md` | `notes/imports/RealAlgebraicsProject/scripts/` |

---

## 3. Open Questions for Jason

1. ~~**MathOverflow 518307 replies:** Did the MathOverflow thread (posted Nov 30) receive any replies or literature pointers?~~ **Answered 2026-12-15:** no answers or comments (+6, 269 views), read through the Stack Exchange API, which agents can use with approval. MO 214693 is still unanswered after 11 years, and our MO-214693 result answers it. Outreach plan and decisions: `notes/algebraic/Outreach-and-next-steps.md`.
2. **Additional MO posts (optional from Claude S100/S110):** Do you want to post either (a) the PRC equivalence ($F \subset \mathbb{R}_{\mathrm{alg}}$ closed under real roots of $x^n + ax + b$ is real closed $\iff$ PRC) or (b) the $2\cos(2\pi/23)$ question?
3. **Priority split across fronts:** In Codex turn [171] you asked to shift away from spending all budget on nonics toward all-degree methods (unrestricted trinomials), while Claude Line P8 is at its Session 124 checkpoint on totally real $\mathrm{PSL}(2,8)$ nonics. Confirm whether future agent sessions should prioritize:
   - **(i) All-degree unrestricted trinomials** (turn-[179]–[180] $F(t, t^N)$ now closed, not relevant — see Lead A; next: audit `sparse-degrees.md` + genus-5 Humbert exception / Lead F),
   - ~~(ii) Lean formalization~~ — **answered 2026-12-14: no formalization until there are real research results**,
   - **(iii) Nonic/P8 continuation** (B5 search for a small-discriminant $\mathrm{PSL}(2,8)$ field to hit M-P0; ellipse-offset test for $y = \sqrt{x^3+x^2+\epsilon}$).
4. **`Real Algebraics project files.zip` in repo root:** Now that its contents (through Session 123) have been extracted into `notes/imports/RealAlgebraicsProject/`, can the untracked `.zip` file in the repo root be removed or kept ignored?
5. **External Claude Doc (`Findings log`, Sessions 1–24):** Everything load-bearing from S1–S24 is summarized in `Condensed summary`, but if any detailed S1–S24 proof (e.g., `S22.1`, `Theorem J`, `Lemma F.2`) is ever needed, exporting that doc into `notes/imports/RealAlgebraicsProject/` would close the last external dependency.
6. **Imports missing from the GitHub repo (2026-12-17).** `notes/imports/codex-2026-12/` (cited throughout the ledger, e.g. `real-points.md`, `nonic-b5.md`, `translated-offset.md`) and RA sessions S73–S123 under `notes/imports/RealAlgebraicsProject/claude/` are not on `main` or any branch. Cloud sessions therefore cannot run the queued audits (`real-points.md` §§2–4, `nonic-b5.md` §6) or Lead E. Pushing them, or sharing the local folder with cloud sessions, would unblock those audits.
