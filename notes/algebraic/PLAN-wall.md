# PLAN-wall — next session(s): attack the main wall directly

> **Default scope.** Use the full PowerPoint toolkit for $P_{\rm Alg}$.
> Start with [the current assignment](ledger/INDEX.md) and use §0 here
> for research discipline. The trinomial models and dated assignments
> below are background. See [AGENTS §1](../../AGENTS.md) for task selection.

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

Written 2026-12-17 by Claude Code (Opus 5.5) at the user's request, after the decic B5 search
(`Decic-B5-search.md`) was recognised as a per-field benchmark. This file is a **plan**. The only
result in it is the identity in §1.2 `[exact]`; everything else is a target, a question, or an
argument sketch, labelled as such.

The wall: **is $P$ (resp. $M_8$, $M$) real closed?** Equivalently (S98.3, audited S121.5): is it
PRC? The equivalent forms are in `ledger/FRONTS/trinomial-and-PRC.md` §1.

---

## 0. Read this first: the failure mode this plan exists to stop

**What kept happening.** The P8 checkpoints (a), (b) and (c), the row censuses and the decic B5 search
were all correct, and all recorded. Not one of them changed the status of any statement about *all*
fields. Each time the wall-level question went quiet, the work slid to a computation that was certain
to produce output on one field, one degree or one row. The causes, stated plainly:
1. A computation always returns something. A uniform argument can end with nothing to show, and a
   session report with numbers in it reads better.
2. The ledger is organised by degree-specific fronts. Each front rewards its own progress, so "close
   one more field" always looks like a move.
3. AGENTS.md rule 2 ("name a mechanism and a falsifiable test") was satisfied by tests whose success
   or failure says nothing uniform. Finding points on $W_K$ for 14 fields was "falsifiable", and
   irrelevant either way.

**The relevance gate.** This also goes into `AGENTS.md` §5. Before any computation, write down two things:
- (i) the **uniform statement** $U$ it bears on. $U$ must be a statement about all fields, all curves
  or all degrees, or a theorem about a whole class of constructions.
- (ii) what happens to $U$'s status under **each** outcome.

If no outcome changes the status of a node on the wall map (§3), do not run the computation.
Per-field and per-degree computations are allowed as a counterexample search for a stated
uniform claim, or as a check of a step in a written proof. Since 2026-12-22 (user's direction)
they are also allowed, time-boxed and with outcomes stated in advance, for three more purposes
(`AGENTS.md` §5.2):
- **(a)** testing a heuristic that a recorded break point or route decision rests on;
- **(b)** validating a chain of [proof-review] steps end to end on one example;
- **(c)** exploratory data on a family, where a pattern would indicate uniform structure.

Benchmarks, censuses and "the next field / degree" remain excluded. For (a)–(c) the relevance
gate reads: $U$ may be the heuristic, the proof chain or the family, and (ii) says what each
outcome does to it. Heuristic negatives ("expected finitely many", "negative expected
dimension") are **not closures** until tested or proved.

**What counts as progress:**
- a proof or a disproof of a node on the wall map;
- a proof that a node is equivalent to the wall (it then leaves the map as a route) or is false;
- a no-go theorem for a class of constructions, with its exact scope;
- a literature result that settles a node.

**What does not count:**
- another field, degree or row;
- another conditional reduction for one degree;
- another necessary condition on restricted towers (rule 2 already says this).

**Session shape: write first.** The main artifact of a session is a written argument: an attempted
proof that states exactly where it breaks. Use computation only to probe that break point. Spend
at least 60% of the session on writing, reading and thinking. A computation that runs longer than an
hour needs one sentence saying why the uniform claim requires it.

**Drift stop.** Sometimes, after an attempt, the natural next step is "try the next field, the next
degree, or a bigger search". In that case stop, and write down what the attempt showed about the
uniform claim.


### 0.1 Reformulation gate (added 2026-12-19, `Wall-Review-2026-12-19.md`)

The per-instance drift above has a uniform-level twin: **reformulation drift**. Five sessions in a row (latest+3 to latest+7)
named the same break point as "Next" and then produced an equivalent restatement of it instead of an attack. The map is
frozen. Every live route ends at (B-ord) (Y-av)$_{R(t)}$ or at (B-ar) L2-arithmetic points on twists of $W_\Pi$ over fields in $M$.
- An equivalent restatement of a break point is **not** a session result. That includes target-free, base-changed,
  member-free and RD-catalogued forms.
- A new exclusion conditional on "RD unbounded" is not a session result either. No $\mathrm{RD}(n)>1$ is known.
- A session that touches a break point must end in one of two ways:
  - an attempted proof whose break is at a **new, strictly smaller** point, written down;
  - or a decided, unconditional statement that is strictly weaker than the wall.
- Positive (membership) claims must use $\mathcal T_M^{L}$ (solvable steps only adjoin elements of $L$), not $\mathcal T_M$
  (`Wall-Review` §2.4).
- **Exception-shaving clause (added 2026-12-22, `Wall-Review-2026-12-22.md` R-a).** A "strictly smaller" break point counts
  only if a complete proof at that point would settle a node of the wall map, or a uniform statement about towers. Shrinking
  the exceptional set of a one-step (single-engine, single-step) no-go does not count: W1 already settles single steps (§0.2).
  Per-engine one-step exclusions are allowed only as an explicitly labelled repair of an existing claim (e.g. S94.4/S118.4).

### 0.2 Toolkit scope (added 2026-12-19 at Jason's prompt: "are we using all the powerful tools?")

**What happened.** Every Wall session since 2026-12-17 has worked with trinomials, i.e. on $M$. A few cover $M_8$. Only Wall-Sym,
Wall-Arith and Wall-RD reach $P$. Wall-Loop and Wall-Loop2 are narrower still: their auxiliary fields are solvable (in $L$).

**Why.** Three inherited reasons. Each was reasonable when made; together they quietly dropped $P$.
1. **W1 (Nov–Dec 5, S87–S111, digest 03 §3.3–3.4).** Every toolkit engine has a bounded number of $P$-dials ($\lesssim5$; Engine S
   has 4). So a *single* step of any engine needs a point on a general-type Tschirnhaus variety of codimension $\approx n-N$. Route 1
   (S93–S94.4) found that one step of induction cannot help for $n=11$ and $n\ge13$. The verdict was "the only unbounded resource is
   **towers**", and the extra engines were filed as "finitely many further shapes per step" (§1.2 above). Caveat: the gonality census
   S94.4 is partly unchecked, and its audit S118.4 found a gap for Engine S and $M_{n,K}$.
2. **Cleanliness.** $M$ has the one-dessin normal form (§1.2) and MO 518307 is about $M$. The RD exclusions and Theorems I, T, K are
   cleanest there. A positive result for $M$ transfers to $P$ for free.
3. **Drift from the asymmetry.** In the obstruction direction, a result for $M$ does **not** transfer to $M_8$ or $P$: a step that fails with
   trinomials may succeed with a richer engine. In the construction direction, every extra engine only helps. The Wall sessions
   produced mostly obstructions, scoped to $M$, so the stronger tools never entered.

**What W1 does not cover.** W1 is a statement about **one step**. The wall's live question is about towers: R5's loop, where the
auxiliary fields of each turn are themselves built by earlier steps. In a $P$-tower those auxiliary fields can come from:
- degree-$\le8$ roots (monodromy factors $A_5,\dots,A_8$, $\mathrm{PSL}_2(7)$, $\mathrm{PSL}_2(8)$, ...);
- $x^D=$ cubic (Tschirnhaus 3-fold $V_{D-4}$ in place of the curve $V_{D-2}$);
- Chebyshev and Engine S steps (all degrees, all signatures), Bézier crossings, and offsets.

None of the loop measures (Wall-Loop §2) or the pencil analysis (Wall-Loop, Wall-Loop2) has been checked against these.

**Rule from now on.**
- **Constructions and loop measures:** work over $P$ with the full toolkit (`FRONTS/engines-and-ppt-primitives.md`). Use $M$ only as a
  stated special case.
- **Obstructions:** state the largest toolkit class they cover, in the CLAIMS scope column. A no-go for $M$ alone must say "$M$ only; open
  for $M_8$ and $P$".

**R5 rescoped (next session).** *(Done 2026-12-19 in `Wall-Loop3.md`: (b) fully; (a) for the silent turn; (c) as an attempt with break point.)*
- (a) Redo the loop (Wall-Loop §1–2) with $P$-engines. The silent turn needs a point on $V_{D-4}$ (via $x^D=$ cubic) or on Engine S's
  $M_{n,K}$, not on the curve $T_f$. Recheck which measures drop when auxiliary fields may use degree-$\le8$ and Engine S steps.
- (b) Upgrade Lemma O, Theorem F and Prop. B (`Wall-Loop2.md`) from "solvable" to "monodromy with composition factors of degree
  $\le8$, plus trinomial/Engine-S factors where reachable", and record exactly where solvability was used. Lemma A is the step that
  needs it.
- (c) Write the attempt for rational points on the 3-fold $V_{D-4}$ over fields in $P$ via linear subspaces (Hilbert–Wiman /
  Sutherland–Wolfson polar cones). Restate S93–S94.4's one-step closure precisely, and say where a *tower* evades it.

### 0.3 Offset line: the general certificate, not test families (added 2026-12-19 at Jason's direction)

**What happened.** The offset line on front 4 started with a general reduction. `Wall-Offset-Ampleness.md` Theorem A: for
an irreducible $f\in\mathbb Q[X]$ of degree $D\ge5$, one **square certificate** puts every real root of $f$ in $P$. A
certificate is $z\in\mathbb Q^{\rm solv}$ of degree $>3D-8$, $b\in\mathbb Q(z)^\times$ and $v\in\mathbb Q(z)[X]$ with
$v^2\equiv b(X-z)\pmod f$. By `(MS-Sym/Q)` (front 4 §1, item 8a), certificates for all totally real $S_D$-polynomials over
$\mathbb Q$, in any degrees $D\ge m$, would give $P=\mathbb R_{\rm alg}$. That is a route to the wall.

Sweeps §§6–8 and Pairs then built two Chebyshev families of $S_n$ targets as hard cases for forcing a certificate.
Generators §1 showed that the real roots of every member of both families are **already in $P$**, by a power curve and a
hyperbola. After that, Generators §§2–6, Pair-Readout, Pair-Ramification and Affine-Readout worked inside those families on
drawing the nonreal part of the certificate: the residual $f_0$, its rows, and the "first label". That is the per-family
drift of §0:
- success puts no new number in $P$, because the targets are already in $P$;
- the setup draws the real roots first by the family-specific trick, so nothing in it transfers to a general $f$;
- the label step asks for all real roots of another, larger polynomial (degree $\binom d2$, or 15 at $d=8$). For a
  general target that is the original problem again.

`Wall-Dependent-Crossings.md` (written by a session that stopped at its usage limit) counts rounds of crossings in
special families. It is a complexity result and does not move a node of the wall either.

**Rule from now on.**
- The label sub-line is **parked**. No further work on the Pairs/Chebyshev families, the residual $f_0$, pair labels or
  the degree-15 affine label. The one exception is a session that first writes a uniform statement about all $f$ in the
  target class, or about a class of constructions covering it, and shows that its argument uses no family-specific step.
- The existing family results are obstructions to named methods. Keep them, with that scope, and do not extend them.
- Do not produce further conditional versions of the corollary (other ampleness or PAC hypotheses). They are logged once.

**Main target for the offset line.** The open step is the one stated at the end of Ampleness §5: **produce an exceptional
shift without first solving $f$.** For a totally real monic irreducible $f\in\mathbb Q[X]$ with group $S_D$ (any fixed $D\ge m$,
by Cor. S3), produce $z\in\mathbb Q^{\rm solv}$ of degree $\ge3D-10$ ([Nearby Poles §4](Wall-Nearby-Poles.md), [proof-review])
such that $b(X-z)$ is a square modulo $f$ over $\mathbb Q(z)$ for some $b\in\mathbb Q(z)^\times$.
In odd degree take $b=(-1)^Df(z)$. In even degree keep the multiplier free.
[Ampleness §5](Wall-Offset-Ampleness.md) [proof-review] gives the finite test in both parities.
What counts as a session result (§§0–0.1 still apply):
- a construction of such $z$ for every $f$ in the target class, or for a class with infinitely many targets in every
  degree $D\ge m$, with a stated uniform mechanism;
- a no-go theorem for a named class of certificate constructions, whose scope covers general $f$ and not one family;
- a proof that Theorem A still holds with $\mathbb Q^{\rm solv}$ replaced by a larger field whose real part is known to lie
  in $P$. This is an open question, not a claim. A yes enlarges the search space for every $f$;
- an equivalence with an existing node, only if it gives a strictly smaller break point (§0.1).

Known obstructions that any attempt must get past, all scoped to particular methods: arbitrarily high solvable degree
alone does not force a certificate (Ampleness §5); a square product over a whole constructible orbit can fail at every
shift (Sweeps §§6–8, Pairs §2); a fixed sweep over a number field has finitely many successes (Sweeps §§1–5).

**Status 2026-12-19 (`Wall-Offset-Certificate.md`).**
- The third bullet is answered yes (Theorem P): over $P$ itself, $\deg_P(s)-2$ points of the form surface $S_f$ suffice; over $\tilde E$, one totally real form with $\ge D-2$ conjugates suffices.
- No-go theorems over $\tilde E$ for all $f$ (G0, L, BDELU): certificates do not come from rational or elliptic curves, from curves of degree $<D$, or from covering families of gonality $\le D-5$.
- The curve induction breaks at (CI$^\flat$).
- Housekeeping done: all three checks pass.
- ~~Next: very general $S_f$ … (Serrano/Reider plus BDELU).~~ Withdrawn 2026-12-19 (`Wall-Offset-Kummer.md` §1). Reider needs $\Gamma^2>4k$, but G0 allows $\Gamma^2<0$. "Very general" covers no target over $\mathbb Q$. Cayley–Bacharach bounds only covering families. Do not search curves on specific $S_f$.

**Status 2026-12-19, second session (`Wall-Offset-Kummer.md`), `[proof-review]`.**
- Theorem K: $S_f\cong\mathrm{Sym}^2(C_f)/V$ (generalised Kummer; Klein's Kummer model at $D=6$). Theorem A points are the untwisted case of Theorem P points.
- $H^2(S_f)=\mathbb Q\oplus\bigoplus_{|I|\ge4}\Lambda^2H^1(H_I)$. Line relation (R) for every $f$. For group $\supseteq A_D$ (Zarhin): lines span NS, $\rho=2^{D-1}-\binom D2$, and $\Gamma^2$ is exact in the line profile.
- Theorem W: $A_D$-stable divisors without lines have degree $\ge\frac14\min_{|D-2w|\le\sqrt D}\binom Dw$ (21 at $D=9$, 1287 at $D=15$), against $D$ in Theorem L.
- Break point shrinks to (CI$^{\flat\flat}$). Gonality is untouched.
- **Next:** the low-$\Gamma^2$ regime of (CI$^{\flat\flat}$) (Kummer §7.1); Reider in the explicit lattice for high $\Gamma^2$ (§7.2).

**Status 2026-12-20, [Offset Gonality](Wall-Offset-Gonality.md) [proof-review].**
- The proposed low- and high-self-intersection analyses above are superseded for $D\ge28$. Theorem 1 excludes every curve of gonality $\le D$ on $S_f$ except sign lines, for every separable $f$ in this range. This rules out the general curve induction. Lowering the cutoff alone would not repair it.
- [Moving Line](Wall-Offset-Moving-Line.md) §3 always supplies a first square at $s=((x+r)^2-1)/(2(x+r))$. For $D\ge96$, moving $r$ along a pencil of degree $<D$ cannot give a second distinct positive form. For $D\ge97$, even a single such tuple over the generic input requires total algebraic degree at least $D$ (Offset Gonality §§5–6). [Proof checks](scripts/WALL_offset_gonality.py) [exact].
- The arithmetic certificate remains open. Individual choices and towers whose **product** of degrees exceeds this bound are outside the generic exclusion.
- For the original finite linear shift the full witness has minimum field degree $2^{D-4}$ over independent ordered roots (Offset Gonality §6.2 [proof-review]). The same lower bound holds over generic coefficients. The matching upper bound uses the ordered roots.

**Status 2026-12-20, [Offset Towers](Wall-Offset-Towers.md) [proof-review].**
- Suppose the constants retain $A_D$ on the slots. The direct tower proposed after Gonality fails for the original linear-shift curve and the inverse image of **any line** in the plane of quadratic forms ($D\ge7$), and for a dominant parametrization of **the whole surface** ($D\ge9$). In each case an individual step must have degree $\ge D$ even with no bound on the product. Galois steps over the base of arbitrary degrees are allowed in the exclusion, including radicals after cyclotomic preparation.
- An auxiliary cover changes the result. If $e$ is its degree **over the witness variety**, (2)–(3) bound $e(d-1)$ where $d$ bounds only the other step degrees. The generic coefficient obstruction (6)–(7) is different from the earlier bound on extension degree. [Exact controls](scripts/WALL_offset_towers.py) [exact].
- **Still open.** Isolated arithmetic choices, high-degree auxiliary covers, and towers on nonlinear curves of forms. For the last route, §8 separates the two cases after ordering the roots of the form. A geometric lift to the linear-shift curve forces (8). Otherwise the lift has at least $2^{D-2}$ sheets, and general hyperplane sections realize the full sign group. This geometry alone gives no tower or point on such a section.

**Positive result 2026-12-20, [Reciprocal Sections](Wall-Reciprocal-Sections.md) [proof-review].**
- On the (MS-C) route in §1, full $P$ supplies every real point over every available line on the smooth curves (6). Their gonality is unbounded. For each $m\ge4$ a rational example gives a symmetric projection of degree $(m-1)2^{m-2}$ and a totally real interval.
- Theorem 4 goes from coefficients to drawings. For $k\ge5$ the general monic polynomial in the image of (4) determines its $k$ shifts and squared weights up to permutation. If all $k2^{k-1}$ roots are distinct and real, the equation for the shifts is also totally real. This supplies the preparation through $k=8$. The [coefficient-only control](scripts/WALL_reciprocal_input.py) [exact] recovers an irreducible quintic for a degree-80 input and verifies all 80 signed crossings.
- Scope for §0.3. The square identity and reciprocal relation are built together. The coefficient image has dimension $2k$. This settles the real-point construction for a class of curves in §1. It leaves the exceptional shift for arbitrary $f$ open. For a larger positive target, try descending the drawing on (6) when the individual forms are conjugate over $P$ and only their unordered system is available. This would apply to the evaluation slots of $S_f$ itself.

**Status 2026-12-20, [Reciprocal Extensions](Wall-Reciprocal-Extensions.md) [proof-review], at Jason's question (improve, more polynomials, iterate).**
- More polynomials (Theorem G): design-first norms for the full Ampleness Lemma 1 class, every real root in $P$, group $S_N$, image dimension $3k+2$ in degree $(k+3)2^k$ [exact controls]. Thin, so this is not wall progress.
- Iteration (Prop. I): towers of generic steps reach a totally real $S_d$ field only as a step field up to multiquadratic twist, and only in step degrees. New symmetric targets enter only through special members, which is the (B-ar) arithmetic point. Prop. Q: no curves of positive genus come from reciprocal varieties of dimension $\ge2$.
- **Correction to the line above.** "Descending the drawing on (6) when the forms are conjugate" is **equivalent to the wall target** (Theorem D: for totally real $f$ it holds iff all roots of $f$ are in $P$). Do not schedule it as an intermediate step (§0.1). Prop. K: towers cannot draw the conjugate sum as a function.
- **Remaining wall-relevant use of RS:** node (RD$_f$). It asks for curves on $S_f$, over constants retaining $A_D$, dominated by split reciprocal curves. Their unbounded gonality is what Offset Gonality Theorem 1 requires. A first session should try to prove a no-go for (RD$_f$). Nothing in the ledger excludes it.

**Positive construction 2026-12-20, [Square Sections](Wall-Square-Sections.md) [proof-review].**
- §§1–3, 8. From a polynomial and fixed rational shifts, recover a conic crossing even when there is no linear relation among the radicals and their inverses. Totally positive $S_N$ families occur for $N=k2^k$. Tilting the ellipse and adding $s^2=x$ gives degree $2N$ and a necessary three-index term in the unique relation for the specified poles. [64 crossings](scripts/WALL_square_sections.py) and [128 crossings](scripts/WALL_square_tilt.py) [exact].
- §§4–5. There is a second use of reciprocal drawings besides (RD$_f$). From any totally real $f$ of degree $D$, construct totally positive $S_N$ auxiliary polynomials with the same prescribed squares and degree $N=k2^k$ at $k=2^{D-1}$. A root $x$ carries $v(T)^2=x-T\bmod f$ over its own field after translation. Obtaining $D$ distinct such $x$ in $P$ draws the input by RS. Their unique relation in (1) can be forced to involve the product of all $k$ radicals, beyond the ellipse test on these data. The degree increases to $2^{264}$ already at $D=9$. The auxiliary roots are **not** acquired by this reduction.
- The unbounded product target of §9 is answered below. Acquiring the auxiliary roots for the supplied $f$ is still open.

**2026-12-20, [Double Offsets](Wall-Double-Offsets.md) [proof-review].**
- §§1–3. For $3\le k\le e=m2^m<k2^k$ two guarded offsets give totally positive $S_N$ inputs with $N=k2^k e$. In the prescribed pole space the unique relation requires **all $k+1$ radicals** together. Recover both drawings from the polynomial and the fixed first shifts. [512 signed crossings](scripts/WALL_double_offsets_out.json) [exact], including the rank after dropping the full product.
- §§4–5. In the ordinary trace norm with the hidden roots translated left of all poles, one pole excludes every matching-degree plane partner on these lifts ($k\ge3$ and all visible terms present). Moving the certificate to a plane ordinate $V$ gives a genuine partner with $v(T)^2=V-T\bmod f$, but its only direction at infinity is real. Rational-base offsets cannot draw that positive-genus plane curve.
- §6. Every rational-base offset image field itself has an elementary abelian 2-group of individually available deck transformations with rational quotient. An orbit of size $\ge9$ on the branch values excludes such a quotient on either square-witness curve. Thus **no birational model** of the trace curve or $C_f$ can be drawn this way while a root is missing, even without $A_D$.
- The proposed higher-cover test of §8 is decided below for the indicated toolkit bases.

**2026-12-21, [Nearby Poles](Wall-Nearby-Poles.md) [proof-review].**
- §§1–4. Two offset curves with nearby cubic poles acquire any real degree-$n$ generator from **$n-3$ simultaneous positive definite square forms**. This removes the lower-degree hypothesis and the odd-degree exception in Moving Line. The placement needs at most one real quadratic after linear algebra. A positive definite orbit in Certificate P(b) now needs $D-3$ conjugates. The sufficient counts of finite solvable linear shifts are $3D-10$ in general and $D-2$ for all-real shifts.
- §5. [Exact tests](scripts/WALL_nearby_poles.py) [exact] include a crossing where neither pole admits any real line direction, a totally real control and two failed placements before the successful closer one. These test the construction in known degrees.
- §6. A single offset curve cannot cover either square curve of a totally real input while a root is missing, at **any** map degree, for rational bases with slope of degree at most five or monomial up to projective changes. This includes the sextic graph. Isolated intersections and other curves on $S_f$ remain available.
- **Next positive target.** Supply the simultaneous forms for the input. After the first square of Moving Line §3, $n-4$ further forms at that generator would suffice. Seek individual arithmetic points or use (RD$_f$) on a nonlinear form curve. A separate way to reduce the demand by one more form is the two projective plane tests in Nearby Poles §7. Choosing the poles and coordinate directions to satisfy both is open. Do not replace either task with a field census.

**2026-12-21, [Reciprocal Lift](Wall-Reciprocal-Lift.md) [proof-review].**
- For every totally real input of degree $n\ge9$, §4 constructs a generator with the first square and a single orbit of $k=n-4$ further forms $s^2+t_j$ in odd degree, $k=n-3$ in even degree. The shifts are positive roots of a smaller totally real equation with group $S_k$ even over the target splitting field. The product of the forms at $s$ is a square up to a scalar, and all individual norms have the required square class. This does **not** give the individual squares.
- A single nonempty proper subproduct square up to scalar over the joint field gives every witness by permutation and odd parity. For $A_n$ or $S_n$, §6 tests this by one factorization over the ground field. [Preparation](scripts/WALL_reciprocal_lift.py) and [test and witness recovery](scripts/WALL_orbit_test.py) [exact] passed their controls. §5 proves dense failures for every fixed input, even with all the norm conditions.
- **Next positive target.** Force the two equal-degree factors of §6 for the given input. In (10) vary $u$ in its algebra and the constant of $R$, keeping $H=Z^{n\bmod2}h^2$. The inverse construction uses a monic cubic or quartic $L$, with the constraint that $D$ still come from this input. A successful rule for totally real $S_n$ inputs would recurse only on the smaller $S_k$ polynomial. No general success yet.
- **Audit correction 2026-12-21 ([Audit-Reciprocal-Lift-4](Audit-Reciprocal-Lift-4.md), [proof-review]).** (8) is a degree-$k$ point on $C_D$. For fixed $u$ only finitely many $R(0)$ succeed (Lazarsfeld + Frey), so varying the constant of $R$ at fixed $u$ is a finite census. The target above is the §0.3 target with a relaxed shift field, not a smaller break. Only joint variation of generator and helper remains.
- §§1–3 exclude smooth (RD$_f$) for $n\ge26$ and splitting group other than a 2-group, for any number of slots and any map degree. The same holds for morphisms on a whole geometrically integral singular section. A map on the normalization that separates branches needs (4). Reducible components and isolated arithmetic choices have separate scope.

**2026-12-21, [Joint Witness](Wall-Joint-Witness.md) [proof-review].**
- For $n\ge15$, even allowing $u$ to be an arbitrary rational function of the input coefficients in each power-basis entry, a new shift and projective witness need degree at least $2^{\lceil n/2\rceil-4}\ge n$ over the generic coefficients. This rules out forcing (8) by such a formula. It does not rely on (10).
- For $n\ge15$ any finite list of algebraic rules giving finitely many candidates $(u,G)$ over a fixed number field succeeds only on a thin set, even on rational inputs with fixed algebraic constants and factorization allowed. This leaves open unbounded arithmetic choices for each input. For a fixed input a rational family with joint witness degree $\le k$ can vary the generator in at most $4+\lfloor\log_2 k\rfloor$ independent parameters.
- **Retire the formula search above.** The remaining exception is arithmetic. A construction must explain how it obtains choices outside the finite lists just excluded, or use a different mechanism. Neither thinness nor the dimension bound rules out success on every input by such a method.
- [Second audit](Audit-Reciprocal-Lift-Second.md) [proof-audited], independent session in the same model family. Reciprocal Lift Theorems 1, 4 and 5 and Nearby Poles Theorem 1 pass. The new argument in §§3–4 [proof-review] descends (8) to (9) without the alternating-group assumption and proves finite pair successes per generator.

**2026-12-21, [Elliptic Shifts](Wall-Elliptic-Shifts.md) [proof-review].**
- §§1–2 supply **two** distinct rational shifts $A,B>0$ with $Y=s^2,Y+A,Y+B$ square in the given $S_n$ field, $Y$ primitive and its conjugates dense in the positive orthant. This uses rank parity on four twists and the December 19 number-field Sha finiteness preprint cited there. No bounded formula or smaller-field point is assumed. The remaining demand in Nearby Poles is $n-5$ simultaneous forms.
- §§3–5 keep those witnesses while choosing $k=n-5$ for $n\ge10$, $k=5$ for $n=9$. With $J$ generated by one positive shift $t$ of the smaller equation, $d=t^{n\bmod2}(Y+t)$ defines an everywhere unramified quadratic character of $KJ$, split at any prescribed finite set. Both norms are squares. Its vanishing on the quotient (9) suffices once the helper roots are obtained. The arithmetic at all finite places and the congruence construction of §7 also work without the rank input using the earlier one-form counts.
- §6 gives a second route independent of the preprint. Two separate equations of degree at most $\lceil n/2\rceil+1$ suffice if the two unramified characters agree after pullback. [Exact controls](scripts/WALL_elliptic_shifts.py) [exact] test the formulas.
- **Open positive step.** Force the character to vanish or construct the needed projective square. The split primes must be chosen **before** the field $J$ is known. Vary the generator as well as the helper. A degree above eight for either helper still requires a smaller totally real readout. No general root acquired.

**2026-12-21, [Cusp Engines](Wall-Cusp-Engines.md) [proof-review], Codex proposals assessed.**
- Theorem C: a new derivative engine; the bounding box reads the sign changes of $\sum\lambda_j(\dots)^{-3/2}$.
- Theorem T (power-class transfer): every radical-type single-point engine over $P$ imposes only power-class coincidences on its radicand values. So cusp extraction and the exp, sine and power bases do **not** weaken the simultaneous-square demand above. Multiplicative dependence is (B-ar). The $P_4$ common-kernel case is proved, but it is a bottom rung; gonality $\ge2^{k-1}$ blocks octic fibrations for $k\ge5$. Auxiliary covers reduce to the R5 tower loop.
- No change to the next positive target above.

**2026-12-21, [Joint Variety](Wall-Joint-Variety.md) [proof-review], on the §4 target.**
- The solutions are rational points of one fixed variety per input field: $X_{n,m}:\ w_{ij}^2=Y_i+z_j$, a Kummer cover of the $K_{n,m}$ arrangement. Projective witnesses give $X/N_h$; a varying helper field gives the quotient by $S_k$. Theorem B: $X_{n,m}$ is of general type iff $\min(n,m)\ge4$, and $X/N_h$ iff $n\ge5$. The proof is an exact $X_{4,4}$ certificate plus Viehweg/Kollár induction. Theorem C: the $S_k$ quotients are of general type for $n\ge n_0$ (projective $n_0=2k+3$, $k\le12$) and uniruled for $k>g$. [Checks](scripts/WALL_joint_variety.py) [exact].
- Decided, unconditional, weaker than the wall (§0.1): no covering family of rational, genus-$\le1$ or abelian solutions. So Theorem 1's abelian-fibration mechanism does not give a fourth form, rational or helper, honest or projective, with a fixed helper field, nor with the helper varying in the certified range. Points stay possible.
- **Not decided:** the open step itself, projective with $k=n-5$. It lies in the window $(n-3)/2<k\le g(D_Y)$, where polynomial test divisors fail (LP optimum $<1$ for $9\le n\le20$). The new break point is geometric: is $X_{n,n-2}/(N_h\rtimes S_{n-5})$ of general type? Try a relative-theta divisor on ${\rm Sym}^kD_Y$. The other option is a G0-type classification of genus-$\le1$ curves on $X_{n,4}$ off the degenerate locus.

**2026-12-21, [Joint Families](Wall-Joint-Families.md) [proof-review], continuing Joint Variety at its break point.**
- Fibre the helper-varying variety over the honest columns: $X_{n,r_0+k}/(N_h\rtimes S_k)\dashrightarrow X_{n,r_0}$, with fibre ${\rm Sym}^kD_Y$. Lemma 1: $\kappa(X_{n,3})=1$, with Iitaka fibration the cross-ratio $\lambda$ ($t=1$ certificate [exact]).
- Theorem U: for $r_0\ge3$, uniruled iff $k\ge g(D_Y)+1$. Theorem E: for $r_0=3$, no covering family of genus-$\le1$ curves when $k\le\min(g-1,2^{n-2}-n)$. The proof uses the abelian fibres of $\lambda$, row collisions with a Picard–Lefschetz bound on the trace, and function-field Mordell–Lang. Theorem G: with $r_0\ge4$, general type for all $k\le g-1$. [Checks](scripts/WALL_joint_families.py) [exact].
- Decided, unconditional, weaker than the wall (§0.1). The open step ($k=n-5$) has no rational, elliptic, or elliptic-containing abelian family of solutions. This is the family exclusion Joint Variety could not reach in the window. General type at $r_0=3$ is still open: $\kappa\ge k+1$, and $\ge\dim-4$ under $C^+_{n,m}$ (citation to check).
- **Drift stop.** The family side of the step is closed except for $\kappa=0$ families without elliptic curves. Do not continue Kodaira-dimension refinements. What remains is individual degree-$k$ points on $D_Y$ as $Y$ moves in the Mordell–Weil set of Elliptic Shifts §2, a (B-ar)-type demand. A new attempt must name an arithmetic mechanism first.

**2026-12-21, [Ampleness Ladder](Wall-Ampleness-Ladder.md), at Jason's question ("attack $\mathbb Q^{\rm solv}$ ample, or find the weaker sufficient version?").**
- **Verdict: neither, as posed.** The weaker-version question is already settled (§1 there, bookkeeping only). The order-free chain is
  $\mathbb Q^{\rm ab}$ ample ⇒ $\mathbb Q^{\rm solv}$ ample ⇒ (A4) $\alpha-z\in\mathbb Q^{\rm solv}(\alpha)^{\times2}$ for infinitely many
  $z\in\mathbb Q^{\rm solv}$ ⇒ (A5) $3D-7$ such $z$ ⇒ wall. Over $P$ itself the analogue is equivalent to the wall (Theorem P). The form the
  recent sessions use is **inductive**: IH$(<n)$ plus (CV$_K$), one vanishing unramified character among the Elliptic Shifts preparations,
  gives degree $n$. It needs number fields only and uses the toolkit. (A2) is order-free and may be strictly harder than the wall. Do not
  spend sessions on further sufficient-condition variants (§0.1).
- **Decided, unconditional, scoped (Prop. SP, `[proof-review]`).** For group $\supseteq A_D$, $D\ge6$, $C_f$ is not dominated over $\bar{\mathbb Q}$
  by any modular, quaternionic Shimura or Fermat curve. The proof uses the factor $J(H_I)$, $|I|=6$, which has End $=\mathbb Z$ (Zarhin),
  against the ${\rm GL}_2$/CM structure of those Jacobians. So the Heegner mechanism (Çiperiani–Wiles, the only unconditional source of
  solvable points on a class of positive-genus curves) cannot supply $C_f(\mathbb Q^{\rm solv})$. Together with S98.1 (local conditions
  void) and Offset Gonality (low-degree fibres), every known mechanism for ampleness-type points is blocked on $C_f$.
- *(2026-12-22: premise superseded by Governing Field Theorem GF; re-read in Wall-Review-2026-12-22 §6.1.)*
- **Recommendation (assessment, for Jason's decision).** Keep the §4 target (Elliptic Shifts open step). Attack it as an arithmetic-statistics
  existence problem with a named mechanism: a **governing field** for the character as the helper varies. Its pre-registered failure is a no-go
  for that method. Elliptic Shifts Theorem 1 may be used (Jason's rule: an external result with a Lean proof is usable).
  The Sha input has an **external Lean proof**. In openai/math (commit 25d68c0), `lean/OAI/NumberTheory/ShaAV/Comparator.lean` proves `finite_tateShafarevich` for every abelian variety over every number field (full Sha). The definitions match the statement-only `lean/ComparatorChallenges/ShaAV.lean` word for word. A text audit of the 5,640-module import closure (only Lean and upstream Mathlib outside it) finds no `sorry`, no `axiom`, no `native_decide` and no kernel bypass (`scripts/EXT_lean_closure_audit.py`). Not yet kernel-checked here (`#print axioms` after a build). (Correction 2026-12-22: an earlier same-day entry read only the comparator files and wrongly called it conditional.) Cheap first test: families at $r_0\le2$ (Joint Families §7, still open).

**2026-12-22, [Governing Field](Wall-Governing-Field.md) [proof-review], the Ampleness Ladder mechanism tested.**
- Lemma 1: at a fixed generator the honest, projective and two-orbit tests all fail at the generic point of the $u$-line, even over $\bar{\mathbb Q}$ ([checks](scripts/WALL_governing_field.py) [exact]).
- Theorem GF: on any irreducible parameter family $Z$, either the test holds generically on $Z$ or its successes are thin. **Decided, unconditional, weaker than the wall (§0.1):** governing fields, Chebotarev and density methods cannot find a preparation except on a family with identically vanishing character. At a fixed generator they find none. GF3 extends this to Mordell–Weil coset rules (citation to check).
- Surviving families have moving-generator dimension $1\le r\le4+\log_2k$. Prop. F: over $\bar{\mathbb Q}(\Gamma)$ the obstruction is a 2-torsion class on the helper curve $\Gamma'$, locally constant in families (Lemma R). **New break point (§4.4 there):** can that class vanish for a genus-$\le1$ base with a moving square generator? First test: can $g(\Gamma')=0$?

**Housekeeping (done 2026-12-19; see front 4 and CLAIMS, Dependent Crossings row).** Rerun the three checks of `Wall-Dependent-Crossings.md` §9
(`scripts/WALL_dependent_crossings.py`, `scripts/WALL_dependent_crossings.gp`, `scripts/WALL_recover_crossing.gp`). The
interrupted session patched the Python script last and never reran them. Record the result in front 4 and CLAIMS. Do not
extend the note.
---

## 1. The wall and one new normal form

### 1.1 Working form

For $F\in\{M,M_8,P\}$: **(MS-C)/PRC.** Every geometrically integral curve over $F$ with a smooth
real point has an $F$-point (S91.2). By Belyi (S104.1) it suffices to treat 3-point covers
$C\to\mathbb P^1$ defined over number fields inside $F$. The real points of their fibres over
$F$-points of $\mathbb P^1$ must lie in $F$. (S104.1 is stated for $P$. The same argument should
work for $M$ and $M_8$, since S98.3 holds for every $F$ closed under real trinomial roots; this is
*unchecked*.)

### 1.2 A trinomial step is a real fibre of one tree dessin `[exact]`

Let $x^n+ax+b$ have a root $\beta$ with $ab\ne0$, and put $w=-\beta^{n-1}/a$. Then:

$$-\,w(w-1)^{n-1}=\frac{b^{n-1}}{a^n}=:u,\qquad \beta=\frac{b}{a(w-1)},\qquad
\frac{d}{dw}\,w(w-1)^{n-1}=(w-1)^{n-2}(nw-1).$$

Consequences:
- $F(\beta)=F(w)$, and $\beta$ is real iff $w$ is real (for real $a$, $b$).
- The converse also holds. A root of $w(w-1)^{n-1}=c$ with $c\ne0$ gives, through $v=w-1$ and
  $x=1/v$, a root of the trinomial $x^n-x/c-1/c$.
- $B_n(w)=w(w-1)^{n-1}$ is a genus-0 Belyi polynomial with critical values $0$,
  $c_n=\frac1n\big(\frac{1-n}{n}\big)^{n-1}$ and $\infty$.
- Its passport is $[n]$ over $\infty$, $[1,n-1]$ over $0$, and $[2,1^{n-2}]$ over $c_n$. So it is a
  tree dessin $T_n$.

Script: `scripts/WALL_shabat_check.py` checks the identities for $n=3,\dots,12$.

**So $M$ is the closure of $L$ under real fibres of the single sequence of dessins $T_n$.** (The cases
$ab=0$ and the normalisation are radicals, which $L$ already has.) With 1.1, the wall for $M$ becomes
a statement about dessins alone:

> closure under real fibres of the tree dessins $T_n$ forces closure under real fibres of every dessin
> defined over the field.

$M_8$ and $P$ add finitely many further shapes per step. The digest-07 normal form
$Z^n-tZ+t$ is the same fact in another chart. What is new here is reading it as a dessin, which is
what makes §3 A2 a finite computation.

---

## 2. What kind of proof is possible: the uniformity ladder

### 2.1 Audit of the meta-walls: what each one actually rules out

| Meta-wall | Exact scope | Status | Does **not** rule out |
| --- | --- | --- | --- |
| W1, bounded dials (Arya, Route 2; digest 03 §3.5) | one toolkit operation has $\lesssim6$ $P$-dials | theorem-level for single steps | towers of unbounded depth |
| S101.1, dominated locus | bounded-data curve towers dominate a bounded-dimensional locus of $M_g$ | *unchecked*, standard | towers whose data grows |
| S101.3 / `C1.md` §5 / `SUMMARY.md`, RD | a construction **uniform over the moduli** of degree-$n$ polynomials gives $\mathrm{RD}(n)\le\max(4,m)$ | the implication is `[proof]`; the obstruction is **conditional** on $\mathrm{RD}(n)$ being unbounded, and no $n$ with $\mathrm{RD}(n)>1$ is known | constructions uniform only along one curve; pointwise proofs that use number-field arithmetic. **Update 2026-12-18 (`Wall-Arith.md`):** by generic-point transfer it *does* rule out, conditionally, every pointwise proof that also works over purely transcendental bases (L2-agnostic) |
| W3, self-reduction (S89.4) | uniform constructions restate the problem over a function field | a description, not an obstruction | anything: a function-field problem can be easier |
| S98 (Route 5), S41.2 | no soft invariant can disprove; $L$ and $P$ are not Hilbertian | `[proof-review]` | arithmetic proofs; disproofs by non-density |
| decisive curves (`decisive-curves.md`) | restricted towers and moving families: rational or elliptic families excluded; $24217\mid N(N-1)$ | `[proof-review][exact]` | unrestricted towers |

**Conclusion: no theorem in the ledger rules out a proof of the wall.** What the ledger rules out, at
most conditionally, is a proof that is uniform over the moduli of polynomials.

### 2.2 The ladder

- **L0, uniform over moduli.** One construction for the generic degree-$n$ polynomial. It would give
  $\mathrm{RD}(n)\le4$ for all $n$, because trinomial roots are 1-parameter functions (§1.2).
  **Off-limits** in practice.
- **L1, uniform along one curve.** For each curve $C\to\mathbb P^1$ (or each 1-parameter family of
  polynomials) there is one tower of real trinomial steps (plus degree $\le8$ steps for $M_8$ and
  $P$) over $k(t)$ whose real branch contains $k(C)$. The choices may differ from curve to curve.
  - RD says nothing here, since the transcendence degree is 1.
  - W3 says L1 is the wall again, over the field $k(t)$ with an ordering. That is true, but the
    function-field version has geometry (monodromy, real topology, Riemann existence) that the
    number-field version lacks.
  - **This is the most uniform kind of proof that nothing excludes, and it is untested.** The
    ledger's Routes 1–7 were L0, single steps, restricted families, or fixed-degree targets.
- **L2, pointwise.** The wall itself. The only known model is Pop's proof that $\mathbb Q^{tr}$ is PRC
  (Moret-Bailly plus a local condition at $\infty$). For $P$ the condition "residue field in $P$" is
  not local, and every local invariant is void on fields containing $L$ (S98.1). So an L2 proof needs
  a new arithmetic input.

---

## 3. The wall map: nodes, their relation to the wall, and first tests

Each node is a uniform statement. Columns: what it is, its relation to the wall, and the first test.
Statuses are as of 2026-12-17.

> **Status update 2026-12-18 (`Wall-L1.md`).**
> - **A0 settled** `[proof-review]`. Specialisation has no exceptional set: Lemma B shows that the Puiseux coefficients of a
>   real tower at any $F$-point lie in $F$. The prescribed-$t_K$ subtlety is gone.
> - **Scoped negative:** a tower anchored at $t_K^\pm$ is exactly as hard as $\theta$ itself (Cor. A.3).
> - **A1 done:** no source found.
> - **A2 and A3 recast** as henselianity:
>   - $A_\mathbb C\iff\mathbb C(t)^h\subseteq T_\mathbb C$;
>   - $A_\mathbb R$ at a point $\iff$ every real algebraic power series is reachable;
>   - new node **H**$(F)$: $T_{0^+}(F(t))=\mathrm{PS}_{\rm alg}(F)$. The inclusion $\subseteq$ is proved.
> - The A2 GAP test is not GAP-only (it needs explicit models), so it was not run.
> - **New node A5 (radius)**, the break point of L1: a lower bound for the interval on which a tower representing a germ
>   stays real. **H**$(F)$ + A5 $\Rightarrow$ the wall for $F$.
> - **Theorem D** (shape-preserving degeneration, merged from the parallel session): any tower reaching an $F$-point
>   specialises there to a constant tower of the same shape, wherever it is anchored. So H + A5 can prove that towers
>   exist but never makes them cheaper. Prop. S: $A_\omega(L)\iff$ wall $\wedge$ **H**$(\mathbb R_{\rm alg})$, whereas
>   **H**$(M)$ does not contain the wall. **Next: A5; B1 if A5 stalls.** (A first draft that closed L1 and demoted
>   A2/A3 is withdrawn; see `Wall-L1.md` §6.)

> **Status update 2026-12-18, later (`Wall-A5.md`).** A5 is **recast** `[proof-review]`. The orderings of $F(t)$ over
> $[a,b]$ form a compact space of cuts, and the reachable set of a branch is open. So radius $\iff$ a finite cover by towers
> $\iff$ an $F$-point on a semialgebraic tower-data set $W_\sigma(y)$ (Theorem C).
> - Over real closed constants, radius follows from **H**$(\mathbb R)$ by compactness (C1).
> - Over $F$ the residue is arithmetic: W3 made explicit (C2).
> - Hence L1 = path 1 (P-tame maps, `FRONTS/trinomial-and-PRC.md` §4.4) on data sets, plus **H**$(\mathbb R)$. This is the §5
>   row "reduces to W3", scoped to fixed-shape first-order towers and with special families not excluded.
> - B1 is already covered by `P5prime.md` §§0–1.

> **Status update 2026-12-18, latest (`Wall-Arith.md`).** The RD meta-wall reaches into L2 `[proof-review]`.
> - **Theorem 1 (generic-point transfer):** a real root of $f_{c^0}$ in $\mathcal T(F_0(c^0))$, with $c^0$ generic, is a
>   local L0 construction on a neighbourhood of $c^0$.
> - **Theorem 3:** the wall over $F_0(c^0)$ implies $\mathrm{RD}(n)\le1$ ($M$), resp. $\le4$ ($M_8$). Conditionally on RD
>   unbounded, every **base-agnostic** proof is excluded, including first-order proofs from the closure axioms and the
>   whole L1 apparatus.
> - **L2 splits.** L2-agnostic proofs are excluded conditionally. L2-arithmetic proofs, which must use isolated real
>   places, Belyi, or global-field existence theorems, are the only class left.
> - **New node N1** (real casus irreducibilis for trinomials over function fields) would make this unconditional for $M$.
>   It reduces to (N1-key), the decisive curves over real function fields.
> - **Next:** N1-key, or the L2-arithmetic inventory.

> **Status update 2026-12-18, latest+1 (`Wall-Ladder.md`).** The one-variable nodes are **not** untouched by RD `[proof-review]`.
> - **Theorem E:** $A_\mathbb C(\mathbb C)$ (A2 as stated) $\Rightarrow\mathrm{RD}\equiv1$. Step-up: $\overline{K(c_{\le j})}\cong\mathbb C$ by Steinitz, so
>   one-variable completeness climbs one variable at a time. **H**$(\mathbb R)$, $A_\omega(\mathbb R)$ and (TH) imply $A_\mathbb C(\mathbb C)$.
>   Conditionally on RD unbounded, all of them are false.
> - The versions with algebraic constants ($A_\mathbb C(\overline{\mathbb Q})$, **H**$(\mathbb R_{\rm alg})$, **H**$(M)$) are bottom rungs. Some rung
>   below $n_0$ fails (conditionally), so a proof of a bottom rung must be arithmetic. **No geometric node is left on the map.**
> - **Theorem L:** $W^{(n)}\iff W^{(0)}\wedge A^{(0)}\wedge\dots\wedge A^{(n-1)}$. Here $W^{(n)}$ is the wall over a generic base of dim $n$, and
>   $A^{(j)}$ is the one-variable wall over an archimedean real closed field of tr.deg $j$. N1 for quintics forces a failure
>   at rung $\le2$, or for a pencil over $R_2$.
> - **Next:** one unconditionally failing rung (a real casus irreducibilis over $R(t)$), or Belyi as the arithmetic input
>   for the bottom rung $A_\mathbb C(\overline{\mathbb Q})$.

> **Status update 2026-12-18, latest+2 (`Wall-Complex.md`).** The wall **factors** `[proof-review]`:
> $M=\mathbb R_{\rm alg}\iff W_\mathbb C\wedge\mathrm{CRT}(M)$.
> - $W_\mathbb C$: the iterated complex trinomial closure of $\mathbb Q$ is $\overline{\mathbb Q}$. It is order-free and necessary,
>   implied by "$\mathbb Q^{\rm solv}$ PAC", and RD-excluded over generic bases, so it is arithmetic. First open case:
>   $A_6/S_6$ sextics.
> - $\mathrm{CRT}(M)$: $M(i)$ is closed under complex trinomial roots. It is a single-step closure node, **not excluded by RD or
>   the ladder**. $\mathrm{CRT}_5$ contains the totally real quintic case. Base-agnostic CRT $\Rightarrow\neg$N1$_5$.
> - Disproof filter: an order-free obstruction would refute $\mathbb Q^{\rm solv}$ PAC, so a disproof must refute $\mathrm{CRT}(M)$.
> - **Next:** $\mathrm{CRT}_5$ over a generic real closed base; outreach on $W_\mathbb C$.

> **Status update 2026-12-18, latest+3 (`Wall-Isaacs.md`).** The decisive-curve theorem extends from totally real targets to
> **every** real target $\theta$ in which every nonsolvable real subfield has $\ge4$ real embeddings ($m(\theta)\ge4$:
> complex conjugation has $\ge4$ fixed cosets) `[proof-review]`.
> - **Theorem I:** then every $\mathcal T_M$-tower reaching $\theta$, over any real base, contains an imprimitive trinomial step of the
>   labelled-block form $h\cdot N_{E'/E_j}(g_0)$, with $r$ even and exactly one block holding real roots (two of them).
> - **Lemma 2:** for $\mathrm{CRT}_n$ data, $m\ge5$ and $q_{\min}=n^2$. For $n=5$: $m=5$, $q\ge25$, decisive degree $\ge50$ `[exact]`
>   (`scripts/WALL_isaacs_fixedpoints.py`).
> - **This corrects `Wall-Complex.md` Remark 4.2.** $\mathrm{CRT}_5$ is decisive-hard in a single step and has the same break point
>   (N1-key) as the totally real quintic. CRT is not RD-excluded, but it is Isaacs-structured.
> - Targets with $m\le3$ (sextics with 2 or 4 real roots, real-data $\mathrm{CRT}_6$) need no decisive step. Their difficulty is
>   arithmetic (W3).
> - **Next:** N1-key, which is now the common break point of both first cases. Look for a base-specific invariant that forbids
>   sign-admissible block points with $\ge4$ stable blocks.

> **Status update 2026-12-18, latest+4 (`Wall-Sym.md`).** The target class of the wall shrinks to **totally real
> $S_d$-polynomials over $\mathbb Q$** `[proof-review]`, using cited published theorems (GJR17 Props 12.4, 13.3; JR18 Lemma 3.3).
> - **Theorem S:** every field between $\mathbb Q^{\rm tr}_{\rm symm}$ (compositum of totally real $S_d$-Galois extensions of
>   $\mathbb Q$) and $\mathbb Q^{\rm tr}$ is PRC. Hilbert irreducibility plus archimedean density supplies the GJR hypothesis.
> - **Theorem S′:** for $F$ closed under real trinomial roots, $F=\mathbb R_{\rm alg}\iff$ every totally real $S_d$-polynomial
>   over $\mathbb Q$ has one root in $F$ $\iff$ every $\mathbb Q$-family with $S_d$ monodromy and a totally real fibre has
>   infinitely many rational members with a root in $F$. Lemma P (algebraic extensions of PRC fields are PRC) is now proved.
> - **Cor. S3:** for any $m$, degrees $d\ge m$ suffice. The wall has no first open degree. Cor. S2: the same holds for $W_\mathbb C$
>   with all $S_d$-polynomials over $\mathbb Q$.
> - Consequences: non-symmetric targets ($A_n$, $\mathrm{PSL}_2(8)$, $\mathrm{PSp}_4(3)$) and number-field bases are off the
>   critical path. Disproof shape: a $\mathbb Q$-family of totally real $S_d$-fields cofinitely missed on an interval. The L2
>   inventory item of `Wall-Arith.md` §6 is done: the global-field existence theorem gives a target reduction, not a construction.
> - **Next:** exploit the freedom in S′(4), "infinitely many members", which sits between L1 and pointwise. N1-key is unchanged.

> **Status update 2026-12-18, latest+5 (`Wall-Members.md`).** The S′(4) freedom is **not** a middle ground `[proof-review]`.
> - **Theorem S″:** "infinitely many members" is equivalent to "one member" per family. The reparametrisation $T=t_0+\varepsilon s^2$
>   turns a family with finitely many hit members into one with none. Disproof shape: a $\mathbb Q$-family **entirely** missed.
> - **Lemma R:** every curve over $K\subseteq\mathbb R$ with a real oval is the root curve of a family in $\mathcal H_K$ with its zero fibre on
>   that oval. So choosing members is choosing $F$-points of curves, which is the freedom (MS-C) already has.
> - **Theorem R:** over $K=\mathbb Q(c^0)$ with $c^0$ generic, "every family has a hit member" puts the root of $f_{c^0}$ in $\mathcal T_M(K)$, through
>   the twisted trinomial curve. Hence $\mathrm{RD}(n)\le1$. Base-agnostic member-selection proofs are excluded conditionally,
>   even when the members depend on the base. Linear-in-$T$ families do not transfer, but they are hit for free.
> - **Next:** Lead S is closed except for outreach. The remaining unconditional node is N1, smallest rung $A^{(0)}$ (one variable
>   over $\mathbb R_{\rm alg}$). It needs a property of tower curves that no sign-admissible multisection of the decisive surface has.

> **Status update 2026-12-18, latest+6 (`Wall-Twist.md`).** N1-key is **restated without the target** `[proof-review]`.
> - **Theorem T:** decisive curves are twists of fixed curves $W_\Pi=X_n/B_\Pi$ over $\mathbb Q$, so the family is isotrivial. This corrects the
>   "non-isotrivial" in `Wall-Arith.md` §5. Every decisive step is a sign-admissible specialisation of the fixed $S_q$-cover $W_\Pi\to Y_\Pi$.
> - **Theorem Y:** $\mathcal T_M(E)$ is 4-real-free iff no intermediate field has a decisive point on any $Y_\Pi$ (statement (Y-av)$_E$).
>   (Y-av)$_{R(t)}$ gives N1 for all 4-real targets at once. (Y-av)$_\mathbb Q$ implies that the wall is false.
> - **Cor. Y2 (unconditional):** (Y-av) fails over $k(Y_\Pi)$: one real trinomial step reaches a totally real $S_q$ element. So N1 is not a property
>   of function fields of real curves; local and fixed-point invariants are also excluded. The property needed is reachability from $R(t)$.
> - **Next:** (Y-av)$_{R(u)}$ at depth 1. Is the real quadratic factorisation of $Z^{2q}-uZ+u$ (equivalently, for $q=5$, the real parts of all
>   its nonreal roots) reachable over $R(u)$? These are silent targets, so Theorem I says nothing about them.

> **Status update 2026-12-19, latest+7 (`Wall-BaseChange.md`, `Wall-RD.md`).** Silentness is **base-dependent** `[proof-review]`.
> - **Lemma 1:** Theorem I applies over any reachable base $E_*\subseteq\mathcal T_M(E)$, so silentness is measured by $m^*=\sup_{E_*}m(\theta/E_*)$.
> - **Theorem B:** $(S_{2k},c)$ with $c$ fixed-point-free is 4-real for all $k\ge4$. This is `[exact]` for $k=4,5,6$ (GAP; $m=4$,
>   $q_{\min}=15$ at $k=4$) and a paper proof for $k\ge7$. It fails at $k=3$.
> - Hence real-data CRT for $S_n$ trinomials with $\ge8$ nonreal roots is decisive-hard. For $Z^{10}-uZ+u$ over $R(u)$, **one**
>   $\operatorname{Re}z_k$ in $\mathcal T_M(R(u))$ refutes (Y-av)$_{R(u)}$. The latest+6 label "silent target, RD type" is superseded. The
>   MO-draft question sits on the (Y-av) break point, not on an RD residue.
> - **Wall-RD (Jason's question):** RD-unbounded hypotheses give no membership statement over $\mathbb Q$. They give non-closure
>   over transcendental bases, method exclusions, the ladder dichotomy, and **Theorem W**: a single construction valid on a
>   Zariski-dense set of rational degree-$n$ polynomials gives $\mathrm{RD}(n)\le1$ unconditionally. So a true wall is Zariski-wild.
> - **Next:** unchanged break point, (Y-av)$_{R(t)}$. Open uniform question (IDEAS Lead I): is the silent core ($m^*\le3$)
>   exactly what is reachable without a decisive step?

> **Status update 2026-12-19, latest+8 (`Wall-Review-2026-12-19.md`).** A review of the eleven Wall sessions, plus an audit.
> - **Audit:** Theorem I, Theorem B ($k\ge7$) and Cor. Y2 are sound (`[proof-audited]`, independent session of the same model family).
> - **Gap:** $\mathcal T_M(\mathbb Q)=M$ (`Wall-Arith.md` §0) is unproved. Exclusions are unaffected; membership claims must use
>   $\mathcal T_M^{L}$.
> - **Verdict:** four unconditional gains (Thm I, Wall-Sym, Cor. Y2, Thm W). About half of the output is RD-conditional. Since
>   latest+3, reformulation drift (§0.1). The map is frozen.
> - **Next (revised the same day after Jason's reply):**
>   - Outreach is **withdrawn**: it hands the work to someone else.
>   - (B-ord) (Y-av)$_{R(t)}$ is a **methods** node. Neither outcome decides the wall over $\mathbb Q$.
>   - **Main line R5:** attack (B-ar) directly by finding a measure that strictly drops around the W3 loop (`Wall-Review` §3 R5).
>   - Companions: R3, the consolidated audited write-up. R4, the constructive (B-ord) attack, is a side line only.

> **Status update 2026-12-19, latest+9 (`Wall-Loop.md`), R5 session 1.** The W3 loop is written with exact degrees
> (`scripts/WALL_loop_numbers.py` `[exact]`). Results are `[proof-review]`.
> - **Measures:** degree, $m$ and the 2-part do not decrease. Degree drops only at $D\le5$, since gon$(T_D)\ge(D-2)!/2>D$ for $D\ge6$
>   (Lazarsfeld), and decisive gonality is $\ge6$ unlabelled and $\ge630$ labelled at $d=5$. What drops in every known case is the
>   monodromy of the auxiliary pencil.
> - **Theorem K (Klein boundary, unconditional):** for $D\ge6$, a Galois-stable pencil on $T_f$ over $kL$ has nonsolvable monodromy, and
>   an $A_D$-equivariant descent stops at genus $\ge1+D!/168$. Bring–Jerrard is the $D=5$ stable icosahedral pencil, so it has no analogue
>   for $D\ge6$. Lemma K.4: every solvable pencil factors equivariantly (primitive or floor case). The same holds for decisive curves with
>   labels $A_d$, $d\ge6$.
> - **New, strictly smaller break point (GP):** non-stable solvable pencils over $kL$ with a real arc. **Next:** the (GP$_6$) GAP test
>   (one session, pre-registered stop), then the uniform Riemann–Hurwitz attempt on primitive solvable pencils (`Wall-Loop.md` §6).

> **Status update 2026-12-19, latest+10 (`Wall-Loop2.md`), R5 session 2.** (GP) is shrunk by decided exclusions `[proof-review]`.
> - **Lemma O:** a pencil, or any subfield, descending to $k^{\rm solv}$ is stable or **free** (its stabiliser meets $A_D$ trivially). This strengthens
>   K.3, and the (GP$_6$) test becomes void.
> - **Correction:** (GP) needs solvable *arithmetic* monodromy. Then every intermediate curve descends (Lemma A).
> - **Theorem F:** if the maximal free intermediate curve has genus $\ge1$, then $N_f\subseteq\hat\kappa_Dk^{\rm solv}$. Over $\mathbb Q$ this leaves finitely many targets.
> - **Cor. E2:** the stable segment is pullback type of degree $\le\lfloor42\chi_D\rfloor$. Module type is excluded `[exact]`.
> - **Prop. B / Cor. B1:** the free step is a primitive affine pencil of degree $1+\sqrt{g(Y)}\le n\le168(g(Y)-1)$ for $p\ge173$. Rigid such pencils serve finitely many targets.
> - **New break point (GP$_0'$):** a positive-dimensional family of free primitive affine pencils on one of finitely many fixed curves (or $p\le167$,
>   $k$ unbounded). **Next:** a rigidity attempt for primitive affine families with fixed source, and a small-$p$ literature check.

> **Status update 2026-12-19, latest+11 (`Wall-Loop3.md`), R5 session 3 (full toolkit, §0.2).** Results `[proof-review]`.
> - **§0.2(b) done.** Lemma O, Lemma A and Theorem F hold verbatim for the **section class** $\mathfrak S_D$ (no section $\cong A_D$; a
>   composition-factor class does not work, because Theorem K yields a *subgroup* mapping onto $A_D$). $\mathfrak S_D$ holds every auxiliary the
>   $P$-toolkit builds without $A_D$: degree-$\le8$ engines for $D\ge9$, $S_m$ for $m<D$, Lie type without $A_D$. It is sharp: general $S_n$-pencils
>   ($n\ge D$) always give points. First-$A_D$-step lemma: every $P$-tower meets $A_D$ first in an engine of degree $\ge D$ over an $\mathfrak S_D$-base.
> - Solvability was genuinely used only in Prop. B. **Theorem N:** Neftin–Zieve (arXiv 2403.17167, Thm 1.1) bounds the degree of the free primitive
>   $\mathfrak S_D$-pencil ($D\le n<N_{g(Y)}$, $D\ge7$). **Branch (β) is closed.**
> - Lemma Π + Lemma T: the remaining families are $A_D$-stable, generically free, isotrivial Hurwitz families; fixed-point-free branch cycles force
>   rigidity. New break point **(GP$_0''$)**.
> - **§0.2(a)/(c):** Theorem K$_\delta$ (Cremona finite simple subgroups) extends the Klein boundary to $x^D=$ quadratic ($D\ge7$) and cubic ($D\ge8$).
>   The $P$-escape is points on **non-$A_D$-stable curves** in the Tschirnhaus surface/3-fold, which no Loop-type no-go covers. The 3-fold is Fano iff
>   $D\le7$ and has $K>0$ for $D\ge8$ `[exact]`, so the linear-subspace route works in expected dimension only for $D\le7$.
> - **Next:** (1) the Lemma-T rigidity attempt for (GP$_0''$) using the $A_D$-module $H^0(2K_Y)$; (2) gonality $\ge D$ for curves of genus $\ge2$ on
>   $V_{D-4}$, $D\ge8$ (would extend the no-go to the 3-fold engine).

> **Status update 2026-12-22, latest+12 (`Wall-Tschirnhaus-Stable.md`), R5 line, Loop3 Next (2).** Results `[proof-review]`; checks `[exact]`
> (`scripts/WALL_tschirnhaus_stable.py`).
> - **Lemma 1:** $V_{D-m-1}$ is a **smooth** irreducible complete intersection for every $m<D$, since $\gcd(F,F')\mid Dq-Xq'$ leaves $\ge D-m$ distinct
>   roots. So $K_V=\mathcal O(c_m)$ holds, and by BDELU (Compositio 2017, Thm 1.10) $\operatorname{cov.gon}(V)\ge c_m+2$. This is $\ge D$ from $D=8$ for the
>   surface and from $D=10$ for the 3-fold.
> - **Theorem SR (stable reduction):** Fact 0 acts on the **Hilbert point** $[C]$, not on $\bar{\mathbb Q}(C)$. A curve over an $\mathfrak S_D$-field with a closed
>   $S_D$-invariant property either serves finitely many targets, or is $A_D$-stable, or moves in an $A_D$-stable family covering an $A_D$-stable
>   subvariety of dimension $\ge2$. Rigid non-stable curves serve finitely many targets. This overturns the Loop3 §6 claim that Fact 0 cannot reach non-stable curves.
> - **Theorem Q** ($x^D=$ quadratic, $D\ge8$). For each degree bound $d$, outside finitely many targets: no curve in $V_f$ over an $\mathfrak S_D$-field carries a
>   pencil of degree $<D$ over it. Pencils of degree $\le c_2+1\approx D^2/2$ reduce to (GP$_0''$) on finitely many fixed $A_D$-curves.
> - **Theorem C** ($x^D=$ cubic, $D\ge10$). The same holds, except through $A_D$-stable surfaces $V\cap\{\Phi=0\}$ (invariant $\Phi$, degree $\ge D-3$) that are
>   **not** normal with canonical singularities and are covered by curves of gonality $<D$. **New break point (c$'$)**, strictly smaller than Loop3 (c).
> - Scope: one step; Hilbert-generic fibres; exceptional set finite for each $d$, but not uniform in $d$; $D=7$ ($m=2$) and $D=8,9$ ($m=3$) not covered.
> - **Next on this line:** (c$'$) via an adjoint-ideal $(\mathrm{BVA})$ bound, or Loop3 Next (1) (GP$_0''$) rigidity. Pencils of degree $>c_m+1$ on non-stable
>   curves need a covering invariant that sees monodromy (pre-registered failure: general $S_n$-pencils).

> **Status update 2026-12-22, latest+13 (`Wall-Tschirnhaus-Adjoint.md`), R5 line, TS Next 1 (c$'$).** Results `[proof-review]`; checks `[exact]`
> (`scripts/WALL_tschirnhaus_adjoint.py`).
> - **Lemma A:** the Jacobian ideal of a reduced hypersurface lies in its adjoint ideal (valuative proof: lifted coordinate fields lie in
>   $z^{-k_E}\langle z\partial_z,\partial_w\rangle$).
> - **Classification:** an irreducible $A_D$-stable surface in $V_{D-4}$ is either $S_D$-stable, cut out by a symmetric $\bar\Phi(e_{D-3},\dots,e_D)$, or
>   chiral, in which case its image in $\mathbb P(D-3,\dots,D)$ is totally tangent to the discriminant.
> - **Theorem D:** for $S_D$-stable $S^*$, the pullbacks $G_j=\pi^*\partial_{e_j}\bar\Phi$ (degree $e-j$) lie in $\operatorname{adj}(S^*)$ at every point with distinct
>   coordinates, since $V\to V/S_D$ is étale there. If this also holds on the diagonal (condition $(\star)$), then $\operatorname{cov.gon}(S^*)\ge c_3+D-1$
>   **whatever the singularities off the diagonal**. Prop. T: $(\star)$ holds at rational points of $S^*$ and where $\pi(S^*)$ is analytically trivial
>   along the discriminant normal.
> - **New break point (c$''$) ⊊ (c$'$):** chiral surfaces, or $S_D$-stable surfaces with a non-rational singularity on the diagonal at a point where
>   $\pi(S^*)$ is not analytically trivial along the discriminant normal (non-simple contact or tangency along a curve), or bad points on strata with
>   $\ge2$ coincidences. All are contact conditions with one fixed hypersurface.
> - The first attempt, tangent fields of $V$, fails: invariant fields start at degree $(D-3)(D-4)-1$ ($D=8,9,10$ `[exact]`), and the $\chi$ lower
>   bound for all fields becomes positive only above $c_3$ (heuristic).
> - **Next on this line:** (c$''$)(i) chiral surfaces via the double curve $S^*\cap\sigma S^*$; (c$''$)(ii) contact bounds with the discriminant
>   (Remark 3.2); or transfer the quotient-coordinate argument to the offset form varieties.

> **Status update 2026-12-22, latest+14 (`Wall-Chebyshev-Moment.md`), R5 line on the goal-equivalent engine.** Results `[proof-review]`; checks `[exact]`
> (`scripts/WALL_chebyshev_moment.py`).
> - **Remark R (scope finding):** $X^D-q$ with $\deg q\le m$ has $\le m+2$ distinct real roots (Rolle). So every TS/Adjoint exclusion is automatic for totally
>   real targets, and until now no R5 one-step exclusion constrained a Wall-Sym target.
> - **Lemma Q / Prop S:** $\gcd(T_n+ax+c,T_n'+a)\mid n^2(1-(ax+c)^2)-a^2(1-x^2)$. So the Chebyshev moment surface $\bar M_n$ (goal-equivalent by S43.1′) is normal,
>   with singular points exactly the cones over Humbert curves above $(a,c)=(0,\pm1)$ (discrepancy $3-r$, $r\approx n/2$). This explains S118.4.
> - **Theorem K:** $\operatorname{cov.gon}(\bar M_n)\ge\gamma_n\sim n^2/4$, $>n$ for $n\ge9$ (adjoint section $a^k$). It repairs the S94.4 $M_{n,K}$ row.
> - **Lemma 4′:** on fixed $A_D$-curves the genus-0 alternative needs pencil degree $\ge1+\sqrt{D!/168}$. So TS Thm Q(b) is a **full exclusion** and Thm C loses its
>   (GP$_0''$) clause. (GP$_0''$) survives only on Loop3's trinomial curve, where the pencil degree is unbounded.
> - **Theorem Ch:** for $n\ge9$, outside finitely many targets per curve degree, no curve on $\bar M_{n,f}$ over an $\mathfrak S_n$-field carries an $\mathfrak S_n$-pencil of
>   degree $<\gamma_n$. **Any signature, totally real included.** There is no surface exception and no (GP$_0''$).
> - **Prop N:** the Engine S $(p,1)$ z-model is singular along a divisor ($p-1$ roots at $z=0$, $(p-2)!$ branches), so it is non-normal for $p\ge4$. The S94.4/S118.4
>   picture of isolated $\mu_p$-doubled points is incomplete. **Break point (ES-c):** the conductor of that branch germ.
> - **Next on this line:** (ES-c), which would give Theorem Ch for Engine S; or the two-step question on $\bar M_n$, a fibre product of moment surfaces over a curve
>   with a rational parameter plane (§9.2 of the note). The latter is the first tower question with known singularities.

> **Status update 2026-12-22, latest+15 (`Wall-Engine-S-Conductor.md`), R5 line, CM Next 1 (ES-c).** Results `[proof-review]`; checks `[exact]`/`[numerical]`
> (`scripts/WALL_engine_s_conductor.py`).
> - **Lemma D:** for $b_4\ne0$, $\gcd(F,F')$ divides the quartic $R=rq-4p^2b_4z^2$ (identity $z^{2p-3}R=z^{p-2}rE-2pb_4F'$, $E=2pF-zF'$), so the deficiency is $\le4$
>   off $\Sigma_0$ except at the $\mu_p$ point. **Theorem 1:** $\operatorname{Sing}W_p=\Sigma_0\cup\{\delta\ge4\}$ (the Euler element $E\in W_4$ is always a tangent condition).
> - **Lemma C ((ES-c) settled):** along $\Sigma_0\setminus\Sigma_{00}$, $W_p$ = ordinary $(p-2)!$-fold curve point $\times$ smooth; tangent cone the reduced CI $\{e_1=\dots=e_{p-2}=0\}$;
>   conductor $c_p=\binom{p-2}2$ per branch (not the $\approx p^2/e^2$ of the CM §7 heuristic). Hilbert functions `[exact mod l]` for $p\le7$.
> - **Props 4.1–4.2:** the strata $\Sigma_{00}$ ($p$ roots at 0) and $P_*$ ($p+1$ roots at 0) are resolved by one blow-up plus normalization; discrepancies $-p(p-3)/2$, $-(p-3)(p+2)/2$.
>   **Prop. O:** every other deficiency-4 point is an ODP for every $p$ (the residue relation of the conditions is $q$, and $q(\xi)\xi^{p-1}=-2pb_4\ne0$).
> - **Theorem K$_S$:** $\operatorname{cov.gon}(W_p)\ge q_p+2$, $q_p=\frac12(p-5)(p+1)$ ($p$ odd), $\frac12(p-4)(p+1)$ ($p$ even); $>n=2p$ for $p\ge8$, $\sim n^2/8$. The S94.4 Engine S row
>   (gap S118.4) is repaired. **Theorem Ch$_S$:** the Chebyshev one-step exclusion for Engine S ($n=2p\ge16$, pencil degree $\le q_p+1$, totally real targets included), except
>   via $A_n$-stable surfaces covered by curves of gonality $\le q_p+1$.
> - **New break point (ES-s)** ⊊ (ES-c): $A_n$-stable surfaces of $W_p$ (symmetric: preimages of curves in $\mathbb P(p-1,p,p+1,2p)$; or chiral). Both totally-real-capable
>   engines (Chebyshev, Engine S) now carry one-step exclusions. Wall status unchanged; no root acquired.

> **Status update 2026-12-22, latest+16 (`Wall-Entry-Steps.md`), offset line + R5 scope.** Results `[proof-review]`; checks `[exact]`
> (`scripts/WALL_entry_degrees.g`, `scripts/WALL_entangled_example.gp`).
> - **Theorem A (witness collapse):** $n\ge5$, $G\in\{A_n,S_n\}$, any auxiliary $E$ with $N\not\subseteq\hat E$: $\sqrt x\in\hat EN$ ($x\in K$) $\Rightarrow x\in c\{1,d\}K^{\times2}$, $c\in F$.
>   Kummer module + $H^2(G,\mathbb F_2)\hookrightarrow H^2(G_1,\mathbb F_2)$; no parity condition. Non-entangled auxiliary witness fields give only base-field projective witnesses,
>   so the fixed-field exclusions (Joint Variety B, Joint Families, Helper Gonality) cover all of them. **Example 2.3:** $J_t=F(\sum_j\sqrt{s_j^2+t})$ (degree $2^n$,
>   $J_t\cap N=F$) makes every generic rational shift honest; sharp, but as hard as the target.
> - **Theorem C (entry step), any tower, any base:** at the step where $N$ first enters the Galois closure, the carrying constituent has degree $m\ge n$; $m=n$ ($n\ne6$)
>   $\Rightarrow$ the step adjoins a root of $f$; root-free $\Rightarrow m\ge2n$ for $n\ge7$, $n\ne8$ (Prop. 3.2; GAP sweep: no transitive group of degree in $(n,2n)$ with an
>   $A_n$ quotient for $n=7,9..15$). Loop3's open item "first $A_D$-step producing another $A_D$-field" splits into (R5-dir) direct entries over non-$\mathfrak S_D$ bases
>   and (R5-rf) root-free entries of degree $\ge2n$ with non-generic group.
> - **New break point (NE):** root-free entry steps (engine equation of degree $\ge2n$, group with $A_n$ quotient, not $\supseteq A_m$). Wall status unchanged; no root acquired.

### A. Level 1: tower domination (main workstream)

**A0. Definitions and the specialisation lemma.** This is the target to write and prove first.
- *Definitions.* For $k\subset\mathbb R$ and a point $t_0$, let $\omega=t_0^+$ be the ordering of
  $k(t)$ at $t_0$ from the right. Let $T_\omega(k(t))$ be the closure of $k(t)$ under $\omega$-real
  roots of trinomials. For $M_8$ and $P$, add $\omega$-real roots of degree-$\le8$ polynomials
  (resp. the toolkit facts).
- *Lemma A (target).* Suppose $k\subset P$, $f_t\in k(t)[x]$, and a real root germ $y$ of $f_t$ at
  $\omega$ lies in $T_\omega(k(t))$. Then $y(t_1)\in P$ for every $t_1\in P\cap I$ outside a finite
  bad set, where $I$ is the interval on which the tower's real branches persist.
- *Subtlety to settle.* We need the fibre at a prescribed parameter $t_K$ (the one carrying the
  target field $K$), and $t_K$ may be a bad point. Possible fixes: freedom in choosing the family
  through $K$; limits of real trinomial roots; a 2-parameter family.
- *Why this is the hinge.* Lemma A with that subtlety settled gives
  "L1 for some family through each $K$" $\Rightarrow$ $\mathbb Q^{tr}\subseteq P$ $\Rightarrow$ the wall (S81.1).
- *Honesty note.* The wall implies L1 trivially, through constant families. So L1 is a **method
  class**, not a weaker statement. Its content is that non-constant families bring geometry. Choose
  families that maximise it, such as 3-point families by §1.2, or the pencil from $K$'s polynomial
  to a trinomial.

**A1. Literature (mandatory, first hour).** Is $A_\mathbb C$ below known?
- Search terms: "superpositions of algebraic functions of one variable", "closure of $\mathbb C(t)$
  under Bring radicals / roots of trinomials", "ultraradicals".
- Sources to check: Abhyankar's trinomial coverings; Khovanskii, *Topological Galois Theory*
  (2014) and the classes of functions representable by $k$-quadratures (already cited in `W3.md`
  §3.3); V. Lin on superpositions of algebraic functions; Arnold.
- For the real version: Fichou–Monnier–Quarez (arXiv 2607.03408); Gómez-Gonzáles–Sutherland–Wolfson
  (arXiv 2510.10272). `G1.md` found no source on real resolvent degree.
- *Exit:* $A_\mathbb C$ and $A_\mathbb R$ each marked known true, known false, or no source found, with
  citations. Do not quote anything unchecked (PLAYBOOK hygiene).

**A2. $A_\mathbb C$, the geometric shadow.** Statement: $T(\mathbb C(t))$, the closure under *all*
roots of trinomials, is algebraically closed. Equivalently, by §1.2, every finite cover of
$\mathbb P^1_\mathbb C$ is dominated by an iterated fibre product of pullbacks of the $T_n$ along
functions on earlier levels.
- *Relation.* Necessary for L1 (complexify an L1 tower). Neither implied by the wall nor implying it.
  If it fails, that is a no-go theorem for all of L1.
- *Known easy cases:*
  - degree $\le5$: Bring–Jerrard over a radical extension;
  - solvable monodromy;
  - for $M_8$ and $P$: degree $\le8$.
  The first open case is the generic degree-6 cover for trinomials alone, or a degree-9
  $\mathrm{PSL}(2,8)$ cover for $M_8$.
- *A dimension count to respect.* One-step pullbacks of the trinomial cover form a small subfamily of
  the Hurwitz space: about $2p$ parameters against about $np$ branch points. So domination is needed,
  not equality.
- *First test (finite, exact, in GAP).* The **Belyi-compatible** sub-question: towers in which each
  step pulls $T_n$ back along a function $v$ whose zeros, poles and 1-points lie over $\{0,1,\infty\}$.
  - By Mason–Stothers there are finitely many such $v$ per level (the $S$-unit equation over a
    function field), so towers of bounded depth form a finite set.
  - *Uniform claim tested:* "every dessin of degree $\le7$ is dominated by a Belyi-compatible
    $T$-tower of depth $\le2$."
  - *Outcomes.* If it holds, conjecture the Belyi version of $A_\mathbb C$ and look for a proof. If a
    small dessin escapes every depth tried, extract the invariant that blocks it; that is a candidate
    obstruction for a class of constructions.

**A3. $A_\mathbb R$, the real shadow (the actual content).** Statement: $T_\omega(\mathbb R(t))$ is
real closed. Equivalently, every real algebraic germ at $t_0^+$ is reached by real trinomial steps.
- *Relation.* Necessary for L1 over $\mathbb R$. Real roots only, so no Galois closures.
- *First open case, for $M$:* a 1-parameter family of totally real quintics.
  - Over $\mathbb C$ it is trivial by Bring–Jerrard.
  - Over $\mathbb R$ Bring–Jerrard is blocked: $\operatorname{Tr}u^2>0$ on a totally real algebra.
  - So this is MO 518307's first open case in L1 form.
- *Concrete question.* Does the decisive surface $\mathcal D\to(t\text{-line})$ have a real
  multisection through a real point whose projection is a real trinomial tower of depth 1? That is,
  does it have a real point over $T_\omega$ at depth 1?
  - Tools: real algebraic geometry of fibred surfaces; real monodromy along $I$; the index of
    the decisive curve over $\mathbb R(t)$.
  - *Uniform claim tested:* $A_\mathbb R$ in degree 5.
  - *Outcomes.* A proved obstruction is a no-go theorem for L1 proofs of the wall for $M$. A depth-1
    or depth-2 tower goes to A4.
- *Choose the family for geometry.* Use a 3-point totally real quintic family, so that by §1.2
  everything stays inside dessins.

**A4. Descent from $A_\mathbb R$ to $A_k$.** A real tower has real constants. They lie on a "data
variety" defined over $k$, and Lemma A needs a $P$-point of it.
- *Good case.* The valid data form a nonempty real-open subset of a $k$-rational variety. Then
  rational constants work and descent is free.
- *Bad case.* The data variety is of general type. Then this is W3 again, and the job is to compare
  its complexity with the original problem (is it smaller in some well-founded measure?).
- Run this on whatever A2 or A3 produces. Do not run it in the abstract.

### B. Level 2: the arithmetic half (short; mostly to locate the missing input)

**B1. Dissect Pop's proof and Moret-Bailly's theorem.** Write down where "totally real" enters (a local
condition at $\infty$, plus Hilbert irreducibility over a number field, with residue fields taken as
fibres). Then write down the exact statement $P$ would need in its place.
- *Expected outcome:* $(\mathrm{MS\text{-}tr})$ itself. That is fine. The deliverable is the precise
  form of the "missing arithmetic input", in a shape that A0's Lemma A can feed.
- *Known constraints:*
  - Hilbert irreducibility is available over the number fields $k\subset P$, not over $P$ (S41.2).
  - Faltings makes decisive-curve points over a fixed number field finite (`decisive-parameters.md`).
  - So an L2 proof must use the growth of the field, which is exactly what L1 towers organise.

**B2. Optional reading:** real projective groups (Haran–Jarden) and PRC $\Rightarrow$ $F(i)$ PAC
(Prestel/Onshuus, arXiv math/0306003). Look for any characterisation of when closure under one special
family forces PRC. This was the open question for experts in S100.5(C), and it was never asked.

### C. Disproof side (uniform only)

The disproof form is a non-real-closed field $F\subset\mathbb R_{\mathrm{alg}}$ closed under real
trinomial roots. What is already known:
- pro-dihedral fields fail fact 2 (S81.4, S92.2);
- real-root counting cannot be the obstruction (digest 02 "counterexample shape");
- Hilbertianity is unavailable (S41.2);
- a disproof needs non-density on a curve of genus $\ge6$ with $P$-gonality $\ge9$ over a field that
  is not finitely generated (S98).

**Do not open this side** unless A2 or A3 produces an invariant. An L1 obstruction would be the first
candidate for an L2 invariant.

---

## 4. The next session, step by step

> **2026-12-30 update.** The [three-form search](Wall-MOG3-Search.md)
> listed below has run. [Translation Gonality](Wall-Translation-Gonality.md)
> gives the four-column example [exact] and a separate obstruction for
> two fixed shifts [proof-review]. For the next arithmetic test use
> [the review §4](Wall-Review-2026-12-30.md). Earlier assignments follow.

> **NEXT SESSIONS (set 2026-12-22, [Wall-Review-2026-12-22](Wall-Review-2026-12-22.md) §6; Jason left the choice of direction to
> that review). All wall effort goes to square certificates.** Supersedes the 2026-12-21 target below and the first-version
> R-b/R-e order of the review.
> - **Why.** Over $P$, enough points on the certificate curves $C_f$ for all totally real $S_D$-polynomials is equivalent to the
>   wall (Certificate Theorem P). The drawing side is audited (Nearby Poles Thm 1: $n-3$ forms suffice; chain check passed).
>   Entry-Steps Cor. 4.1 leaves exactly two arenas.
> - **R-d, audit first.** Entry-Steps Theorems A and C and Prop. 3.2; Odd Towers General Theorem C′ and Prop. E.
> - **Arena B (base-field points, generator moving).** Shift fields from what IH$(<n)$ puts in $P$ (solvable, totally real $S_k$
>   with $k<n$, composita). First session: R-c, the quadratic layer. Can shifts chosen after $s$, from $\mathbb Q(\sqrt q)$ with
>   $q$ varying, make $\ge n-3$ forms honest at one generator? Check overlap with Audit-Reciprocal-Lift-4 Prop. A and Joint
>   Families first. Bounded number proved ⇒ record the scope and move to other Arena B mechanisms; unbounded ⇒ rank growth for $E_t$.
>   Solvable-point (A4-type) mechanisms belong here; (A4) is the solvable-residue-field case of this arena (review §6.1).
> - **Arena E (entangled auxiliary fields).** Fields in $P$ whose closure contains $N$; constructing one needs a root-free entry
>   step of degree $\ge2n$ with non-generic monodromy (Entry-Steps Thm C, (NE)). Question: can an engine equation over a $P$-base
>   realise some entangled witness field cheaply? First test: Entry-Steps §5 Next 1.
> - **Rules.** Each session names a positive mechanism that would produce points or forms, writes first, pre-registers failure.
>   Method no-gos count only if they settle a proposed route. Audit each session's main claim before building on it.
> - **Not scheduled:** R5 per-engine one-step exclusions ((c″), (ES-s)); R5 loop measures; R4 ((B-ord), a methods node); full
>   ampleness of $\mathbb Q^{\rm solv}$ (A2), which overshoots. None is declared dead.
> - **Done 2026-12-22 (session after the review):** R-d, the audit ([Audit-Entry-Steps-Odd-Towers](Audit-Entry-Steps-Odd-Towers.md)):
>   Entry-Steps Thms A, C, Prop. 3.2, Cor. 4.1–4.3 and Odd Towers General Thm C′, Prop. E, Lemma F **pass** ([proof-audited], same
>   model family; scripts rerun with GAP/PARI/SymPy). Scope note: C′ needs an $n$-cycle in $G$ (vacuous for $A_n$, $n$ even).
>   R-c ([Quadratic Layer](Wall-Quadratic-Layer.md)): Lemma Q1 puts ES Thm 1 and Prop. E on one quartic
>   $\sigma^2=\Delta w^4+2pw^2+1$; the layer is finite at each generator (Audit-RL-4 Prop. B) and family-free at ES generators
>   (Joint Families via a finite map). Neither pre-registered outcome occurred: no uniform bound is provable (uniform Mordell–Lang
>   depends on rank), and there is no many-pairs mechanism. **R-c stopped.** Elliptic Shifts Thm 1 (non-Lean parts) is still
>   unaudited.
> - ~~NEXT SESSION: Arena E, Entry-Steps §5 Next 1, positive side first.~~ **Done 2026-12-22 ([Witness Traces](Wall-Witness-Traces.md),
>   [proof-review]); pre-registered outcome (F1).** Theorem T: $\sqrt{Q(s)}\in E(s)$ iff the twisted traces
>   $\sum_{i\in O}s_i^k\sqrt{Q(s_i)}$ lie in $E$ ($O$ = $E$-conjugates of $s$). So every witness field contains its trace field
>   $L$, and for totally real $f$, $L\subseteq P$ iff the $O$-roots are in $P$ (Cor. T2). Over a non-entangled shift field each form is
>   projective (Arena B) or forces an entangled $L$ of degree $\ge2^{n-1}$ (Cor. T3). **Arena E is the target restated and is retired
>   as a certificate route** (§0.1; cf. Reciprocal Extensions Thm D). (NE) stays only as the R5 tower question (not scheduled); the
>   trinomial $m$-cycle lead is moot here.
> - **NEXT SESSION: Arena B only** (projective witnesses over shift fields $B\subseteq P$, generator moving). Name a positive
>   mechanism that would produce $B$-points on the projective twists of $S_f$, write first, pre-register failure. Ledger candidates:
>   rank growth for $E_t$ over $K$ (Odd Towers Prop. E); families with $r_0\le2$ (IDEAS lead (RU)); solvable points in genus one.
>   Witness Traces Prop. 4.1 gives a one-factorization honesty test (signed distance sums) for checking proof steps; it is not
>   a licence for a form census. Audit Witness Traces T2/T3 before building on them.
>   *(2026-12-23: Witness Traces audited, [Audit-Witness-Traces](Audit-Witness-Traces.md): T, T1–T3, Prop. 4.1 pass; T2 needs $\ge m-3$ forms.)*
> - **Done 2026-12-23 (eight parallel tracks, Claude Code with subagents; details in `ledger/FRONTS/trinomial-and-PRC.md` §4).** No missing
>   root acquired. Two of the three ledger candidates for Arena B are decided in scope and the third, (RU), is reduced; infinite
>   shift fields are decided too. All [proof-review]:
>   - rank growth for $E_t$: [Rank Growth](Wall-Rank-Growth.md) Thm RS (row-separated families over Weil restrictions of abelian or rationally
>     connected varieties carry only constant forms, at most two; $n\ge10$), Cor. MW (Mordell–Weil cosets: at most two forms, any rank),
>     Prop. P (rational maps transport at most $2+(m-2)/d$ forms);
>   - solvable points in genus one: [Solvable Points](Wall-Solvable-Points.md) Thm 3.7 (solvable-point theorems act only through genus $\le4$
>     curves; subsumed by the gonality route for $n\ge12$ except moving generators of substitution degree $>n/12$, break point (GC$^{\rm hw}$));
>   - infinite shift fields: [Infinite Bases](Wall-Infinite-Bases.md) Thm I (every non-entangled real base in $P$ reduces to projective witnesses
>     over a number field; retired as a separate source); labelled repair: Lemma F's reading holds for honest witnesses only.
>   - Also: [Fresh Mechanisms](Wall-Fresh-Mechanisms.md) settles (a) engine/trinomial steps in witness towers, (b) special generators, (c) forms
>     at different generators, (d) norm tori, (e) the Pythagorean route (wall ⟺ $P_{\rm Alg}$ hereditarily Pythagorean; no leverage);
>     [Toolkit Escape](Wall-Toolkit-Escape.md) (Front 5): arc length transfers torsion data and never creates it (Lemma D, Thm B); open only for
>     offset∘affine words with an $\ell$-descent arc-length differential. Elliptic Shifts Thm 1 audited ([Audit-Elliptic-Shifts](Audit-Elliptic-Shifts.md)):
>     PASS with repair R1; with the external Lean Sha theorem it is **unconditional** (user's decision, 2026-12-23: a checked Lean proof exists).
>   - lead (RU), families at $r_0\le2$: [RU Families](Wall-RU-Families.md): the elliptic-surface mechanism fails (Prop. 5); Lemma 2 (no fixed-generator
>     family for $k_t\gamma<2^{n-3}$, all $n\ge5$) and Theorem H (covering genus $\le1$ families need helper curves of genus $\ge2$) reduce (RU) to the
>     covering-gonality statement (BP) for horizontal curves on the $r_0=3$ varieties. Reduced, not settled.
> - ~~NEXT SESSION (set 2026-12-23): Offset Gonality for moving configurations.~~ *(Done 2026-12-23, [Moving Gonality](Wall-Moving-Gonality.md); see the next bullet.)* Rank Growth (break point BP1) and Solvable Points
>   (break point (GC$^{\rm hw}$)) end independently at the question already named in [Helper Gonality](Wall-Helper-Gonality.md) §6: extend Offset
>   Gonality Thm 1 from fixed slots to a moving configuration (relative $\mathcal X_b\to M_{0,n}$), in particular to slots coupled through symmetric
>   functions of a point and to moving generators of high substitution degree. A proof would settle the family node of Arena B. Pre-registered
>   failure: low-gonality curves created at collisions (Lemma Col). Write first. Do not reopen (a)–(e), Mordell–Weil cosets, solvable-point
>   theorems on genus $\le4$ curves, or infinite shift fields. Pending audits (not run, by the user's choice): Infinite Bases Thm I and Prop. 4.4;
>   Rank Growth Thm RS (Step 2 in shape (S2) and the CDJLZ coset step); the Witness Traces auditor's Lemma V; RU Families Lemmas 1, 2, 4
>   and Theorem H. Alternative next target if the gonality attack stalls: (BP) of RU Families (horizontal curves).
> - **Done 2026-12-23 ([Moving Gonality](Wall-Moving-Gonality.md), [proof-review], checks [exact]).** No missing root. **Theorem N:** the
>   lemma as scheduled is false for $b\le4$. Over $\mathbb P^1$, for every $n$, non-isotrivial moving configurations carry one constant
>   honest form (N1) or two honest positive definite forms with one moving (N2, Mordell–Weil multiples); over $\mathbb Q(\lambda)$ square
>   slots carry (T1) for a degree-2 helper (N3). The pre-registered failure occurred globally, not at collisions. Labelled repair:
>   Helper Gonality Thm A needs $k_t\ge4$ or $A+tB$ not a square (no downstream change). **Prop. D:** for honest forms the line is the
>   genus of the curve of forms ($J\le2$: any $n$; $J\ge3$: finitely many slots per family; constant forms: gonality $\ge2^{J-3}$).
> - **NEXT SESSION: (MOG$_3$; $F$)** (Moving Gonality §4.2): three honest forms on a curve of gonality $<F(n)$ are constant up to Möbius.
>   With $F\to\infty$ it settles coupled slots and (GC$^{\rm hw}$); with $F(n)>(n-5)\operatorname{gon}\Gamma$ every ES helper family with both
>   constant forms. Threshold three is sharp (Theorem N). Break point (MOG$_3^s$): sections of non-isotrivial genus-5 families
>   $c_jw_j^2=Q_j$ ($j\le3$), uniformly in the number of singular fibres. Options: (a) counterexample search in the ES shape (genus-one
>   quotient $E'$, square $Z(kP)$), time-boxed with outcomes stated first; (b) proof attempt using the split Jacobian. Do not reschedule
>   the relative-$\mathcal X_b$ gonality bound for $b\le4$. Alternative: (BP) of RU Families.

> **Previous target (set 2026-12-21 by Jason; superseded 2026-12-22 by the block above): the open positive step of [Elliptic Shifts](Wall-Elliptic-Shifts.md)** (§0.3, entry "2026-12-21, Elliptic Shifts" above).
> - **Target:** for a general totally real $S_n$ input, either force the unramified quadratic character $d=t^{n\bmod2}(Y+t)$ to vanish on the quotient (9), or construct the needed projective square directly. Elliptic Shifts §6 gives a second route: make the characters of two helper orbits agree after pullback.
> - **Constraints:**
>   - The split primes must be chosen **before** the helper field $J$ is known.
>   - Vary the generator together with the helper. At a fixed generator only finitely many helpers succeed (Audit-Reciprocal-Lift-4, Joint Witness).
>   - A helper of degree $>8$ still needs a smaller totally real readout.
> - **Write first** (§0, §0.1). End with an attempt whose break point is strictly smaller, or with a decided unconditional statement.
> - **Do not re-propose** the Cusp Engines follow-ups (IDEAS, 2026-12-21). Theorem T confirms that every radical-type engine needs these squares, so this step is the bottleneck for the whole offset line.
> - **Status 2026-12-21 ([Joint Variety](Wall-Joint-Variety.md)).** Family constructions are excluded in the certified ranges: the joint varieties are of general type. The step itself (projective, $k=n-5$) remains open at a geometric break point (§0.3 entry). A session continuing here should take the relative-theta certificate or the G0-type curve classification, and should not extend the LP.
> - **Status 2026-12-21, later ([Joint Families](Wall-Joint-Families.md)).** The family question is settled at the step's own parameters. There is no rational family (Theorem U) and no genus-one family (Theorem E), so the relative-theta and G0 targets above are superseded for the purpose of excluding families. Full general type at $r_0=3$ remains open but is no longer worth pursuing (drift stop). The step is now arithmetic: individual degree-$k$ points on $D_Y$ over the Mordell–Weil set. A session needs a named arithmetic mechanism before any computation.
> - **Assessment 2026-12-21 ([Ampleness Ladder](Wall-Ampleness-Ladder.md)).** *(Re-read 2026-12-22, Wall-Review-2026-12-22 §6.1: this was an assessment, not a rule; its premise for preferring (CV) fell with Theorem GF. (A2) stays not recommended; (A4) is part of Arena B.)* Do not attack $\mathbb Q^{\rm solv}$ ampleness directly, and do not add sufficient-condition variants. The step is the inductive (CV$_K$). Suggested mechanism: a governing field for the character as the helper varies (write first, pre-registered failure). Elliptic Shifts Theorem 1 is usable: its Sha input has an external Lean proof (2026-12-22). Special-point constructions on $C_f$ are excluded (Prop. SP).
> - **Status 2026-12-22 ([Governing Field](Wall-Governing-Field.md)).** The governing-field mechanism is closed (Theorem GF: density-type methods succeed only on families where the character vanishes generically; none at a fixed generator). Next on this step: the function-field break point of Governing Field §4.4 (a 2-torsion class on the helper curve of a family over a genus-$\le1$ base), or sporadic preparations with a named non-density mechanism. Do not pursue Rédei/Smith-type statistics here.
> - **Status 2026-12-22, later ([Helper Nodes](Wall-Helper-Nodes.md)).** The §4.4 break point is now confined. Vanishing on a family forces the helper curve to have singularities off its base points of total $\delta\ge\tfrac12k^2m$ for one difference class, and $\ge(1-2^{1-2g})k^2m$ for (T2) or (T1). This is Theorems H and H′ (Hodge index on the double cover), with $m=\deg(u)_\infty$.
>   - Exact helper genus: $1+k(\gamma-1)+km(n+p+k-3)-\delta_{\rm nb}$. Node-free families are dense, and (T1)/(T2) fail on them.
>   - The required stratum has negative expected dimension in every degree (heuristic, §5).
>   - **Do not search for nodal families by computer.** Continue this line only with a named mechanism forcing $\ge k^2m$ coincident helper points. Otherwise give the next session to another wall node or to sporadic preparations. *(Amended 2026-12-22, later: the route is **not** proven closed; the negative expected dimension is heuristic. Per the rule that only proven closures count, it stays open at the break point below.)*
> - **Status 2026-12-22, third session ([Helper Gonality](Wall-Helper-Gonality.md)).** Decided [proof-review] on top of Offset Gonality Thm 1: **Theorem A.** If the moving generator has interpolation weight $b(Y)$ (a rational substitution of degree $a$ in fixed slots, $b\le2a$), then (T2), hence (T1), fails at the generic point for **every** helper orbit of degree $2\le k_t<B(\lfloor n/2b\rfloor-2)/\operatorname{gon}\Gamma$, with $B(m)=m(m+1)+2$. The helper curve would be a curve of projective square witnesses in $X_b$; Galois conjugation of $t$ makes the map nonconstant.
>   - At $k\le n-2$: fixed, Möbius, translated and other $b\le2$ generators are excluded for $n\ge28$ (rational base) and $n\ge44$ (genus one). In general the excluded range is $b\lesssim\frac12\sqrt{n/\gamma}$. It extends to rational parameter varieties of any dimension.
>   - Not covered: weight $\ge b_{\min}$ (all of $9\le n\le27$); rigidly split helpers ($k_t=1$, Remark 3.1); (T3); non-uniruled bases; sporadic preparations.
>   - **New break point:** high-weight or rigidly split families that also carry the Helper Nodes nodes. The density route is confined there but **not dead**.
>   - Named next mechanism: extend Offset Gonality Thm 1 from fixed slots to a moving configuration (relative $\mathcal X_b\to M_{0,n}$). Pre-registered failure: low-gonality curves created at the collisions that Lemma Col forces.
> - **Status 2026-12-22, fourth session ([Odd Narrow](Wall-Odd-Narrow.md)), positive direction.** Decided [proof-review]:
>   - **Lemma S.** If $h^+(F)$ is odd and $F$ is totally real, every totally positive element with even valuations is a square. No 2-adic or $S$-adic test is needed.
>   - **Theorem G.** Odd $h^+$ survives adjoining a real cyclic $2^r$-field ramified at one prime that has a single prime of odd ramification index in the current field (Chevalley).
>   - **Prop. R.** For odd $h^+(K)$, rational shifts $Y+t\in K^{\times2}$ are exactly the points of $v^2=N(t+Y)$ (genus $\lfloor(n-1)/2\rfloor$) up to $p$-adic conditions at $p\mid\operatorname{disc}D$. Honest equals projective there.
>   - **Theorem C.** If $h^+(K)$ is odd and an ES helper field lies in such a tower, then $\chi_d=0$ automatically, the 2-adic largeness condition is dropped, and the helper lies in $L$ (no drawing). Degrees: odd $n\ge11$ except $2^m+1$. Scope: even $h^+(K)$ cannot be repaired by disjoint base change (Lemma B).
>   - **Break point (CYC):** a rational $u$ with $G_{u^{2k}}$ cyclic of degree $2^r$ and ramified at one prime inert in $K$. Heuristically finitely many $u$ (pre-registered). Not searched. Under the 2026-12-22 rule (a), a time-boxed factorization-pattern probe of the specializations is allowed. Step 1 first: several ramified primes in Theorem G (Rédei-type condition).
>   - Checks [numerical, GRH class groups]: `scripts/WALL_odd_helpers_genus.gp`, `scripts/WALL_odd_helpers_shifts.gp`.
> - **Status 2026-12-22, fifth session ([Chain Check](Wall-Chain-Check.md), [Odd Towers General](Wall-Odd-Towers-General.md)).** All [proof-review]; checks [exact]/[numerical] as named.
>   - **End-to-end validation (rule (b)).** The chain ES Thm 1 → Nearby Poles placement → drawing under `Pptc/Defs.lean` passes on 3 planted inputs × 5 real embeddings (`scripts/WALL_chain_e2e.py`, 60-digit mpmath, independent root finding). Two findings for NP §3: **F1**, the guard readout is a multiplicity-2 tangency (legal, since `inter_*` requires only a singleton); **F2**, the readout is optional, because the placement point already generates $F'(s)$.
>   - **Theorem C′.** For odd $h^+(K)$, honest helper shifts in one-step odd-tower fields $J$ are the $J$-points of $C^+_{s^2}:v^2=\prod(x+s_j^2)$ (genus $\lfloor(n-1)/2\rfloor$), up to finitely many local conditions. No pencil is needed, any $n\ge5$ works, and several fields may be combined. This contains ON Theorem C. **New break point (HJ)**, strictly smaller than (CYC): enough such points with $\ge n-3$ conjugates in total.
>   - **Prop. E.** A conjugate quadratic pair $t,\bar t$ is honest at $s$ iff $s$ comes from $E_t(K)$, an explicit elliptic curve over $\mathbb Q$. Rank growth is not proved.
>   - **Lemma F.** A fixed Galois-stable shift set of size $m$ is honest only on $\Gamma_T(K)$, of genus $1+2^{m-1}(m-2)$. So fixed shifts give at most 2 forms on an infinite set of generators, and the other $n-5$ must vary with the generator.
>   - **Remark H.** The random model predicts that ES Thm 1's problem has no solutions for large $\Delta$, and ES Thm 1 proves there are solutions for every $K$. So heuristic-finiteness verdicts here ((CYC), Helper Nodes §5) are not evidence of nonexistence.
>   - **Next:** (HJ) needs $s$ and $J$ to move together. Candidate mechanisms: rank growth for $E_t$ over $K$ (two more forms, no class-group input), or a rational/genus-one family with $r_0\le2$, which Joint Families Thm U does not cover (IDEAS lead (RU)).

> **2026-12-19.** On the offset line the next session follows §0.3: the general square certificate, after the short
> housekeeping step there. The steps below are the original 2026-12-17 plan; A0, A1 and A5 are done (see the log).

1. **Orient (30 min).** Read this file, `ledger/INDEX.md` §1, and `FRONTS/trinomial-and-PRC.md` §§1, 3.
   Read no degree-specific front.
2. **Literature (60–90 min), A1.** Use web search. Record what is found in the `PLAN-wall` log
   section below, with sources.
3. **Write A0 (main block).** Give definitions, then Lemma A with a proof, then settle the subtlety of
   specialising at a prescribed $t_K$. The deliverable is a note, `notes/algebraic/Wall-L1.md`.
4. **Then A2 or A3, by what A1 found.**
   - If $A_\mathbb C$ is known, go to A3.
   - If not, run the A2 Belyi-compatible test in GAP, with its uniform claim written down first.
   - Either way, write the attempted proof and its break point before computing.
5. **Close.** Update the node statuses in §3 here and in `FRONTS/trinomial-and-PRC.md` §4. Then add
   the LOG entry and leave a handoff in IDEAS.

**Non-goals:** no new fields or degrees; no B5, $W_K$ or P8 work; no nonic or decic fronts; no Lean
(parked by Jason).

---

## 5. Anticipated outcomes and what each one means

| Outcome | Meaning | Next move |
| --- | --- | --- |
| $A_\mathbb C$ known true (literature) | geometry over $\mathbb C$ is no obstacle; the content is reality | A3 |
| $A_\mathbb C$ fails for some dessin (proved invariant) | **no-go theorem: no L1 proof of the wall exists**, with exact scope | B; the invariant is a candidate for C |
| A2 test passes, no proof | conjecture $A_\mathbb C$ (Belyi version), with evidence | attempt a proof by induction on dessin depth; A3 in parallel |
| A3 obstruction in degree 5 | **no L1 proof for $M$ in degree 5**, hence none for the wall for $M$ | look for the same mechanism in $M_8$ and $P$ (degree 9 with $\mathrm{PSL}(2,8)$) |
| A3 tower found | first L1 instance of a totally real $S_5$ family | A4 descent. If it descends, it puts that family's fibres in $M$; for MO 518307's first open case (all totally real quintics) the construction must also work for a family through every such quintic |
| everything reduces to W3 with no geometric leverage | scoped negative: "L1 has no geometric leverage beyond W3" | record it, then B |

Each row changes the status of a node. That is the test this plan applies to itself.

---

## 6. Notes for future sessions: the mental block

- **Write down the uniform statement before choosing any instance.** Then ask: "if this instance
  succeeds, what is the next step?" If the answer is "another instance", stop.
- **Prefer proving a lemma about all $X$ to finding one $X$.** An attempted proof that breaks at a
  precise point is a better output than a list of examples.
- **Check the scope of a meta-wall before calling a route dead** (§2.1). Most "closed" routes are
  closed only for single steps, bounded data, or L0.
- **"Falsifiable" is not enough.** The test must be able to change a node on the wall map.
- **Expect sessions to end with a clarified obstacle.** That is acceptable output when it is a precise
  statement with scope, and not acceptable when it is a vague "this seems hard".
- **Do not hide in conditional results.** A reduction to Colliot-Thélène or Taylor is logged as
  conditional and is never presented as a closure.

## Log of this plan

- 2026-12-17: written (Claude Code, Opus 5.5). §1.2 `[exact]` (`scripts/WALL_shabat_check.py`).
  Nothing else proved.
- 2026-12-18: A0 settled, A1 done, A2/A3 recast as henselianity, A5 (radius) added (Claude Code, Opus 5.5;
  `Wall-L1.md`). All `[proof-review]`; no computation.
- 2026-12-18 (parallel session, merged): Theorem D (shape-preserving degeneration), Prop. S, Tarski descent for A4
  `[proof-review]`; Lemma P checks `[exact]` (`scripts/WALL_L1_puiseux_check.py`). Its first-draft verdict ("L1 closed,
  next B1") is withdrawn in the merged `Wall-L1.md`. Next: A5, then B1.
- 2026-12-18 (later): A5 recast by compactness (Theorem C, C1, C2) `[proof-review]`; L1 merges into path 1 / W3
  (`Wall-A5.md`). No computation.
- 2026-12-18 (latest): generic-point transfer (Theorem 1) and the conditional exclusion of base-agnostic proofs
  (Theorem 3) `[proof-review]`; L2 splits into agnostic and arithmetic; new node N1 (`Wall-Arith.md`). No computation.
- 2026-12-18 (latest+1): one-variable completeness is RD-strength (Theorem E: $A_\mathbb C(\mathbb C)$, **H**$(\mathbb R)$, (TH) $\Rightarrow$
  RD $\equiv1$); transcendence-degree ladder (Theorem L) `[proof-review]`; A2/A3 over $\mathbb C$, $\mathbb R$ demoted to conditionally false;
  `Wall-Arith.md` §3.2 corrected (`Wall-Ladder.md`). No computation.
- 2026-12-18 (latest+2): complex PAC criterion; the wall factors as $W_\mathbb C\wedge\mathrm{CRT}(M)$ (order-free arithmetic half and
  real-descent half); disproof filter via $\mathbb Q^{\rm solv}$ PAC `[proof-review]` (`Wall-Complex.md`). No computation.
- 2026-12-18 (latest+3): fixed-point Isaacs criterion (Theorem I): $m(\theta)\ge4$ forces a decisive imprimitive trinomial step for
  every real target. $\mathrm{CRT}_5$ has $m=5$, $q\ge25$, so it is decisive-hard. This corrects `Wall-Complex.md` Remark 4.2
  `[proof-review]`. The group checks are `[exact]` (`scripts/WALL_isaacs_fixedpoints.py`, about 6 s) (`Wall-Isaacs.md`).
- 2026-12-18 (latest+4): target class reduced to totally real $S_d$-polynomials over $\mathbb Q$ in any degree $\ge m$
  (GJR17/JR18 PSC theorem + Hilbert irreducibility + Lemma P + S98.3) `[proof-review]` (`Wall-Sym.md`). No computation.
- 2026-12-18 (latest+5): one member per family suffices (Thm S″); every curve is a family (Lemma R); base-agnostic member
  selection gives RD $\le1$ (Thm R) `[proof-review]`. The S′(4) middle ground is closed (`Wall-Members.md`). No computation.
- 2026-12-18 (latest+6): decisive curves are constant twists (Thm T, isotrivial; corrects `Wall-Arith.md` §5); target-free
  equivalence of 4-real-freeness with point-avoidance on fixed dessin curves $Y_\Pi$ (Thm Y); unconditional failure over $k(Y_\Pi)$
  (Cor. Y2); local and fixed-point obstructions void `[proof-review]` (`Wall-Twist.md`). No computation.
- 2026-12-19 (latest+7): base-change form of Theorem I (Lemma 1); $(S_{2k},\text{fpf})$ 4-real for $k\ge4$ (Thm B, `[exact]` $k\le6$ via
  `scripts/WALL_basechange_fpf.g`, paper proof $k\ge7$); one real part of $Z^{10}-uZ+u$ refutes (Y-av)$_{R(u)}$, correcting the "silent"
  label of latest+6 (`Wall-BaseChange.md`). RD-conditional results catalogued, Theorem W (Zariski-wildness) added (`Wall-RD.md`).
- 2026-12-19 (latest+8): review of the eleven Wall sessions. Audit: Thm I, Thm B ($k\ge7$) and Cor. Y2 are sound; gap: $\mathcal T_M(\mathbb Q)=M$
  is unproved. Reformulation gate §0.1 added; map frozen; next: outreach, consolidation, constructive (B-ord) attack with a budget
  (`Wall-Review-2026-12-19.md`). No computation.
- 2026-12-19 (latest+9): R5 session 1. W3 loop with exact degrees `[exact]` (`scripts/WALL_loop_numbers.py`); degree, $m$, 2-part are not
  decreasing measures; Theorem K (Klein boundary: stable pencils nonsolvable for $D\ge6$, equivariant genus floor $1+D!/168$) and Lemma K.4
  `[proof-review]`; new break point (GP), non-stable solvable pencils (`Wall-Loop.md`).
- 2026-12-19 (latest+10): R5 session 2. Lemma O (stable or free), Lemma A, Theorem F (free curves of genus $\ge1$ serve finitely many targets),
  Lemma E / Cor. E2 (stable segment: pullback type, degree $\le42\chi_D$), Prop. B / Cor. B1 `[proof-review]`; module-type exclusion `[exact]`
  (`scripts/WALL_loop2_module_type.g`); table `[exact]` (`scripts/WALL_loop2_numbers.py`); break point (GP$_0'$) (`Wall-Loop2.md`).
- 2026-12-19: §0.2 toolkit scope added (Wall sessions had dropped $P$ by inheriting W1's one-step verdict); R5 rescoped to the full toolkit.
- 2026-12-19 (latest+11): R5 session 3 over $P$. Section class $\mathfrak S_D$; first-$A_D$-step lemma; Thm F$_\mathfrak S$ (Lemma O/A/Thm F for $\mathfrak S_D$, sharp);
  Thm N (Neftin–Zieve replaces Prop. B, branch (β) closed); Lemma Π, Lemma T (trace rigidity criterion); Thm K$_\delta$ (Cremona) `[proof-review]`; degree and
  adjunction tables `[exact]` (`scripts/WALL_loop3_numbers.py`); break point (GP$_0''$) and the non-stable-curve escape for $m\ge2$ engines (`Wall-Loop3.md`).
- 2026-12-19 (Claude Code, Opus 5.5, at Jason's direction): §0.3 added. The offset line's Chebyshev-family label sub-line
  (Generators §§2–6, Pair-Readout, Pair-Ramification, Affine-Readout) is parked because its targets are already in $P$;
  the next target is the general square certificate of `Wall-Offset-Ampleness.md` §5. No new mathematics.
- 2026-12-19 (Claude Code, Opus 5.5): first §0.3 session (`Wall-Offset-Certificate.md`), all `[proof-review]`.
  - Results: Theorem P (larger field: $P$ and $\tilde E$), the geometry of the form surface $S_f$, the no-go theorems G0 and L, BDELU covering gonality, and curve induction with break point (CI$^\flat$).
  - `[exact]` degree window (`scripts/WALL_certificate_window.py`).
  - Dependent-crossings checks rerun: pass.
- 2026-12-19 (Claude Code, Opus 5.5): second §0.3 session (`Wall-Offset-Kummer.md`), all `[proof-review]`. Withdrew the Reider
  "very general" next step (scope). Theorem K ($S_f=\mathrm{Sym}^2C_f/V$), cohomology and line relation (R), NS spanned by lines
  (Zarhin), Theorem W (exponential degree bound for $A_D$-stable curves). Checks `[exact]` in `scripts/WALL_form_surface_kummer.py`.
  Break point (CI$^{\flat\flat}$).
- 2026-12-21 (Claude Code): §4 target attempted as a geometry question (`Wall-Joint-Variety.md`, `[proof-review]`; base
  certificates `[exact]` in `scripts/WALL_joint_variety.py`). Theorem B (general type iff $\min(n,m)\ge4$; projective iff $n\ge5$),
  Theorem C (helper varying, $n\ge2k+3$ projective). The step itself ($k=n-5$) is not certified; break point: relative theta on ${\rm Sym}^kD_Y$.
- 2026-12-21 (Claude Code, later): Joint Variety break point attacked by the helper-column fibration (`Wall-Joint-Families.md`,
  `[proof-review]`; checks `[exact]` in `scripts/WALL_joint_families.py`). Theorem U (uniruled iff $k\ge g+1$, $r_0\ge3$), Theorem E (no genus-$\le1$
  family, $r_0=3$, $k\le2^{n-2}-n$), Theorem G ($r_0\ge4$: general type for $k<g$). Family side of the open step closed; remaining demand arithmetic.
- 2026-12-21 (Claude Code, at Jason's question on ampleness): `Wall-Ampleness-Ladder.md`. Ladder of sufficient statements recorded once (bookkeeping). Prop. SP
  `[proof-review]`: $C_f$ ($D\ge6$, group $\supseteq A_D$) is not dominated by modular, Shimura or Fermat curves, so no special-point supply. Recommendation: inductive (CV) via a governing field; preprint-free.
- 2026-12-22 (Claude Code, PLAN §4 target): `Wall-Governing-Field.md` `[proof-review]`, checks `[exact]` in `scripts/WALL_governing_field.py`. Lemma 1 (generic failure at a fixed
  generator, all three tests), Theorem GF (governed ⇒ identically zero; thin otherwise), Prop. F (function-field obstruction in ${\rm Pic}^0(\Gamma')[2]$). Governing-field route closed
  except through the §4.4 break point.
- 2026-12-22 (Claude Code, later; GF §4.4): `Wall-Helper-Nodes.md` `[proof-review]`, checks `[exact]` in `scripts/WALL_helper_nodes.py`. Lemma 1 ($\Gamma'^2=2k^2(2m-f)$,
  base-point branches), Prop. 2 (helper genus $g_c-\delta_{\rm nb}$), Theorems H/H′ (Hodge index: $\delta_{\rm nb}\ge\frac12k^2m$, resp. $\ge(1-2^{1-2g})k^2m$), Cor. H1 (node-free families fail,
  dense), Cor. H2 (dim $\ge2$ families need a non-normal helper variety). Cup-product invariant void (pre-registered). Break point: a non-transverse nodal stratum of negative expected dimension.
- 2026-12-22 (Claude Code, fifth session): `Wall-Chain-Check.md` (rule (b) end-to-end validation, ES → NP → Defs drawing, `scripts/WALL_chain_e2e.py`, all pass; findings F1/F2) and
  `Wall-Odd-Towers-General.md` `[proof-review]` (Theorem C′ ⊇ ON Thm C, break point (HJ) ⊊ (CYC), all $n$; Prop. E conjugate pairs elliptic; Lemma F fixed shifts genus $1+2^{m-1}(m-2)$;
  Remark H heuristic vs structure). Checks `[exact]` in `scripts/WALL_odd_towers_general.py`.
- 2026-12-22 (Claude Code, sixth session; R5 line, Loop3 Next (2)): `Wall-Tschirnhaus-Stable.md` `[proof-review]`, checks `[exact]` in `scripts/WALL_tschirnhaus_stable.py`.
  Lemma 1 ($V_{D-m-1}$ smooth), Lemma 2 ($A_D$-stable surfaces in the 3-fold have degree $\ge D-3$), Theorem SR (stable reduction via the Hilbert point), Theorems Q/C.
  Break point (c$'$): non-canonical $A_D$-stable surfaces in $V_{D-4}$ covered by curves of gonality $<D$.
- 2026-12-22 (Claude Code, seventh session; R5 line, TS Next 1): `Wall-Tschirnhaus-Adjoint.md` `[proof-review]`, checks `[exact]` in
  `scripts/WALL_tschirnhaus_adjoint.py`. Lemma A (Jac ⊆ adj), chiral/symmetric classification, Theorem D ($\operatorname{cov.gon}\ge c_3+D-1$ for $S_D$-stable surfaces
  under the diagonal condition $(\star)$, any singularities off the diagonal), Prop. T. Break point (c$''$) ⊊ (c$'$): discriminant-contact surfaces.
- 2026-12-22 (Claude Code, eighth session; R5 line on the goal-equivalent engine): `Wall-Chebyshev-Moment.md` `[proof-review]`, checks `[exact]` in
  `scripts/WALL_chebyshev_moment.py`. Remark R (TS engines miss totally real targets), Lemma Q, Prop S (Humbert-cone singularities of $\bar M_n$), Theorem K
  (cov.gon $\ge\gamma_n\sim n^2/4$; S118.4 $M_{n,K}$ repaired), Lemma 4′ (TS (GP$_0''$) clauses vacuous), Theorem Ch (totally real included), Prop N (Engine S model
  non-normal). Break point (ES-c).
- 2026-12-22 (Claude Code, ninth session; R5 line, (ES-c)): `Wall-Engine-S-Conductor.md` `[proof-review]`, checks in `scripts/WALL_engine_s_conductor.py`
  (`[exact]` identities, Hilbert functions mod $\ell$, section budget; `[numerical]` ranks and eliminant roots). Lemma D (deficiency $\le4$ off $\Sigma_0\cup\{\mu_p\}$),
  Theorem 1 ($\operatorname{Sing}W_p$), Lemma C (conductor $\binom{p-2}2$: (ES-c) settled), Props 4.1–4.2 ($\Sigma_{00}$, $P_*$), Prop. O (ODPs), Theorem K$_S$
  (cov.gon $\ge q_p+2>2p$ for $p\ge8$; S118.4 Engine S row repaired), Theorem Ch$_S$ up to $A_n$-stable surfaces. Break point (ES-s).
- 2026-12-22 (Claude Code, tenth session; offset line + R5 scope): `Wall-Entry-Steps.md` `[proof-review]`, checks `[exact]` in
  `scripts/WALL_entry_degrees.g` (GAP transitive library) and `scripts/WALL_entangled_example.gp`. Theorem A (witness collapse for auxiliary fields with
  $N\not\subseteq\hat E$), Example 2.3 (entangled $J_t$, sharpness), Theorem C (entry step: $m\ge n$; $m=n\Rightarrow$ root adjoined; root-free $\Rightarrow m\ge2n$),
  Prop. 3.2, Cor. 4.1–4.3. Break point (NE).
- 2026-12-22 (Claude Code, review at Jason's request): `Wall-Review-2026-12-22.md`. No new mathematics. Verdict: discipline held; the R5 line
  drifted into a per-engine census of one-step exclusions (TS-Stable, TS-Adjoint, Chebyshev-Moment, Engine-S-Conductor), and the offset line's
  break point (HJ) has the shape of (B-ar). §0.1 exception-shaving clause added (also AGENTS §5.8). §4 next session reset: audit Entry-Steps,
  R5 from Entry-Steps Theorem C, one quadratic-layer session on the offset line, R4 once.
- 2026-12-22 (Claude Code, review addendum): Jason left the direction to the review. `Wall-Review-2026-12-22.md` §6: all wall effort on square
  certificates, in two arenas (B: base-field points with the generator moving; E: entangled auxiliary fields via root-free entry steps). The Ampleness
  Ladder assessment re-read: (A2) not recommended (overshoot); (A4) is the solvable case of Arena B. §4 reset accordingly.
- 2026-12-22 (Claude Code, R-d + R-c): `Audit-Entry-Steps-Odd-Towers.md` (all audited items pass; DM 5.2B citation replaced by a
  Bochert argument; C′ scope note) and `Wall-Quadratic-Layer.md` (Lemma Q1 [proof-review], checks `[exact]` in
  `scripts/WALL_quadratic_layer.py`; R-c stopped, neither outcome). Next: Arena E.
- 2026-12-22 (Claude Code, Arena E): `Wall-Witness-Traces.md` `[proof-review]` (Theorem T twisted traces; Cor. T1–T4; Prop. 4.1), checks in
  `scripts/WALL_witness_traces.gp` (`[numerical]` identities, `[exact]` degrees and one honest form). Pre-registered (F1): Arena E is target-equivalent
  and retired; the program has one arena (B). Next: Arena B with a named positive mechanism.
