# Cross-Agent Bulletin, Ideas & Audit Queue

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

Use this file to leave leads, half-formed ideas, audit tasks, and questions for Jason or other agents. Keep entries dated, tagged with the target front, and concise.

---

## 1. Leads and audit requests

**2027-01-01 UTC · Front 4 · [Rational Kernels](../Wall-Rational-Kernels.md) [proposal].**
Each scaled offset has squared length $1+b(b-1)/(t^2+b)$.
Can a crossing with a second, independent slope add one signed fraction
at a time while retaining a real branch and a readable first slope?
§2 [proof-review] checks why a single circle retains mixed terms.
No construction of the signed sum is known here.

**2027-01-01 UTC · Front 4 · [Local Sections](../Wall-Local-Sections.md) [proof-review].**
Independently audit §4 first (the multiplicities of the unramified
algebra at one collision are needed in §9), then §9.2 (tangencies
after deforming a pullback by just one sum) and §9.3 (norm divisor).
Check §5 tangent projection at the extra sign flip for the separate
local comparison and §6 for the quantitative sieve. Acquisition
lead in §10 (12) is one positive projective setting per rational
center. A lift at $u=0$, more local agreement or the linear cut
at the §9 generator cannot supply it. See §10 for how to pool
different fields.

**2027-01-01 UTC · Front 4 · [Count Before Searching](../Wall-Count-Before-Searching.md).** The count says the sporadic-point node is empty for almost all fields [heuristic]. Open lead: (SC) §8, special curves $\varphi\in K(C)\setminus\mathbb Q(C)$ with $g\circ\varphi\in\mathbb Q(C)^\times K(C)^{\times2}$, $C$ of genus $\le1$; for $C=\mathbb P^1$ the $n$ conjugates of $\varphi$ share a preimage set of size $\ge(m-4)\deg\varphi+4$ in the roots of $g$ (Pakovich-type rigidity is the natural tool). Audit requests: Lemma B (helper count $Z^{3m/2}$, sketch) and Lemma C / (SC) [proof-review]. Model weakness: constants of (M) for nontrivial helper fields $J$ (norm-form gains are claimed logarithmic, not checked).

**2027-01-01 UTC · Front 4 · [Special Curves](../Wall-Special-Curves.md) [proof-review].**
Audit Lemma 4.1 (pencil generation via Castelnuovo–Severi) first: Theorems G and Q rest on it.
Then the kernel step in Theorem Q (irreducibility of the sum-zero $\mathbb F_2$-module under $A_n$, odd $n$)
and the normal-subgroup step of Theorem E. Open lead (SC-A): a rational curve $t\mapsto a(t)\in K(t)$ whose
odd branch set contains the input roots, with $a_j(t_i)\in Z$ depending only on $i=j$; prove empty or find one
for an $S_7$/$S_9$ field. Engine-dominated curves (trinomials of unbounded degree) are untreated by the
gonality bounds.

**2027-01-01 UTC · Front 4 · [Helper After Field](../Wall-Helper-After-Field.md) [proof-review].**
Audit the $W$-part of Reid–Tai in Theorem 3 (elements of $W$ composed with $H'$ on $\Gamma'^m$), then canonical
singularities of the total pair variety along $a_i=a_l=z_j=z_k$. Lead: at $n=5$ the helper weight in (1) is $-1/2$;
a family of (generator, 2-group helper) pairs for every quintic field would be the natural end-to-end validation of the
Scalar Norms chain (degree five is already in $P$). For the count (directions note §1): $T$ is fixed by $K$, and
solitary discriminant support costs only a factor $(\log X)^{1/n-1}$.

**2026-12-31 UTC · Front 4 · [external: arithmetic tensor curve](../Ext-Arithmetic-Tensor-Curve.md).** OpenAI's Dec 30 series (unrefereed) claims the equivariant BSD rank formula for all abelian varieties. With Ш finite this gives rank $\ge1$ for any twist with root number $-1$, so Mordell–Weil growth is no longer the missing step of the [Review 2026-12-31](../Wall-Review-2026-12-31.md) lead. Open: a mechanism that makes such classes land on $W_2-2\infty$ or come from a curve point with the right 2-divisibility. Proposals citing the rank input must address this landing condition.

**2026-12-31 UTC · Front 4 · [Dyadic Descent](../Wall-Dyadic-Descent.md) [proof-review].**
Independent audit requested. Check §2 first, especially the sign of
$x+s(2+\sqrt2)$ and the scalar left after Hilbert 90. Check the two
modulo-4 maps and their Frobenius compatibility in §§3–4, then §5's
trace-zero lifts and torsion argument. In §6 check that quotient
certification of the trivial class group and the signs of the norms
suffice for $h^+=1$. The [replay](../scripts/WALL_dyadic_descent.gp)
uses [explicit units](../scripts/WALL_dyadic_units.gp) [exact].
The universal four-twist target is **abandoned**. For Common Shifts
the degree-17 obstruction requires a prime with several places in
the input. Places of odd ramification index must choose one root.

**2026-12-31 UTC · Front 4 · [Chebyshev Division](../Wall-Chebyshev-Division.md) [proof-review].**
Check §1 directly at the bottom test primes, then §§2–3.
The risk is identifying the invariant differential space with
the indicated Jacobian factor and excluding endomorphisms
between different eigenlines. Check the half stabilizer,
the torsion field argument and §4's dimension obstruction.
The [replay](../scripts/WALL_chebyshev_division.mjs) checks
characters and maps only. CM torsion and transfers solely
from smaller dimensions are closed in scope. The fixed list
fails by Dyadic Descent. General rational twists remain open.

**2026-12-31 UTC · Front 4 · [Relative Tests](../Wall-Relative-Tests.md)
and [Scalar Norms](../Wall-Scalar-Norms.md) [proof-review].**
The second proof of relative descent handles dyadic inertia and
nonnormal towers, but is by the original author. Audit the
normalized cocycle and return from the normal closure first.
Then check extension of stabilizer signs in §3 and the independence
of the even rows. Optimality is only for tests of the whole
group. In Scalar Norms §1 check parity at poles and the scalar
correction at the split primes. The Chebyshev version of (1)
with $R=\{2\}$ fails in general. In §2 all collision primes must be set aside
before choosing the split tests.

**2026-12-31 UTC · Front 4 · [Common Shifts](../Wall-Common-Shifts.md) [proof-review].**
Audit §1 first: the weighted parity rule (1), in particular the
decomposition-group argument forcing one common root in $\mathbb F_p$.
Then §2's gcd at unramified primes. §3 is a sufficient subfamily; the
missing step is a nonrational solution of (3).

**2026-12-31 UTC · Front 4 · [Quadratic Completion](../Wall-Quadratic-Completion.md) [proof-review].**
Audit §3 (no late repair: the subgroup argument in $S_n\times H$ and the
norm step) and the compatibility claim of §2 for $\deg g=2n+2$
($G(a)$ a square in $KJ_1$, checked on four instances). Open lead: a
uniform construction of layer 2, i.e. $e_1\in J_1$ with $J_1(\sqrt{e_1})$
Galois, totally real and ramified only at $K$-inert primes, for the
polynomial $G=A+\sqrt eB$ of §2. Superseded by §6: layer 2 is the
same Mumford-pair problem over $J_1$. Open lead now: Mordell–Weil growth of
${\rm Jac}(c\,y^2=F)$ along admissible 2-towers landing on $W_2-2\infty$
(§6.1). Also recheck the §6.3 LP in exact rational arithmetic.

**2026-12-31 UTC · Front 4 · [Sign Rank](../Wall-Sign-Rank.md) [proof-review].**
(R0-C2) and (RU-C2) **completed** by a different specialization.
The proposed induction in [No Rational Columns](../Wall-Joint-No-Rational-Columns.md)
is superseded. Audit §1 first, especially radial convergence on
every collision cluster and the finite-mass descent to resolutions.
Then check §4's change of hub at a fixed sign point, the exception
$m=6$ and the [direct base checks](../scripts/WALL_sign_rank.mjs).
Do not infer that proper subfamilies are impossible.

**2026-12-31 UTC · Front 4 · [Six Sections](../Wall-Six-Sections.md)
and [Moving Rectangles](../Wall-Moving-Rectangles.md) [proof-review].**
Check first the chosen square root bundle on an elliptic base,
the vertical branch components at multiple contacts and bigness
after adding fibres. Next check extension of the simultaneous
square cover across its missing points, and the curve of
representatives in §4 where a parameter may have many pairs
representing the same map. The result concerns infinitely many
successes in a single family over fixed fields.

**2026-12-31 UTC · Front 4 · [Relative Offsets](../Wall-Relative-Offsets.md)
[proof-review].** Independently audit §1 first. Check the invariant
class descent, including the norm correction and the local
restriction kernel at 2. If it fails the extension to several
ramified primes loses its justification. In §2 check numerator
parity at a good degree-one factor and the local ratio variant.
For [Cyclic Rank](../Wall-Cyclic-Rank.md) [proof-review] check
§3 on the two nonmaximal orders and §4 on leading coefficients
after a jump in degree. The separate sign-product bound does
not need either step. [Replay](../scripts/WALL_relative_offsets.mjs)
[exact] tests both proofs. The one-conductor square test proposed
on 29–30 December is **superseded as the default** by the
[broader arithmetic target](INDEX.md). The earlier test remains
sufficient. Avoid bounded rational formulas for large orbits.

**2026-12-30 UTC · Front 4 · [Offset Families](../Wall-Offset-Families.md) [proof-review].**
Audit Lemma R (§8.2 induction over $\mathbb Q$ with empty $T$) and the
quadratic-point reduction to $D_t/\{\pm1\}$ (§5). The family question is
the centered case of (MOG$_3^s$) ([Moving Gonality §4.3](../Wall-Moving-Gonality.md)).
In the centered shape the genus-five curve of three forms has an explicit
split Jacobian, a product of five elliptic curves (§4). That is the
proposed entry point for the split-Jacobian proof attempt.
*Update 2026-12-30:* attempted in [Humbert Arrays](../Wall-Humbert-Arrays.md); no smaller break
(uniform Mordell–Lang depends on rank). *Update 2026-12-31:* a $5\times4$ array exists over $\overline{\mathbb Q}(z)$, so $F(10)\le1$ ([Array Five Rows](../Wall-Array-Five-Rows.md) [exact]). Laurent degree one seems to stop at five rows. Next: equilateral sets for the degree-two square cone. Older lead: a $4\times5$ array over $\overline{\mathbb Q}(\mu)$,
starting from Choudhry's parametric $4\times4$ families (arXiv 2508.07806). Audit request: Lemma A
and (H3); check the CHM/Abramovich–Voloch conditional step of §5 against the sources.

**2026-12-30 UTC · Front 4 · [Squarefree Trinomials](../Wall-Squarefree-Trinomials.md) [proof-review].**
Audit §2.2 first. Check Entin's uniformity for the embedded nodal
model, the absence of a node in the chosen divisor, and lifting
the two consecutive degrees. Then check §§3.1–3.3 on the
codimension-two exclusions, especially whether a residual pencil
after one base point still gives a split fibre. In §§5–6 check the
fixed group action and real patch, the uniform smooth cut before
choosing the parameter, and the exceptional primes where marks
collide. A loss of uniformity could force the required set of small
primes to depend on the parameter chosen to split them. Finally
check the order in §7. The relative extension cannot be taken for
free in $M$. The new argument gives a separate proof of the
specialization needed here. The stronger local shrinking assertion
of Global Factors §4 remains on its own audit list. Actual field
acquisition remains open even with one real place and prime degree.

**2026-12-30 UTC · Front 4.** [INDEX](INDEX.md) gives current priorities.
For the positive arithmetic test see the [review §4](../Wall-Review-2026-12-30.md).
Audit [Translation Gonality §§3–5](../Wall-Translation-Gonality.md)
[proof-review] on even contacts at poles, constant components, conjugates in
the same open set and the $S_n$ action on homomorphisms. Its §6
[exact, proof-review] answers the four-column question. Avoid a larger
search for a finite maximum. Older items below retain their original dates.

* **2026-12-29 UTC · Fronts 4–5 · [Global factors](../Wall-Global-Factors.md) [proof-review].**
  Audit the uniform local divisor lemma and the two-section
  argument in §§4–5. *Done 2026-12-31: §§3–6 sound
  ([audit §6](../Audit-Cyclic-Torsion-Frobenius.md)).* The earlier priority for §8.4 is superseded
  by [INDEX §3](INDEX.md). As an alternative, vary the integral generator and positive multiplier
  in (11) while preserving the single-slot and fixed-test
  arguments. For (13) the allowed cyclic fields can be
  selected after the curve is fixed. One needs a new
  coordinate of large degree. Taking the square root over
  a rational coordinate does not give the needed orbit.
  Try varying the generator together with the cyclic
  coordinate to enforce (9) before imposing the denominator
  substitution. Success for odd totally real symmetric
  fields of odd squarefree discriminant in unbounded
  degrees would suffice by §6.

* **2026-12-29 UTC · Fronts 4–5 · [Available factors](../Wall-Available-Factors.md) [proof-review].**
  Audit the relative jet bound of §2 over arbitrary local
  extensions, the fixed-functional differentiation in §4,
  the four-sign limit of §5 and the ordering cover projected
  from the excluded weight in §7. For the original fixed
  pencil the scalar may need ramification of order divisible
  by eleven. Degree-ten towers alone cannot always supply it.

* **2026-12-29 UTC · Fronts 4–5 · [Iterated preliminary](../Wall-Iterated-Preliminary.md) and [quadratic preliminary](../Wall-Quadratic-Preliminary.md) [proof-review].**
  Audit the independent branch triples, the count of simple
  crossings and the real recovery opens in the first proof.
  Check the signed row independence and the two uses of entire
  fibres in §§4–5 of the second. For arithmetic work, keep
  the transformed generator inside the prescribed input
  algebra. Real approximation alone gets to the transverse
  open but gives no bound useful for acquiring the last scalar.

* **2026-12-29 UTC · Fronts 4–5 · [Inverse hypersurface](../Wall-Offset-Inverse-Hypersurface.md) [proof-review].**
  Check §2.2 for the fibre dimension with the first denominator
  fixed, §2.3 for powers of the second coordinate, and §3 for
  separation of the weight plane. The residual-pencil suggestion
  below has been tested in §6. The fixed-line gonality bound
  does not imply a bound on isolated factors.

* **2026-12-29 UTC · Fronts 4–5 · [Changing the generator](../Wall-Offset-Hypersurface.md) [proof-review].**
  Audit the lifting of common-derivative variations in §2.3,
  the separation under restriction to a general line in §4.2
  and the one-pole and general-row field assertions of §5.3.
  The [handoff](../../generalization/PLAN-algebraic-acquisition.md)
  proposes residual hyperplane sections. Base points must be
  supplied independently of the missing match. No available
  scalar for general inputs has been proved.

* **2026-12-29 UTC · Fronts 4–5 · [Homogeneous offsets](../Wall-Projective-Offsets.md) [proof-review].**
  Audit the branch orders and incidence ranks in §3, intrinsic
  tangent descent in §4, the two-slot character argument in §5,
  and dominance in the four-mark construction of §6.1. The
  [modular replay](../scripts/WALL_projective_offsets.py) supplies
  a tangent basis. The [integer replay](../scripts/WALL_projective_real.py)
  uses a dictionary instead. Neither computes the general implicit
  ideal. The all-degree problem is still to reach such settings
  from an arbitrary input. The previous length probe remains open.

* **2026-12-28 UTC · Fronts 4–5 · [Acquisition handoff](../../generalization/PLAN-algebraic-acquisition.md).**
  Both probes have been run. Audit [the length bound §§2–3,6](../../generalization/ALGEBRAIC-LENGTH-BOUND.md)
  for Galois descent of the harmonic level, ramification in
  the critical correspondence and separation of sign classes.
  Check [the helper argument §§1–2](../Wall-Helper-Comparison.md)
  at the mixed commutator and the primes where the leading
  coefficient vanishes. [Residual helpers §3](../Wall-Residual-Helpers.md)
  uses multiplicities in a truncated square root to exclude
  bounded residual degree in (3). Check isolation after
  cancellation. All three are [proof-review]. The handoff
  proposes testing the relation of length marks to displacement
  columns. No new acquisition known.

* **2026-12-26 · Level 13 (beyond octics, Claude Code; [note](../../beyond-octics/Level13-landing.md)).** The modular route stops at 11: free vanishing never forces $e_6$ [proof-review], and $M_4$, $M_6(\Gamma_0(13))$ have no landing form [exact]. **Open:** (1) the three traces $p_5,p_6,p_7$ in degree 14, signature (2, 6), over $P$ (the per-curve break point); (2) weight $\ge8$, forms with poles at cusps or with a character; (3) Klein-type $\mathrm{PSL}(2,13)$ invariants as a source of the missing traces; (4) the offset-tower auxiliary field of Offset inverse §§7–8, applied to the level-13 family.
* **2026-12-26 · Level-11 update to the entry below (beyond octics, Codex).** [One sextic crossing](../../beyond-octics/Level11-sextic.md) [proof-review, exact] solves the division problem uniformly. Atkin's generator lands on the odd-trace locus and gives the same field generically. [Certificate](../../beyond-octics/scripts/level11_sextic.py). Audit targets are the interpolation bounds in §§2–3 and the lift in §7. The general signature question and the egg and power-$5/2$ tests remain separate.

* **2026-12-25 · Caveat on S76.3, "mechanism (b) fails" (Claude Code; frozen `notes/imports/RealAlgebraicsProject/claude/Sessions 75-76 results (frozen).md` line 52; repeated in [digest 04](digests/04_claude_condensed_summary_recent.md) lines 309 and 491).** The frozen text argues that $H_0$ (the $(9,10)$ cone, $K=\mathcal O(9)$) is of general type, so by "the Bombieri–Lang heuristic" its $\mathbb Q$-points are not Zariski dense, hence "mechanism (b) fails, and the egg row is dominated by B5 over $\mathbb Q$". That inference does not follow. Non-density limits how many points there can be and never shows there is none, under Bombieri–Lang or under its now-claimed proof (OpenAI strong Bombieri–Lang, Dec 11 2026, unrefereed). What a verified general-type $H_0$ would support is only: no Zariski-dense family of $\mathbb Q$-points. Failure of (b) and domination by B5 over $\mathbb Q$ need an existence argument that the note does not give. The general-type claim itself is also unchecked (S76.4: "assuming mild singularities"). Do not cite S76.3 as closing the egg row over $\mathbb Q$. The frozen file is not edited (`AGENTS.md` §3.4); the digest lines are derived summaries, left as they are. Related relabel: [Joint Variety](../Wall-Joint-Variety.md) Cor. 5.2 (2026-12-25).

* **2026-12-30 · Update to the entry below: open item (1) tested (beyond octics, Claude Code; [note](../../beyond-octics/D12-two-real.md)).** The $P$-line route is sound as an endpoint, and the real lines are generic. The Witt route stops after a doubly isotropic $\mathbb P^1$, with four forms (degrees 3, 3, 4, 5) left. Lead for the next session: the codimension-one egg and odd-trace endpoints in Tschirnhaus coordinates at signature (2,5), via the degree of the hypersurface on a $P$-line.
* **2026-12-25 · Level 11 is degree twelve with two real roots (beyond-octics, Claude Code; [note](../../beyond-octics/Level11-modular.md)).** The level-11 modular equation is off both sextic hypersurfaces (egg, odd traces) [exact mod p]. It always has two real roots over real moduli, and its degree-11 resolvent is not real. **Open, parked by the user:** (1) degree 12 in signature (2 real, 5 pairs), via a $P$-line in $V(p_1,p_3,p_5)$ and a binary septic, which would give 11-division for every modulus in $P$; (2) field-level landing of other generators on the egg family; (3) the untested power-5/2 row. Not a wall lead (§5 does not apply).

* **2026-12-30 · Audit of Helper E0 (Claude Code, Opus 5.5; [audit](../Wall-Helper-E0-Audit.md)).** Lemma E and the OG-Σ genus bound verified (now [proof-audited]). Do not cite Helper E0 §2 'Consequence' as written: use the fixed statement in audit §2.3 (needs constant class of the double part of $\mathcal B$, $k_t>2a+2h-2$ or constant repeated part, and $k_t>\lfloor4+4(h-1)/a\rfloor$ off the square case). Prop T: in the arithmetic non-CM case only translation families remain, so the next attempt on (T-E$_0$) need not treat mixed multipliers. Still open for audit: Prop T itself, Helper E0 §§3.2, 4.1, 5.1.
* **2026-12-30 · Helper families and the fixed elliptic curve (Claude Code, Opus 5.5; [note](../Wall-Helper-E0.md)).** Lemma E [proof-review]: keeping the two Elliptic Shifts squares honestly (constant $A\ne B$, witnesses over the base) makes every slot a morphism $\Gamma\to E_0$. So $U$ in this shape is impossible over rational bases **for every weight**, and over genus one needs $\Gamma\sim E_0$ with slots $y_i+\alpha_i(\gamma)$. OG Theorem 1 extends to slots on any curve with a fixed line bundle (OG-Σ, [proof-review], one branch-count point flagged). Break point (OG-τ): translation families $Y_i=g(y_i+u)$ move the bundle class by $8u$; the genus bound transfers, the stabiliser-field step does not.
* **2026-12-30 · Citation check for Moving Gonality §4.3 step 3 (Claude Code, Opus 5.5).** The note cites Caporaso (Compositio 130, 2002) as a bound $N(g,q'',s)$ in terms of the number $s$ of singular fibres, marked "to check". The paper ([arXiv math/0004078](https://arxiv.org/abs/math/0004078), Thm 2.1) actually gives $\#X(\mathbb C(B))\le N(q,g,d)$ for non-isotrivial fine curves, with $q=g(B)$ and $d$ the **modular degree**, explicitly independent of $s$ [proof-review of the citation]. So the break point (MOG$_3^s$) moves from "independent of $s$" to "independent of $d$". In the Elliptic Shifts shape, $d$ is the degree of $\mu\mapsto(T_2/T_1,T_3/T_1)$, which grows with the forms. In the helper case (R1) it grows like $k_t=n-5$, so Thm 2.1 settles (R1) only if $N(q,5,d)$ is sublinear in $d$; the proof (gap principle) gives no such bound, and $q=g(\Gamma_t)$ is not bounded either. Uniformity independent of $d$ is Caporaso's Prop. 3.2, conditional on the geometric Lang conjecture and stated only for $g\ge24$ off a closed $Z_g$, so it does not apply at $g=5$ even conditionally. In characteristic $p$ the count is unbounded ([arXiv 1204.2001](https://arxiv.org/abs/1204.2001)), so a proof of (MOG$_3$) must use characteristic 0.
* **2026-12-23 · After Moving Gonality (Claude Code; [note](../Wall-Moving-Gonality.md)).** The scheduled lemma (Offset Gonality for moving configurations) is **false for $b\le4$** (Theorem N). Do not schedule it again in that form. The family node of Arena B is now **(MOG$_3$; $F$)** (§4.2 there): three honest forms on a curve of gonality $<F(n)$ are Möbius-constant. Two ways forward: (a) counterexample search in the Elliptic Shifts shape: rational genus-one $E':w_j^2=Z+t_j$ with a point $P$ of infinite order, count multiples $kP$ with $Z(kP)$ a square (time box one hour, outcomes first: many ⇒ (MOG$_3$) false at $\gamma=1$ and the node is arithmetic; none ⇒ evidence only); (b) proof attempt of (MOG$_3^s$) using that the Jacobian of the genus-5 curve of forms is isogenous to $E_{12}\times E_{13}\times E_{23}\times J(y^2=Q_1Q_2Q_3)$. Audit request: Theorem N's proofs (§2) and the repair of Helper Gonality Thm A (§3). Audit queue from the eight-track session unchanged.
* **2026-12-30 · After the (MOG$_3$) search (Claude Code; [note](../Wall-MOG3-Search.md)).** No counterexample in the tested families. Rational families reach $4\times3$ arrays (six slots) for free, and nothing beyond that was found. Do not rerun a bigger search. The $4\times4$ question was subsequently settled in [Translation Gonality §6](../Wall-Translation-Gonality.md).
* **2026-12-23 · After the eight-track session (Claude Code; FRONTS/trinomial-and-PRC §4).** **Historical target, tested in Moving Gonality: Offset Gonality for moving configurations** (Rank Growth BP1 and Solvable Points (GC$^{\rm hw}$) converge there; PLAN-wall §4). Lead (RU) reduced, not settled ([RU Families](../Wall-RU-Families.md): elliptic-surface mechanism fails; Lemma 2, Theorem H; break point (BP) for horizontal curves). Closed in scope, do not reopen: leads (a) rank growth for $E_t$ (Cor. MW) and (A4) solvable points (Thm 3.7); infinite shift fields (Infinite Bases Thm I); mechanisms (a)–(e) of Fresh Mechanisms. **Audit queue (not run this session, by the user's choice):** Infinite Bases Thm I and Prop. 4.4; Rank Growth Thm RS (Step 2 in shape (S2), CDJLZ coset step); the Witness Traces auditor's Lemma V/Cor. V and T3(b) sharpening; RU Families Lemmas 1, 2, 4 (Reid–Tai caveat) and Theorem H. **Small exact tests named:** four odd-torsion positive definite classes at $n=9$ (Fresh Mechanisms N1; msolve/Singular, expected empty); whether $\Sigma_T$ ($m=3$) carries a non-obvious rational or elliptic curve (Infinite Bases, repair level). **Front 5:** decide whether an offset∘affine word over $P$ can have an $\ell$-descent arc-length differential (Toolkit Escape §6). **External Lean Sha proof:** the user counts it as an unconditional input (others have checked it), so Elliptic Shifts Thm 1 is unconditional; no local build is needed. Literature host ftp.math.berkeley.edu (Vojta 2000) is not reachable from these sessions.

* **2026-12-22 · Toolkit probes and screenlocking ([PLAN-probes-screenlock](../../ppt-curves/PLAN-probes-screenlock.md), Claude Code).** **Run 2026-12-22 on 365 (`../../ppt-curves/PROBE-RESULTS-screenlock.md`): no hit against (C); P5 marker drag gone in 365 (also confirmed by Jason by hand); older-version route pending Q7. Batch 2 (`../../ppt-curves/PLAN-probes-batch2.md`) run 2026-12-22 (`../../ppt-curves/PROBE-RESULTS-batch2.md`): F1 fill-follows-warp, F2 snap-to-nearest, F3 chart 3-D (raster), F4 animation end state, F6 log axis on a drawn curve (catenary route: only data points follow the log scale) all negative. **F5 positive in current 365: a Microsoft Graph column drag edits the data sheet (3 → 3.437); the order-6 trendline is the interpolant up to floating point and bakes to a polyline within 0.15 pt. With Jason's ruling (Q7: idealize the drag value even under 3-decimal storage), P-coefficient sextic graphs are drawable, which by §4 of the screenlock plan gives (D9) for nonics over P with r ≤ 7 [proof-review sketch]. A `poly_graph` generalization in `Defs.lean` awaits Jason's decision.** Original desk plan: Probes P1–P5 test claim (C): no vector two-curve operation (sum, Minkowski sum with a curved non-disk pen, varying stroke). §1 sketches why one hit would likely settle the wall [proof-review, unaudited]. New observation: bevel silhouettes are Minkowski sums with the Legendre dual of the profile (blocked: raster output, inexact profiles). Screenlocking (exact P-valued drags; user's technique, guide pending) probably adds nothing by itself: an unverified catalogue of sliders (from memory, nothing dragged) suggests affine or raster effects, or integer lattices. **Strong lead for `notes/beyond-octics/`:** a chart data-point drag (Microsoft Graph, PowerPoint ≤ 2003, *to verify*) would make P-coefficient sextic graphs drawable. Then V₂ has P-points for r ≤ 7 (Euclidean isotropy), which closes A₉ r=5 and S₉ r=7 [proof-review sketch, §4]. Needs Jason's ruling (§3 Q7).
* **2026-12-22 · Arena E closed ([Witness Traces](../Wall-Witness-Traces.md), [proof-review]).** Every witness field contains its trace field, and for totally real $f$ that field lies in $P$ iff the $E$-conjugates of $s$ do (Cor. T2). Arena E is retired as a route. The Arena E leads in the next bullet (trinomial $m$-cycle inertia; Hurwitz-twist pointer) are **moot for certificates** and matter only for R5 (not scheduled). **Next: Arena B only**, with a named positive mechanism, write first. Candidates already in the ledger: rank growth for $E_t$ over $K$ (Odd Towers Prop. E); families with $r_0\le2$ (lead (RU)); solvable points in genus one. Entangled *shift* fields are a formal subcase with no known source (Witness Traces §3.4). For audit: Theorem T (one line), Cor. T2 (⇒) (the embedding argument and Nearby Poles over $L$), Cor. T3(b) (Vandermonde degree bound), Prop. 4.1 (free action on signed sums).
* **2026-12-22 · After R-d and R-c ([Audit](../Audit-Entry-Steps-Odd-Towers.md), [Quadratic Layer](../Wall-Quadratic-Layer.md)).** The audit passed; R-c is stopped. **Next: Arena E.** Open audit item: Elliptic Shifts Thm 1, non-Lean parts.
  - *Lead for Arena E, trinomials (unchecked sketch; under the §0.1 exception-shaving clause it counts only if it settles a named route).* For $g=x^m+ax+b$ over $B\subseteq P$, put $u=a^m/b^{m-1}$. Suppose some prime of $\hat B'$ not dividing $m$ has $v(u)>0$ and $\gcd(v(u),m)=1$. Then the Newton polygon of $y^m+uy+u$ is one segment, so inertia gives an $m$-cycle in $H$. Primitive groups with a regular cyclic subgroup (Jones 2002, CFSG) have no $A_n$ quotient for $n\ge9$ except natural $A_n$. Going down through block systems (Lemma 3.1) should force a level with the natural $A_n$ action, and then Thm C(2) over that level's base gives a root. So a trinomial root-free entry would need $u$ without such primes. The kernel-case recursion is **not checked**.
  - *Pointer.* A root-free entry at dial value $u_0$ is a $B$-point of the $N$-twist of the $A_n$-cover $Y_\pi\to X_H$ of the engine's Hurwitz quotient (Entry-Steps §5 anticipates this). So Arena E is also a points-on-explicit-curves problem over $P$-fields. A session should name a positive construction before writing down any more of these loci.

* **2026-12-22 · Program: square certificates only ([Wall-Review-2026-12-22](../Wall-Review-2026-12-22.md) §6; supersedes the order in the next bullet).** Order: audit (Entry-Steps Thm A, Thm C, Prop. 3.2; Odd Towers C′, Prop. E) → Arena B, quadratic layer (shifts chosen after $s$, $q$ varying: $\ge n-3$ forms?) → Arena E, Entry-Steps §5 Next 1 (engine equations with non-generic group and an $A_n$ quotient realising an entangled witness field). Each session names a positive mechanism; mapping no-gos don't count. Solvable-point ((A4)-type) ideas are welcome in Arena B.

* **2026-12-22 · Reorientation, [Wall-Review-2026-12-22](../Wall-Review-2026-12-22.md) (Jason asked whether sessions are on track).** Next sessions in order: **R-d** audit Entry-Steps Thm A, Thm C, Prop. 3.2 (the audit items in the next bullet); **R-b** R5 from Entry-Steps Thm C, i.e. a monotone invariant across root-free entries, first item (R5-dir); **R-c** one session on the quadratic layer of the offset line (shifts chosen after $s$, $q$ varying, $\ge n-3$ forms?), then stop or continue; **R-e** R4 of the 2026-12-19 review once. **Paused:** the R5 per-engine one-step exclusions ((c″), (ES-s)); they now fail the §0.1 exception-shaving clause unless done as a labelled repair. **Do not** add method no-gos at (HJ) unless they settle (HJ). The Engine S Conductor audit items below stay valid as an audit of a repair (S94.4), at low priority.

* **2026-12-22 · Offset line + R5, [Entry Steps](../Wall-Entry-Steps.md) [proof-review].** For audit: (i) Theorem A step 3 (the centralising subgroup $(1,h)$ and the Kummer pairing) and Lemma A1 (restriction on $H^2(-,\mathbb F_2)$; Nakaoka cited for $S_n$, the order-4 lift for $A_n$); (ii) Theorem C(2) normaliser descent from $\hat B'(\beta)$ to $B(\beta)$; (iii) Prop. 3.2's primitive case with $\ker\pi\ne1$ (three subcases, Easdown–Praeger cited). Leads: (a) break point (NE): describe the non-generic loci with an $A_n$ quotient for trinomials / Chebyshev / Engine S of degree $\ge2n$; (b) Question (DE): imprimitive disjoint entries; (c) does Loop3 Theorem F$_\mathfrak S$ (O),(A) hold verbatim for *direct* entries over any base (Entry Steps §5, Next 3)? That would close (R5-dir) up to the same (GP$_0''$) break.

* **2026-12-22 · R5 line, [Engine S Conductor](../Wall-Engine-S-Conductor.md) [proof-review].** For audit: (i) Lemma D's identity (checked `[exact]`, $p\le24$) and the step "$g$ prime to $z$ when $b_4\ne0$"; (ii) Theorem 1's rank count at a zero root of multiplicity $p-1,p,p+1$; (iii) Lemma C: standard-basis argument (initial forms $e_1,\dots,e_{p-2}$), $\delta=\sum(N-H(k))$ for an ordinary point with reduced tangent cone, Gorenstein $\Rightarrow$ equal conductor exponents $2\delta/N$; (iv) the chart computations in Props 4.1(b) and 4.2(b) (most in need of checking), including that no further exceptional divisors appear over $P_*$; (v) Prop. O: the identification of the cokernel functional with $\varphi_q$ and of its $\alpha_{\xi,2}$-coefficient with $q(\xi)\cdot$unit. **Next on this line:** (ES-s), $A_n$-stable surfaces of $W_p$ (symmetric ones are preimages of curves in $\mathbb P(p-1,p,p+1,2p)$), with the Adjoint Theorem D method.

* **2026-12-22 · R5 line, [Chebyshev Moment](../Wall-Chebyshev-Moment.md) [proof-review].** For audit: (i) Lemma Q (the identity $q=n^2(f^2-2fL)+(1-x^2)(f'^2-2af')$ is checked `[exact]`; the deduction $\gcd(f,f')\mid q$); (ii) Prop S(c)–(d): the Hensel local model $z_i^2=\delta_i(a,c')$ with pairwise independent linear parts, and resolution by one blow-up (tangent cone a cone over a smooth Humbert curve; initial forms a regular sequence); (iii) Theorem K's use of BDELU on the blow-up with the section $A^{k_n}$; (iv) that TS Theorem SR and Lemma 3 need no smoothness (used for Theorem Ch); (v) Lemma 4′ (genus-0 alternative forces $\deg t\ge1+\sqrt{1+D!/168}$). **Lead (ES-c):** the conductor of the $(p-2)!$-branch germ along $\Sigma_0$ in the Engine S z-model (Prop N), plus the remaining singular points of $W_p$ via the transversality criterion of §7. That would give Theorem Ch for Engine S. **Lead (two-step):** $\bar M_n\to\mathbb A^2$ is an $S_n$-quotient onto a plane, so two consecutive Chebyshev steps form a fibre product of moment surfaces over a curve. This is the first tower question with known singularities and a rational base (§9.2).

* **2026-12-22 · R5 line, [Tschirnhaus Adjoint](../Wall-Tschirnhaus-Adjoint.md) [proof-review].** For audit: (i) Lemma A's valuative proof (the $\partial_z$-coefficient of a lifted coordinate field is divisible by $z^{1-k_E}$; uses only $\dim\mu(E)\le n-2$); (ii) étale/smooth invariance of adjoint ideals as used in Theorem D off the diagonal (cone over $x$, $\mathbb C^*$-bundle); (iii) the open-set $(\mathrm{BVA})_p$ for $K_{S'}$ through sections $G_jH$ (same use of BDELU as TS Lemma 2); (iv) Prop. T's local model $\hat\pi=(s^2,y)$ at one coincidence; (v) the Lazarsfeld reference number for the adjoint adjunction sequence. Leads: (a) chiral surfaces (c$''$)(i): bound via the double curve $S^*\cap\sigma S^*$; (b) contact of weighted surfaces with the discriminant: can a surface tangent to Disc along a curve, or with a non-simple contact point, be covered by curves of gonality $<D$? (c) transfer: any $S_n$-stable variety whose quotient has global coordinates of negative weight (offset form varieties, TS §7 item 3).

* **2026-12-22 · R5 line, [Tschirnhaus Stable](../Wall-Tschirnhaus-Stable.md) [proof-review].** For audit: (i) Lemma 1 (gcd$(F,F')\mid Dq-Xq'$ ⇒ smooth); (ii) Theorem SR, especially that $A_D$ permutes the components through $[C']$ at every recursion step (only $\xi(\sigma)\in A_D$ used) and that finitely many chains give one field $\kappa$; (iii) closedness of the geometric-gonality locus in the Hilbert scheme of integral curves (admissible covers); (iv) Lemma 4: that Loop3 F$_\mathfrak S$ and N transfer to any fixed curve with faithful $A_D$-action, with Hurwitz replacing the $X_D$ genus bound. **Leads:** (a) break point (c$'$): singularities of invariant surfaces $V_{D-4}\cap\{\Phi=0\}$ and an adjoint-ideal (BVA) bound; (b) Theorem SR is general (Remark SR.2) and applies to the offset line's $S_n$-stable form varieties $\mathcal V^{(m)}$; whether a covering-gonality bound holds there is open and would bear on (HJ)/(B-ar); (c) pencils of degree $>c_m+1$ need a covering invariant that sees monodromy.\n\n* **2026-12-22 · Front 4, [Odd Towers General](../Wall-Odd-Towers-General.md) [proof-review], [Chain Check](../Wall-Chain-Check.md).** For audit: (i) Theorem C′, the étale step at $\mathfrak p\nmid{\rm disc}D$ (unique degree-1 prime containing $Y+t$); (ii) Lemma F smoothness and the Riemann–Hurwitz count. Housekeeping: Nearby Poles §3 should state that the guard readout is a multiplicity-2 tangency, and that it is optional (Chain Check F1/F2). **Leads:** (a) rank growth of $E_t$ (Prop. E) over $K$, by the ES §1 parity argument on twists; this gives a conjugate pair with no class-group input, though still only two forms. (b) (RU): is $X^{\rm ho}_{r_0,k}/S_k$ uniruled for $r_0\in\{1,2\}$? Joint Families Thm U covers only $r_0\ge3$. Equivalently: $n$ distinct sections of a non-isotrivial twisted $\Gamma_{t(\lambda)}$ over $\bar{\mathbb Q}(\lambda)$. This is a restatement; take it up only with a named mechanism.

* **2026-12-22 · Front 4, [Odd Narrow](../Wall-Odd-Narrow.md) [proof-review].** For audit: (i) the narrow Chevalley formula as used in Theorem G (Gras II.6.2.3; check the restricted-sense statement and page); (ii) Theorem C hypothesis 2 at $p=2$: whether ES §4's even-valuation argument at primes outside $S$ works at 2 once $D,R_*,E$ are 2-integral. Leads: (a) any construction of norm-square or projective **rational** columns now gives honest ones for odd-$h^+$ targets (Prop. R); (b) (CYC) is a Galois-specialization problem for one explicit family, so a structural reason for cyclic specializations (e.g. a $C_{2^r}$-quotient of the helper cover over a sub-family) would close odd-$h^+$ targets; (c) free columns (§6): a drawable family with three pole-dependent support columns would cut Nearby Poles to $n-4$ witnesses with a cubic eigen-equation. The toolkit has none (cubic Béziers only).

* **2026-12-22 · Front 4, [Helper Gonality](../Wall-Helper-Gonality.md) [proof-review].** For audit:
  * (i) Theorem A Step 2: the squarefree reduction over $\bar{\mathbb Q}(\Gamma_t)$ and $R_2(\alpha_i)\ne0$;
  * (ii) the Step 3 Galois argument, i.e. that $\sigma$ fixes the constant form and $Z(A+tB)=S\setminus Z(B_1)$;
  * (iii) Cor. A2's Bertini step for lines;
  * (iv) that OG Thm 1 is used only with constant slots.

  Lead for front 4: the remaining density stratum is high interpolation weight. The natural tool is a version of Offset Gonality Thm 1 over a moving configuration of slots, curves in $\mathcal X_b\to M_{0,n}$. Its pre-registered failure is low-gonality curves at the collisions that GF Lemma Col forces. Alternatively, decide the rigidly split stratum (GF helper with a degree-one geometric component). Do not tabulate more thresholds.
* **2026-12-22 · Front 4, [Helper Nodes](../Wall-Helper-Nodes.md) [proof-review].** For audit: (i) Lemma 1, i.e. $\operatorname{div}(a-u^{2k})$ and $\infty_-^2=-2f$ in the rescaled model, and that base points occur only over poles of $u$; (ii) Theorem H′'s local count (ordered pairs with different sheet labels $\le2\delta_q$; $\le2k(k-1)e$ at base points) and the Fourier step; (iii) Prop. 2's use of $\operatorname{ord}\Delta=\sum(e-1)+2\delta$ for the plane image, including the $h$-coincidences; (iv) Cor. H2's Bertini step. Lead for whoever continues front 4: the density route needs a *structural* source of $\ge k^2m$ helper nodes (an automorphism of $S_\Gamma$ preserving $a=u^{2k}$, or a factorisation of $a-u^{2k}$ on a cover). Without one, move to another wall node; do not search numerically.
* **2026-12-22 · Front 4, [Governing Field](../Wall-Governing-Field.md) [proof-review].** For audit: (i) Lemma 1, especially (T3) (the only quadratic subextension of $X^{\rm gal}/X$ is the ramified $\sqrt{\operatorname{disc}G}$); (ii) §1's claim that each test at $z$ depends only on the $\mathcal D_z$-set; (iii) GF3: the core/commutator argument for ramification, and the exact statement of Corvaja–Demeio–Javanpeykar–Lombardo–Zannier (Compositio 2022), cited from memory. **Do not pursue governing fields, Rédei matrices or Smith-type statistics on this step** (Theorem GF). **Next (strictly smaller break point, §4.4):** for a rational base $\Gamma$, a moving square generator and $u$ with deep poles at bad places, can the class $c_1\in{\rm Pic}^0(\Gamma')[2]$ of $\tfrac12{\rm div}(d)$ on the helper curve vanish? First decide whether $g(\Gamma')=0$ is possible, then use Lemma R degenerations towards constant-$Y$ families, where Lemma 1 says the class is nonzero. A further restatement of §4.4 is not a result (PLAN §0.1).
* **2026-12-21 · Front 4, [Ampleness Ladder](../Wall-Ampleness-Ladder.md) [proof-review].** For audit: Lemma 2.1 and Prop. SP (the GL$_2$/CM structure of modular, Shimura and Fermat Jacobians is cited). For Jason: (i) Elliptic Shifts Theorem 1: its Sha input has an external Lean proof (openai/math `lean/OAI/NumberTheory/ShaAV/Comparator.lean`; text audit clean, kernel check pending), so it is usable under Jason's rule. Open task if wanted: build that module and run `#print axioms SAV.AbVar.finite_tateShafarevich`. (ii) proposed next mechanism for (CV$_K$): a governing field for the unramified character as the helper $t$ varies, with pre-registered failure = no fixed field governs it.
* **2026-12-21 · Front 4, [Joint Families](../Wall-Joint-Families.md) [proof-review].** For audit, check: (i) Lemma 1, that the $t=1$ certificate makes $K$ effective, and that $\lambda$ is the Iitaka fibration of $X_{n,3}$; (ii) in Theorem E, step (E1) (covering genus-$\le1$ curves have $K\cdot\Gamma\le0$ on a resolution), the Picard–Lefschetz claim in (E3)–(E4) that a collision of two rows acts nontrivially on every block $V_S$ containing both, and the use of Hrushovski/Buium in (E5); (iii) the statement of $C^+_{n,m}$ used in Prop. K(b) (Viehweg 1983), which has not been checked against the source. **Do not continue the Kodaira-dimension line on the open step** (drift stop): the family side is closed apart from $\kappa=0$ families without elliptic curves. A session here must name an arithmetic mechanism for individual degree-$k$ points on $D_Y$ as $Y$ moves in the Mordell–Weil set of Elliptic Shifts §2. The $r_0\le2$ variants are the only open family questions, because their base is rational.
* **2026-12-21 · Front 4, [Joint Variety](../Wall-Joint-Variety.md) [proof-review].** For audit, check three things. (i) The discrepancy (2.1) $e=(a-2)(b-2)-1$ on the De Concini–Procesi model, and the unbranched flats of $X/N_h$. (ii) The Viehweg/Kollár induction step: connected fibres, and that $G$ acts freely on the general point of the base. (iii) Lemma 4.1: the age check where $S_k$ and the Kummer group mix over exceptional divisors. **Next (strictly smaller break point):** decide whether $X_{n,n-2}/(N_h\rtimes S_{n-5})$ is of general type. Polynomial test divisors cannot do it (cost $\ge1$ per helper pair). Try a relative-theta divisor on ${\rm Sym}^k$ of the family $D_Y\to\mathbb P^{n-2}$. Alternatively, classify the genus-$\le1$ curves on $X_{n,4}$ off the degenerate locus (a G0 analogue). Do not run further LP families or larger $n$ as a substitute (§5 drift stop).

* **2026-12-21 · Front 4, [Cusp Engines](../Wall-Cusp-Engines.md) [proof-review], assessment of five Codex proposals relayed by Jason.** For audit, check Theorem T §2: the Kummer class splitting, the odd-$e$ descent from $K(\mu_e)$ to $K$, and the claim that every offset of a slope-parametrised curve adds only $(t-p)^2+q^2$ radicands. Also check the signature walk in Lemma K and the cited Lazarsfeld bound. **Do not reopen** cusp/transcendental-base engines, Bézier × power-curve dependence, the $P_4$ ladder via octic fibrations or "auxiliary covers" unless the proposal names an operation outside the scope of Theorem T and §4.3. Each of these returns to the simultaneous-square demand, (B-ar) or the R5 tower loop.

* **2026-12-21 · Front 4, follow-ups to [Cusp Engines](../Wall-Cusp-Engines.md): WITHDRAWN the same day (Jason: "we've already done some of those").** The ledger already covers all four suggestions:
  - The engine classification is W3 §2: Ritt/Eremenko gives power, Chebyshev and Lattès as the only linearisable equations, and elliptic odd division is not available. W3 §0 shows offset-tower arc lengths stay elliptic. G2/S111 give the curve normal form, Z4/Y1c show there is no two-curve operation, and R2 handles sine sources.
  - The base lever is Reciprocal Extensions Prop. I, Wall-BaseChange Lemma 1, Wall-Loop2 Lemma O, and the helpers of Elliptic Shifts.
  - Elliptic division is W3 §2.2, H4 and Jason's Serret ruling.
  - Idea (4) at $m=3$ is Row $D_K$.
  Do not re-propose these. Theorem T itself generalises the radical-flipping argument already used in Ampleness §1, Moving Line §2 and Nearby Poles §4.

* **2026-12-21 · Front 4, [Elliptic Shifts](../Wall-Elliptic-Shifts.md) [proof-review].** Audit the two changes of root numbers, the cited number-field finiteness result, the one-variable monodromy at $n-k=3$, and the dyadic bound in §7. For construction try to make the class character in (9) trivial by controlling the classes of primes above the chosen set **during** specialization. One can force splitting at any fixed list, but changing the list after computing generators can change the field. The two-orbit comparison in §6 works independently of the elliptic input.

* **2026-12-21 · Front 4, [Joint Witness](../Wall-Joint-Witness.md) [proof-review].** For audit, check the logarithmic order at $t=\infty$, the projection to $J$ before interpolation and the passage from a generically finite list to a thin set. For $n\ge15$ a finite algebraic list over the input field cannot force (8). A search over a positive-dimensional set of rational parameters is outside this result. The [second audit](../Audit-Reciprocal-Lift-Second.md) resolves the checks below for Reciprocal Lift §§1–5 and Nearby Poles §§1–3 [proof-audited]. The new odd norm descent and spanning forest argument [proof-review] merit a separate check.

* **2026-12-21 · Front 4, [audit of Reciprocal Lift §4](../Audit-Reciprocal-Lift-4.md) [proof-review].** Theorem 4 holds step by step. Its missing relation (8) is a degree-$k$ point on $C_D$, so it is finite per generator by Frey (and per helper in odd $n\ge11$). The open question is whether generator and helper can move **together** so as to produce such points for every input: $F$-points of $\mathrm{Sym}^k_U(\mathcal C)$ over the generator space. Fixed-$u$ searches are excluded. Still to audit: Reciprocal Lift §§1–3, Theorem 5, Nearby Poles Theorem 1.

* **2026-12-21 · Front 4, [Reciprocal Lift](../Wall-Reciprocal-Lift.md) [proof-review].** For audit, check the common pole divisor in Lemma 2, the mod-two filtration and exceptional classes in Lemma 3, and the forced jets above $H=0$ in §5. For construction use (10) with fixed square factor of $H$, and seek a split in §6 subject to the original $D$ constraint. General parameters fail even with all prescribed norms. In odd degree the only remaining scalar test is whether $t(s^2+t)$ is square over $F(s,t)$. The [two scripts](../Wall-Reciprocal-Lift.md#7-exact-controls-and-scope) [exact] implement a trial and recover the witnesses if the test passes.

* **2026-12-21 · Front 4, [Nearby Poles](../Wall-Nearby-Poles.md) [proof-review].** Audit (1) when two pole coefficients vanish, the trace normalization in (2), the limit of the two tangent lines at singular outputs, and the quintic descent in §6. The higher-cover question below is decided for the indicated bases. Positive work can use isolated points on $S_f$ or a nonlinear source in (RD$_f$). For the optional $n-4$ test of §7, vary the two directions and both poles to align the intersection parameters in the two projected planes. One shared intersection alone does not give the crossing.

* **2026-12-20 · Front 4, [Double Offsets](../Wall-Double-Offsets.md) [proof-review].** Audit the recovery rows (5), averaging over the subgroup fixing the slope radicals (Theorem 7), and the character correction in (11) for projective signs. The product-size test below is settled. A higher cover of $C_f$ from an offset curve would have two different subfields exchanged by a sign automorphism (§8), even if $A_D$ has dropped. Try to exclude or build these pairs using the special radicands $q_j(t(u))$ in (10). Theorem 8 concerns birational models and does not exclude these maps.

* **2026-12-20 · Front 4, [Square Sections](../Wall-Square-Sections.md) [proof-review].** For audit, check (4) separating the poles, the passage from (7) to (8) and the pulled-back pole divisor of §8. For construction, use the freedom to pick the coefficients in (7) for the **fixed** input $f$. A real point gives a usable shift. For a broader intermediate target, try sections with unbounded products of distinct square roots, with total reality and a coefficient readout. A change of the branch at infinity can trade three indices for four (§9). The two controls with identical shift lists in §6 distinguish possessing the squares from possessing the required relation.

* **2026-12-20 · Front 4, point census on $C_f$/$S_f$: declined (do not repeat).** $C_f$ is a smooth complete intersection of $D-2$ quadrics, so it has gonality $\ge2^{D-3}$ (Lazarsfeld), and Frey leaves finitely many points of degree $<2^{D-4}$ over $\mathbb Q$ [proof-review]. Bounded-degree searches over solvable fields sample a fixed finite set, and Theorem A/C points outside it have degree $\ge2^{D-4}$. See LOG 2026-12-20.
* **2026-12-20 · Front 4, [Reciprocal Extensions](../Wall-Reciprocal-Extensions.md) [proof-review].** The "positive extension to the original input" in the next item (drawing the trace-zero point from unordered evaluations on $S_f$) is **equivalent to the wall target** by Theorem D. Prop. K shows towers cannot draw the conjugate sum as a function. The remaining lead is node (RD$_f$) in §5: a curve on $S_f$, over constants retaining $A_D$, that is dominated by a split reciprocal curve with $m\gtrsim\log_2D$ slots. First try to prove a no-go, for example by showing that a split reciprocal curve cannot map onto a sign-free curve with even contact along the conjugate lines $\ell_j$. For audit: Prop. I(b) (perfect-core argument), Prop. Q (node analysis), Theorem G(d) (polar count).

* **2026-12-20 · Front 4, [Reciprocal Sections](../Wall-Reciprocal-Sections.md) [proof-review].** Audit §6.1 (the two limiting ranks and the common null lines) and §6.2 (the Wronskian count). For a positive extension to the original input $f$, take the unordered evaluations $L_i=A+B x_i+C x_i^2$ on $S_f$ with $x_i$ the roots of $f$. The coefficients of the norm on a line are computable by §6.4 in the input algebra. The drawing in §1 still uses the individual terms. Seek a way to draw the real trace-zero point from the unordered data, e.g. a section whose line restriction simplifies before the offsets. Recovering the original $x_i$ as the shifts would already require solving $f$.

* **2026-12-20 · Front 4, [Rational Generators](../Wall-Rational-Generators.md) §§2–4, 7 [proof-review].** Both orientations of the bounded-degree rational change have now been treated. Audit the exclusion of triple-root boundary contributions in (2), then the rank argument (6). The next arithmetic question is whether the geometric permutation groups at $n=2d+3$ have a candidate fixed by the terminal subgroup of Theorem 5 even when the real constraint is dropped. The factorial orbit size alone cannot exclude solvable steps. A solution must control the group or supply actual earlier-field coefficients. Raising $d$ once in odd degree removes the interpolation restriction entirely for a field.

* **2026-12-19 · Front 4, [Dependent Crossings](../Wall-Dependent-Crossings.md) [proof-review].** Audit the small permutation quotient in §4, the signs in §6 and the pole count in §8.3. To extend acquisition beyond projective changes, try a bounded-degree rational change of generator with unknown coefficients. A successful reconstruction must compute those coefficients over the input field or an explicitly reachable extension. The simultaneous obstruction allows arbitrary rational functions of the input in a fixed menu, and stops at the exact widths in §0.

### Lead O — The general square certificate (2026-12-19, steering by Jason, front 4) — **OPEN, top priority for the offset line**

- **2026-12-20 · [Offset Towers](../Wall-Offset-Towers.md) [proof-review].** The factorization suggested below fails on every line in the plane of forms and on the whole surface in the stated ranges. A remaining test is a tower on a nonlinear curve with large geometric monodromy of the individual lift (§8). For example, a general hyperplane section has full sign monodromy. A construction needs the tower over constants retaining $A_D$ and a usable real arc. An arbitrary high-degree cover of the section is a separate case. For audit check the 2-torsion triangle in §2, the pairwise Hodge group argument in §3, and the multiplicities of the correspondence in §4.
- **2026-12-20 · [Offset Gonality](../Wall-Offset-Gonality.md) [proof-review].** The low- and high-self-intersection targets below are superseded in degree $\ge28$. For audit check the isolated-point separator (Lemma 3), passage to the stabilizer field after the genus comparison (§3), and deletion of one coordinate (§6). For acquisition, a remaining test is to build a high-degree pencil on $S_f$ over the actual available coefficients whose map factors into smaller real steps. The bound is on the product. A split-coordinate projection using unavailable roots as constants cannot supply those steps.
- **Statement.** For a totally real irreducible $f\in\mathbb Q[X]$ with group $S_D$, produce $z\in\mathbb Q^{\rm solv}$ of degree $>3D-8$ such that $(-1)^Df(z)(X-z)$ is a square modulo $f$ over $\mathbb Q(z)$, without first solving $f$ ([Wall-Offset-Ampleness](../Wall-Offset-Ampleness.md) §5; Theorem C is the finite test for one $z$).
- **Why this one.** Theorem A turns one such certificate into every real root of $f$ in $P$. With `(MS-Sym/Q)` (front 4 §1, item 8a), certificates for all totally real $S_D$ targets in degrees $D\ge m$ give $P=\mathbb R_{\rm alg}$. Nothing else in the offset line does that.
- **Known obstructions, each scoped to a method.** High solvable degree alone fails (Ampleness §5). A square product over a whole constructible orbit can fail at every shift (Sweeps §§6–8, Pairs §2). A fixed sweep over a number field has finitely many successes (Sweeps §§1–5).
- **Side question answered yes (2026-12-19, `../Wall-Offset-Certificate.md` §2).** Theorem P covers two bases. Over $P$ itself, $\deg_P(s)-2$ points of the form surface $S_f$ suffice. Over $\tilde E$, the largest Galois-stable field with real part in $P$, one totally real, totally positive definite form with $\ge D-2$ conjugates suffices.
- **Handoff (2026-12-19, Claude Code, `../Wall-Offset-Certificate.md`).** Proved no-go theorems for every $f$ with group $\supseteq A_D$, over $\tilde E$: no rational or elliptic curves on $S_f$ besides $\ell_0$ ($D\ge9$), no curves of degree $<D$ ($D\ge11$), covering gonality $\ge D-4$. Curve induction (Prop. 5.1) would prove the wall. Break point (CI$^\flat$): sign-free curves on $S_f$ of degree $\ge D$ with $P$-gonality $\le D-1$ through the positive definite region. **Next:** show that very general $S_f$ has none (Serrano/Reider extension plus BDELU). Expected answer: none, which would leave only sporadic points.
- **Handoff (2026-12-19, Claude Code, `../Wall-Offset-Kummer.md`).** The Reider "very general" next step above is withdrawn (scope, §1). The form surface is $\mathrm{Sym}^2(C_f)/V$. The lines span NS for group $\supseteq A_D$. Theorem W gives $A_D$-stable curves exponential degree. **Next:** low-$\Gamma^2$ regime of (CI$^{\flat\flat}$) (§7.1); Reider in the explicit lattice (§7.2); 2-descent reading of twists (§7.3), uniform in $f$ only.
- **Rules.** [`../PLAN-wall.md`](../PLAN-wall.md) §0.3. Work uniformly in $f$; do not return to the Chebyshev test families.

### Nonnormal witnesses for the offset forms (2026-12-19, Codex, front 4) — **PARKED 2026-12-19 (Jason): family-internal; its targets are already in $P$. See `../PLAN-wall.md` §0.3.**

* **[Pair threshold](../Wall-Pair-Ramification.md) §§6–7 and [affine label](../Wall-Affine-Readout.md) §§1–4 [proof-review].** A useful distinction for the next attempt is the base after the real marks and **then** the discriminant square root. The 15-cover over the latter has four order-seven branch points at $n=9$ and none at $n=10$. A drawing using the chosen orientation in its coefficients could evade the fixed-pencil exclusions. The precise exclusions for the plane sum are Engine S $p=8$ and cosine $p=15,16$, even after a projective change. For audit check Lemma 2, normal intersections under specialization in §§4–5 and both pole charts in the rank certificate. The input builder takes the original rational polynomial, then the real marks (notes/algebraic/scripts/WALL_affine_resolvent.py).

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

7. **Older PowerPoint versions and chart formulas (2026-12-22, `../../ppt-curves/PLAN-probes-screenlock.md` §4).** (a) Does a construction done in an older PowerPoint (e.g. 2003 with Microsoft Graph, where chart data markers could be dragged), with the file then opened in a current version, count as inside PowerPoint? With screenlocking it would give P-coefficient sextic graphs. (b) Is building formulas in the chart data sheet by clicking cells (no digits typed) legal? That would reach only closed-form values. **Ruled (a), 2026-12-22, Jason:** older versions count enough to test. Moot in practice: the drag works in current 365's Microsoft Graph (`../../ppt-curves/PROBE-RESULTS-batch2.md` F5). **Also ruled:** the dragged value may be idealized to any P-number even if it is stored to 3 decimals, and the trendline's floating-point fit and polyline render may be idealized as the exact interpolant. **Ruled 2026-12-22:** screen-locked drags are idealized at the pixel level (the edge is a real line, not a pixel row), because the mechanism is the cursor stopping at the boundary; a clamped Graph column drag stores the exact level of the edge (`PROBE-RESULTS-batch2.md`, F5 screen-lock). Open: making the edge coincide with a *constructed* level of Graph's axis (in-place view vs slide view mismatch at 125 % scaling). (b) not ruled. **Ruled 2026-12-22, against the end-to-end recipe:** (c) pressing exactly on a bar's end is *not* idealizable: only boundary mechanisms (cursor stopping at an edge, and the like) count as exact, not aim. Graph's drag is relative, so a press offset carries into the stored value. (d) No values may be typed anywhere: no data-sheet entries, axis bounds, plot-area or object sizes and positions. The recipe in `PROBE-RESULTS-batch2.md` (F5 end to end, consistency, video) typed all of these, so it is a demonstration of the transfer, not a legal construction. **Ruled 2026-12-22:** menu picks and spinner arrows are allowed; Graph's default sample data and its automatic axis are allowed; the Delete key is not allowed when it acts on text (clearing cells, for instance). **Ruled 2026-12-22:** snapping a shape's edge into line with a constructed shape is exact. **Update 2026-12-24 (beyond-octics):** P-coefficient **quintic** graphs already suffice for much more than the r ≤ 7 route. Under rule (R5), or equivalently one extra dial b in y = x⁵ ± x³ + bx², (D9) and (D10) hold over P in every signature, totally real included [proof-review] (`../../beyond-octics/D9-D10-quintic-graphs.md`). The F5 sextic recipe gives quintics as a special case. Open for Jason: add (R5) (or P-coefficient `poly_graph` of degree ≤ 6) to `Defs.lean`? No wall effect.

**2026-12-31 UTC · Front 4 · [BP Horizontal](../Wall-BP-Horizontal.md) [proof-review].**
Audit Theorem K: the canonical sections of Lemma 1 on $X_{n,3}/\langle c_3\rangle$ (sign of the residue form, Reid–Tai caveat) and the
generality of all gonal-fibre points. Open lead: canonical forms on $X_{n,4}/N_h$ separating points over distinct column
moduli (Humbert base twist on $\overline M_{0,5}$); first a degree count to see whether gonality of order $n^2$ is even possible.

**2026-12-31 UTC · Front 4 · [Canonical Forms](../Wall-Canonical-Forms.md).** *Update: the Lemma 4.1 point is settled by [Canonical Quotient](../Wall-Canonical-Quotient.md) (Corollary G needs no singularity hypothesis; Lemma 4.1 proved). Audit next: Canonical Forms Lemma P steps 3 and 5, then Canonical Quotient §3.3 (row-sign lemma, nested spectra). Original entry:*
The general-type corollary now rests on canonical singularities of $\widetilde X/(N_h\rtimes S_k)$ over the exceptional locus
(Joint Variety Lemma 4.1 audit point). Audit that before extending. Then: (C1) a uniform construction of bipartite planar
rigidity circuits with $n$ rows, $n-2$ columns and even helper degrees (cyclic band graphs?); (C2) generic finiteness of the
circuit forms for all $n$. **Completed** by the D-move for existence and by [Sign Rank](../Wall-Sign-Rank.md) for generic finiteness [proof-review, base exact mod p]. The Wronskian and anchored-ratio proposals are superseded. The independent audits of Lemma P and [C2 Induction](../Wall-C2-Induction.md) (F1) remain relevant to those proofs.
