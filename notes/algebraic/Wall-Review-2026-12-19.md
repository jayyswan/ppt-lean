# Wall-Review (2026-12-19): were the eleven Wall sessions progress, and is a new direction needed?

2026-12-19, Claude Code (Opus 5.5). Jason asked for this review: are the recent sessions useful progress toward the wall,
and should the direction change? It covers the eleven notes `Wall-L1` … `Wall-RD` (2026-12-17 to 2026-12-19). It also
contains this session's one piece of research: an independent audit of the keystone, Theorem I, and of the results built on
it (§2). No computation was run.

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* Theorem I (`Wall-Isaacs.md`) is the keystone of every wall result since latest+3. Theorem Y,
  Cor. Y2, Lemma 1 and Theorem B all apply it. The audit asks whether it, and the claims that rest on it, are correct as
  stated.
- (ii) *Outcomes.*
  - If Theorem I is wrong, latest+3 through latest+7 collapse, and the break point (Y-av) is not the break point.
  - If it is right, they move from `[proof-review]` to audited, and the map can be frozen with confidence.
- **Outcome:** sound. One definitional gap was found elsewhere, in `Wall-Arith.md` §0 ($\mathcal T_M(\mathbb Q)=M$ is asserted,
  not proved; §2.4). It is harmless for every exclusion result, and it needs a caveat for positive conclusions.

---

## 1. Verdict on the eleven sessions

### 1.1 What each one moved

| Session | Main result | Type | Status change on the wall |
| --- | --- | --- | --- |
| `Wall-L1` | A0 settled; $A_\mathbb C$, $A_\mathbb R$ recast as henselianity; Theorem D (families never make towers cheaper) | reformulation + scoped no-go | L1 is a method class, not a route |
| `Wall-A5` | radius ⟺ $F$-points on tower-data sets (Theorem C) | reformulation | L1 merges into W3 |
| `Wall-Arith` | generic-point transfer: the wall over a generic base gives $\mathrm{RD}(n)\le1$ | **conditional** exclusion (RD unbounded) | base-agnostic proofs excluded, conditionally |
| `Wall-Ladder` | one-variable completeness is RD-strength (Theorem E); transcendence-degree ladder | conditional exclusion | geometric nodes demoted, conditionally |
| `Wall-Complex` | $M=\mathbb R_{\rm alg}\iff W_\mathbb C\wedge\mathrm{CRT}(M)$ | equivalence (reformulation) | wall factored; neither factor decided |
| `Wall-Isaacs` | **Theorem I**: four real embeddings force a decisive step, for every real target and base | **unconditional theorem** | decisive-curve theorem extended from totally real targets to all $m\ge4$ targets |
| `Wall-Sym` | target class = totally real $S_d$-polynomials over $\mathbb Q$, any $d\ge m$ (GJR17/JR18) | **unconditional reduction from the literature** | non-symmetric rows off the critical path |
| `Wall-Members` | one member per family; member selection is RD-excluded | reformulation + conditional exclusion | S′(4) middle ground closed |
| `Wall-Twist` | decisive curves are constant twists (Theorem T); target-free form (Theorem Y); **Cor. Y2** | correction + equivalence + **unconditional no-go** | N1-key corrected; intrinsic invariants of function fields excluded |
| `Wall-BaseChange` | $(S_{2k},\text{fpf})$ is 4-real for $k\ge4$ (Theorem B) | unconditional group theory | one $\operatorname{Re}z$ of $Z^{10}-uZ+u$ already refutes (Y-av) |
| `Wall-RD` | catalogue of RD-conditional consequences; Theorem W (Zariski-wildness) | catalogue + one unconditional theorem | a true wall is Zariski-wild |

### 1.2 The blunt reading

- **None of the eleven changed whether the wall is true**, in either direction, for $M$, $M_8$ or $P$. That was expected.
  The plan counts no-go theorems and settled nodes as progress, and the sessions delivered some of those.
- **The real gains are four unconditional results:**
  - Theorem I with its corollaries;
  - the Wall-Sym target reduction;
  - Cor. Y2, which shows the needed property is reachability itself and not any property of the field;
  - Theorem W.

  Together with Theorem T's correction, they give a short, precise picture. For targets with $m\ge4$, the order-sensitive
  difficulty is entirely the existence of decisive points on the fixed curves $Y_\Pi$ over reachable fields.
- **About half of the output is conditional on "RD unbounded"** (`Wall-Arith`, `Wall-Ladder`, `Wall-Members` Thm R, much of
  `Wall-RD`). No $n$ with $\mathrm{RD}(n)>1$ is known. The newest literature only improves upper bounds: Reichstein–Scavia,
  arXiv 2612.01424, prove $\mathrm{RD}(n)\le n-2-\lfloor\sqrt{n-2}\rfloor$ (found by this session's search). So these
  exclusions rule out proof methods only under a hypothesis that is itself out of reach. They are worth having on file, but
  they are not leverage.
- **A new failure mode has replaced the old one: reformulation drift.** Since latest+3, every session's "Next" has been the
  same break point: N1-key, later (Y-av)$_{R(t)}$. None of the five sessions attacked it. Each one produced an equivalent
  restatement or a re-scoping instead (target-free, base-changed, member-free, RD-catalogued). This is the uniform-level
  twin of what PLAN-wall §0 was written to stop. A reformulation always yields a theorem-shaped output, just as a computation
  always yields numbers. The equivalences are correct, and the later ones change nothing about how hard the break point is.
- **Unaudited building.** Three corrections in eleven sessions (`Wall-Arith` §5 by Thm T, `Wall-Complex` Remark 4.2 by
  Thm I, `Wall-Twist` §4 by Thm B) show that results were built on `[proof-review]` claims before anyone checked them. §2 audits the
  keystone.

### 1.3 So: is a new direction needed?

**Yes, partly.** The map is finished enough. Every live route on it ends at one of two break points:
- **(B-ord)** (Y-av)$_{R(t)}$, the order-sensitive break point: can a real trinomial tower over $R(u)$ reach a decisive point on a
  fixed curve $Y_\Pi$? Its first instance is one $\operatorname{Re}z_k$ of $Z^{10}-uZ+u$.
- **(B-ar)** L2-arithmetic: sign-admissible points on fixed high-genus curves (twists of $W_\Pi$) over fields inside $M$ that
  grow without bound. W3 is this same self-reference.

More mapping will not move either one. The recommendation is in §3.

---

## 2. Audit of the keystone (this session's research)

### 2.1 Theorem I (`Wall-Isaacs.md` §1): **sound** `[proof-audited]` (independent session, same model family)

Checked line by line:
- **The tower groups.** $G_{j+1}\cong\mathrm{Gal}(NE_j/E')$ with $E'=E_{j+1}\cap NE_j$. This is the standard
  $\mathrm{Gal}(LF/F)\cong\mathrm{Gal}(L/L\cap F)$. Also $c\in G_j$ for all $j$.
- **First drop.** There is a first $j$ with $G_{j+1}\not\supseteq G^\infty$ and $G_j\supseteq G^\infty$. Correct.
- **(S) excluded.** The Galois closure of $E'/E_j$ lies in $NE_j$ and in the splitting field of the step polynomial, so its group
  is solvable. Hence $\mathrm{core}_{G_j}(K)\supseteq G_j^\infty\supseteq G^\infty$, because $G^\infty$ is perfect. Correct.
- **(O) excluded.** The chain $[G_j:K]\le8<q_{\min}\le[G^*:K\cap G^*]\le[G_j:K]$ is correct, since $c\in K\cap G^*$ and
  $K\cap G^*\not\supseteq G^\infty$.
- **Fixed-point bound.** $G^*/(K\cap G^*)\hookrightarrow G_j/K$ is $c$-equivariant. Real embeddings of $E'/E_j$ correspond to
  cosets $gK$ with $g^{-1}cg\in K$. Correct.
- **$E'\ne E_{j+1}$.** Otherwise the minimal polynomial $g$ of $t$ has at least 4 real roots, while a trinomial has at most 3: its
  derivative $nx^{n-1}+a$ has at most 2 real roots, and binomials have at most 2. Correct.
- **Blocks and parity.** Real roots per $c$-stable block $\equiv r\pmod 2$. With $r$ odd there would be at least 4 real roots;
  with $r$ even exactly one block holds exactly two. Correct.
- **Norm form.** $g=N_{E'/E_j}(g_0)$: both are monic of degree $[E_{j+1}:E_j]$, and $g$ divides the norm. Correct.

**Remark from the audit (scope; new, small).** Nonsolvability of the target is used **only** to exclude (S)-steps. In a tower
whose only steps are trinomials, the same argument shows that **any** real target whose Galois data has at least 4 fixed cosets for every
proper $K\ni c$ forces a decisive step, solvable targets included. Example: a totally real cyclic quintic over a field
$E_j\subset M$ that is not solvable over $\mathbb Q$. This matters for §2.4.

### 2.2 Theorem B, $k\ge7$ (`Wall-BaseChange.md` §2): **sound** `[proof-audited]` (same caveat)

Steps 1–5 were checked:
- **Step 1.** The class-sum formula for $\mathrm{fix}$ gives $[W:C_K(c)]\le6$.
- **Step 2.** Index $<k$ in $S_k$ forces $\supseteq A_k$. $[V:H\cap V]$ is a power of 2 and $\le6$, hence $\le4$. The
  $A_k$-submodules of $\mathbb F_2^k$ are $0,\langle\mathbf1\rangle,E_V,V$, so $H\cap V\supseteq E_V$.
- **Step 3.** The block argument via $\tau_{PQ}$ is correct.
- **Step 4.** The supports of $\sigma=(a\,b)(x\,y)$ and $\rho=(a\,a')(z\,z')$ meet only in $a$, so $(\sigma\rho)^2$ is a 3-cycle.
  Then apply Jordan.
- **Step 5.** If $k$ is odd, $c=(\mathbf1;1)\in K\cap V$ forces $K\cap V=V$. If $k$ is even, lifts of $\pi\in A_k$ have even weight. Either
  way each involution of $A_k$ lifts to a fixed-point-free involution of $K$. That gives at least $1+3\binom k4\ge106$ of them.

### 2.3 Cor. Y2 (`Wall-Twist.md` §2): **sound** `[proof-audited]` (same caveat)

Over $K=k(Y_\Pi)$ the pair partition is $K$-rational. $z'\in K(z)$ because $\mathrm{Gal}(\bar K/K(z))$ fixes the block of $z$.
The label group is $N_\Pi/B_\Pi=S_q$, since $B_\Pi=S_2^q$ is the kernel. At a $\Lambda$-point every pair is
conjugation-stable, so $c$ acts trivially on the labels. The no-go reading ("no intrinsic property of function fields of real
curves") follows.

### 2.4 Gap found: $\mathcal T_M(\mathbb Q)=M$ is asserted, not proved (`Wall-Arith.md` §0)

- $\mathcal T_M$ allows real roots of polynomials that are **solvable over the current field $E_j$**. $M$ (MO 518307) allows only
  trinomial roots over fields containing $L=\mathbb R\cap\mathbb Q^{\rm solv}$.
- Clearly $M\subseteq\mathcal T_M(\mathbb Q)$. The reverse inclusion needs $M$ to be closed under real roots of polynomials that are
  solvable over $M$.
- Degrees $\le4$ are fine: depressed cubics are trinomials, and totally real quartics need a cubic trinomial plus real square roots.
- A totally real cyclic quintic over some $E_j\subset M$ with $E_j$ not solvable over $\mathbb Q$ is a different matter. By the §2.1 remark it
  needs a decisive step in a trinomial tower, unless $L$-steps reach it. That holds only when $\theta\in E_jL$. So the reverse
  inclusion is **open**, and it looks like part of the wall itself.

**Impact.**
- **Exclusions and necessary conditions are safe.** This covers Theorem I, Theorem Y, Cor. Y1.2, Theorem 3 of `Wall-Arith`,
  Theorem W, and the RD transfers. All of them either bound every tower (and $M$-towers are $\mathcal T_M$-towers) or say "if
  $\mathcal T_M(k)$ is real closed then …", which $M$ real closed implies.
- **Positive conclusions land in $\mathcal T_M(\mathbb Q)$, not necessarily in $M$.** Examples: the converse in `Wall-Isaacs.md`
  Cor. 3, which uses "after solvable steps", and any "decisive point ⟹ membership" over a non-solvable base. For the wall of $M$
  as MO 518307 states it, the target is "$M$ real closed". A proof that $\mathcal T_M(\mathbb Q)$ is real closed would not
  give it, unless the $L$-steps there are restricted to $L$ or the inclusion is proved.
- **Fix.** Write $\mathcal T_M^{L}$ for the version whose solvable steps adjoin elements of $L$ only. Then $\mathcal T_M^{L}(\mathbb Q)=M$
  by definition. Theorem I holds verbatim for it (its (S)-steps are special cases). Use $\mathcal T_M^{L}$ whenever a membership in
  $M$ is claimed.

---

## 3. Recommendation: what to do instead

**R1. Freeze the map.** No new equivalent restatement of (B-ord) or (B-ar) counts as a session result. That includes
target-free, base-changed, member-free and RD-catalogued forms. A new rule in PLAN-wall §0.1 and AGENTS §5.7 says so. A
session that touches a break point must do one of two things:
- end with an attempted proof that breaks at a **new, smaller** point, written down;
- or produce an unconditional statement that is strictly weaker than the wall and is decided.

**R2. ~~Outreach~~: withdrawn (Jason, 2026-12-19).** Posting the questions hands the work to someone else. It is not a
research step for this project. The MO drafts stay on file and are not on the plan.

**R3. Cash in what exists: a consolidated write-up of the unconditional results.** Contents: Theorem I, Theorem B, Theorems T and Y,
Cor. Y2, Theorem W, the Wall-Sym reduction, the MO 214693 answer, and quintics with 1 or 3 real roots in $M$. Write it as one
paper-style note in which every proof is audited. This turns eleven `[proof-review]` notes into something an outside reader can
check. Writing it will also surface any further gaps like §2.4.

**Correction to R4 (added later the same day): (B-ord) does not decide the wall.**
- If (Y-av)$_{R(t)}$ holds, N1 follows, so the wall fails over generic bases. That makes `Wall-Arith` Thm 3 unconditional:
  every proof must be arithmetic.
- If (Y-av)$_{R(t)}$ fails, a 4-real element is reachable over $R(t)$. That says nothing about $\mathbb Q$.
- So (B-ord) is a **methods** node. The wall over $\mathbb Q$ sits at **(B-ar)**, and the main line is R5 below. Keep R4 only
  as a side line.

**R4 (side line). Attack (B-ord) from the constructive side, with a budget.** All five recent sessions came at it
from the obstruction side. Cor. Y2 has already ruled out intrinsic invariants there. The constructive side has never been tried.
- **Goal:** a real tower curve $C\to\mathbb P^1_u$ with a nonconstant, label-generic map to $Y_\Pi$ (for some $\Pi$) at a $\Lambda$-point.
  Equivalently, a reachable real field $E$ and $u'\in E$ such that $\mathrm{Gal}(Z^{2q}-u'Z+u'/E)\le S_2\wr S_q$, with nonsolvable
  image in $S_q$ and the conjugation pairing at the ordering.
- **Mechanism to test first:** silent steps (Theorem I does not constrain them) that build a correspondence curve inside the
  Isom-surface of the two $S_q$-covers over $\mathbb P^1_u\times Y_\Pi$.
- **Pre-registered stop.** Stop after 2 sessions if no step below "a curve in the Isom-surface reachable by silent steps" has
  been written down. Then record the exact obstacle and go to R3.
- **Outcomes.**
  - Success refutes (Y-av)$_{R(u)}$. That is the first evidence of either kind at the break point.
  - Failure at a written step gives the smaller break point that R1 asks for.

**R5 (main line). Attack (B-ar) directly: find a measure that decreases around the W3 loop.** Every positive route goes
around the same loop:
1. A 4-real target of degree $d$ needs a decisive point on a twisted decisive curve. Choosing that point in a fibre with one
   real point makes it silent, but its residue degree $D$ is at least the curve's gonality, so $D\gg d$.
2. A silent field of degree $D$ needs a point on its trinomial Tschirnhaus curve $\{p_1=\dots=p_{D-2}=0\}\subset\mathbb P^{D-1}$,
   which has degree $(D-2)!$. Its points are silent again, of larger degree.

The degree grows at every turn, so no induction closes. A proof needs a measure that strictly drops somewhere on this loop.
The other option is a step whose auxiliary point lies over a field already known to be inside $M$ and big enough to carry it,
in the way GJR's PRC theorem uses totally real $S_D$-fields. The first session writes the loop with exact degrees and then
tests candidate measures against it. Candidates: the real fixed-point count $m$ together with the 2-part of the index (see
below), and the height or discriminant of the auxiliary field relative to the target.

**Scoped no-go found this session (do not retry).** Closure under elements with exactly one real conjugate does not give
(MS-C), even with real points. Let $F_2$ be the fixed field of a 2-Sylow subgroup of $G_\mathbb Q$ containing $c$. Then:
- $F_2$ contains every element with exactly one real $F_2$-conjugate. Such an element has odd degree over $F_2$, and $F_2$ has
  only 2-power extensions.
- The Lind–Reichardt curve $2y^2=1-17x^4$ has real points but index 2: it lies in Sha[2], where period equals index
  (Cassels). So it has no closed point of odd degree, and hence no $F_2$-point.

The obstruction is the 2-part of the index. So (MS-2) cannot be cut down to its odd-degree half. `[proof-review]`; the
standard facts are cited, not re-proved. Scope: fields not assumed trinomial-closed.

**Not recommended:**
- more RD-conditional exclusions;
- more equivalent forms;
- reopening the degree fronts;
- the richness idea, closure under polynomials with at most $k$ real roots. It is dead for $k\ge2$ by S91.1/(MS-2): $q(x^2+s)$
  has 2 real roots. For $k=1$ it is trivially proper, by a Sylow-2 subgroup and parity. This session re-derived both before
  finding S91.1. They are recorded here only so that no one tries them again.

## Not checked / caveats

- The audits in §2 were done by a different session of the same model family that wrote the proofs. That is weaker than
  an audit by a human or a different model. The tag reads `[proof-audited]` with this caveat in CLAIMS.
- Standard facts were used without re-proof: Jordan's theorem, the $A_k$-submodules of the permutation module, Descartes' rule
  for trinomials, and the twist/Galois-descent formalism.
- §2.4 claims only that the inclusion is unproved. It does not claim that $\mathcal T_M(\mathbb Q)\ne M$.
