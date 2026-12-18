# Wall-Sym: the wall needs only one root of each totally real $S_d$-polynomial over $\mathbb Q$

2026-12-18, Claude Code (Opus 5.5). This note follows `Wall-Arith.md` §6, Next 2 (the "L2-arithmetic inventory"): state the
strongest known global-field existence theorem in a shape that a closure under real trinomial roots can use. It is a
literature-and-proof session. No computation was run. The sources were read in full where they are quoted (see §5).

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* Which targets must a proof of the wall reach? The ledger's answer is all of $\mathbb Q^{\rm tr}$
  (S81.1, `(MS-tr)`), or real roots of $S_d$-polynomials over **number fields inside $F$** (S98.3, `(MS-Sym)`). The question
  here is whether a known theorem about points over large Galois extensions shrinks this target class to an absolute list
  over $\mathbb Q$.
- (ii) *Outcomes.*
  - If it does, the wall gets a new equivalent form. Targets with non-symmetric Galois groups ($A_n$, $\mathrm{PSL}_2(8)$,
    $\mathrm{PSp}_4(3)$, ...) leave the list of things a proof must handle. The disproof side gets a sharper shape.
  - If it does not, the S98.3 form stands.
- **Outcome: it does.** Geyer–Jarden–Razon (2017) and Jarden–Razon (2018) prove a PSC (here: PRC) theorem for fields
  that are "weakly symmetrically $K$-stably PSC". That hypothesis is checked by Hilbert irreducibility alone, and the
  points it uses have residue fields inside **totally real $S_d$-Galois extensions of $\mathbb Q$**. So:

> **Theorem S′.** Let $F\subseteq\mathbb R_{\rm alg}$ be closed under real roots of trinomials (e.g. $F=M,M_8,P$). Then $F$ is real
> closed iff every totally real irreducible $f\in\mathbb Q[x]$ with $\mathrm{Gal}(f/\mathbb Q)\cong S_{\deg f}$ has a root in $F$.

The degrees $\le4$ (for $M$) and $\le8$ (for $M_8$, $P$) hold already, so for $M$ the condition is $d\ge5$, and for $M_8$ and
$P$ it is $d\ge9$.

---

## 0. Notation and the cited results

- $\mathbb Q^{\rm tr}$: totally real algebraic numbers $=\mathbb Q_{{\rm tot},S}$ for $S=\{\infty\}$ (the maximal Galois extension of
  $\mathbb Q$ in which $\infty$ splits totally).
- $\mathbb Q_{\rm symm}$: the compositum of all Galois extensions of $\mathbb Q$ with group $\cong S_d$ for some $d$.
- $\mathbb Q_{\rm symm}^{\rm tr}$: the compositum of all **totally real** Galois extensions of $\mathbb Q$ with group $\cong S_d$.
  Then $\mathbb Q_{\rm symm}^{\rm tr}\subseteq\mathbb Q_{\rm symm}\cap\mathbb Q^{\rm tr}$.
- $O:=\{a\in\mathbb Q:|a|\le1\}$, the $\{\infty\}$-holomorphy set of $\mathbb Q$ ($O_{K,\mathcal V}$ with $\mathcal V=S=\{\infty\}$).
- $\mathcal H$: the set of pairs $(h,g)$ with $h\in\mathbb Q[T,Y]$ absolutely irreducible, monic in $Y$, $d=\deg_Yh$, and
  $g\in\mathbb Q[T]$, such that:
  - (1a) $h(0,Y)$ has $d$ distinct real roots, and $g(0)\ne0$;
  - (1b) $\mathrm{Gal}(h,\mathbb Q(T))\cong\mathrm{Gal}(h,\overline{\mathbb Q}(T))\cong S_d$.

**Definition (GJR17 Def. 12.1, symmetric case; JR18 Def. 1.1).** A field $\mathbb Q\subseteq M\subseteq\mathbb Q^{\rm tr}$ is
*weakly symmetrically $\mathbb Q$-stably PSC over $O$* if for every $(h,g)\in\mathcal H$ there is $(a,b)\in O\times M$ with
$h(a,b)=0$ and $g(a)\ne0$. If $M$ has this property, so does every field between $M$ and $\mathbb Q^{\rm tr}$.

**Cited theorem (GJR17 Prop. 12.4 and Prop. 13.3; JR18 Lemma 3.3, Thm 3.4).** Let $K$ be a global field, $S\subseteq\mathcal V$ with
$S$ finite and $\mathcal V$ a proper subset of the primes of $K$. If $K\subseteq M\subseteq K_{{\rm tot},S}$ and $M$ is weakly
symmetrically $K$-stably PSC over $O_{K,\mathcal V}$, then $M$ satisfies the strong approximation theorem. In particular, $M$
is **PSC**: every absolutely integral variety $V$ over $M$ that has a simple $K_\mathfrak p^\tau$-rational point for every
$\mathfrak p\in S$ and every $\tau\in\mathrm{Gal}(K)$ has an $M$-rational point. Prop. 13.3 covers varieties defined over a finite
extension $K'\subseteq M$ of $K$ (by Weil descent, Lemma 13.2), so $M$ need not be Galois over $K$.

For $K=\mathbb Q$ and $S=\{\infty\}$, $K_\infty=\mathbb R_{\rm alg}$. For $M\subseteq\mathbb Q^{\rm tr}$, every real embedding of a finite
$K'\subseteq M$ extends to an ordering of $M$, and every ordering of $M$ is archimedean. So "PSC for $S=\{\infty\}$" is exactly
**PRC** for such $M$. [Cited; the statements were read in the sources, §5. The PSC machinery of GJR17 (sheaves, stabilising
elements, Picard groups, about 80 pages) was not re-derived.]

**Cited theorem (Fried–Jarden, *Field Arithmetic*, 3rd ed., Thm 18.10.4, as quoted in GJR18 Thm 8.5; JR18 Cor. 2.5).**
$K_{\rm symm}$ is PAC for every Hilbertian $K$. GJR18 Example 9.1 states that the same holds for $K_{\rm symm}^{(m)}$, the
compositum of the $S_d$-extensions with $d\ge m$, and sketches the proof.

---

## 1. Theorem S: the totally real symmetric compositum is PRC `[proof-review]`, using the cited theorem

**Theorem S.** Every field $M$ with $\mathbb Q^{\rm tr}_{\rm symm}\subseteq M\subseteq\mathbb Q^{\rm tr}$ is PRC.

*Proof.* By the cited theorem and the inheritance remark, it suffices to show that $M_0:=\mathbb Q^{\rm tr}_{\rm symm}$ is weakly
symmetrically $\mathbb Q$-stably PSC over $O$. This is the argument of JR18 Lemmas 1.3 and 2.3, with $S=\{\infty\}$ and the
target field made explicit.
- Let $(h,g)\in\mathcal H$. The $d$ real roots of $h(0,Y)$ are simple. So there is $\delta\in(0,1]$ such that $h(t,Y)$ has $d$
  distinct real roots for every real $|t|<\delta$, by continuity of simple real roots.
- By (1b) and Hilbert's irreducibility theorem, the set $H$ of $a\in\mathbb Q$ with $h(a,Y)$ irreducible,
  $\mathrm{Gal}(h(a,Y)/\mathbb Q)\cong S_d$ and $g(a)\ne0$ is a Hilbert subset of $\mathbb Q$. Hilbert subsets of $\mathbb Q$ are dense in
  $\mathbb R$ [standard; FrJ Thm 13.3.5, used the same way in JR18 Example 2.2]. Pick $a\in H$ with $|a|<\delta$, so $a\in O$.
- Then $h(a,Y)$ is irreducible over $\mathbb Q$, has $d$ real roots, and has group $S_d$. Its splitting field $N_a$ is a totally real
  $S_d$-Galois extension of $\mathbb Q$, so $N_a\subseteq M_0$. Any root $b$ of $h(a,Y)$ lies in $M_0$. $\square$

**Remarks.**
- The proof uses exactly one member $h(a,Y)$ per pair $(h,g)$, and only one root of it. §2 exploits this.
- JR18 Theorem B states the PSC property for $K_{\rm tot,S}\cap K_{\rm symm}$. Theorem S is the same argument for the smaller
  field $\mathbb Q^{\rm tr}_{\rm symm}$: the Hilbert specialisation produces splitting fields that are themselves totally real.

---

## 2. Theorem S′ (equivalent forms of the wall) `[proof-review]`

**Lemma P (algebraic extensions of PRC fields are PRC).** Let $K$ be PRC and $L/K$ algebraic. Then $L$ is PRC.

*Proof.*
- **Finite $L/K$.** Let $V$ be an absolutely integral variety over $L$ with simple points in every real closure of $L$.
  - $W:=\mathrm{Res}_{L/K}V$ is absolutely integral over $K$: over $\bar K$ it is $\prod_\sigma V^\sigma$.
  - Let $R$ be a real closure of $K$. Then $L\otimes_KR\cong\prod R_i\times\prod C_j$, where the $R_i$ are the real closures of
    $L$ over $R$. So $W(R)=\prod V(R_i)\times\prod V(C_j)$, which has a simple point.
  - $K$ is PRC, so $W(K)=V(L)\ne\varnothing$.
- **General $L/K$.** $V$ is defined over some finite $L_0\subseteq L$.
  - Let $U\subseteq\mathrm{Sper}\,L_0$ be the set of orderings at whose real closure $V$ has a simple point. By Tarski, $U$ is
    defined by a first-order condition, so it is clopen.
  - The image $Y$ of $\mathrm{Sper}\,L$ is $\bigcap_{L'}Y_{L'}$, where $L'$ runs over the finite extensions of $L_0$ inside $L$ and
    $Y_{L'}$ is the image of $\mathrm{Sper}\,L'$. The hypothesis gives $Y\subseteq U$.
  - By compactness, some $Y_{L'}\subseteq U$. Then $V_{L'}$ has simple points at every ordering of $L'$, and the finite case gives
    $V(L')\ne\varnothing$. $\square$

(The ledger previously used Lemma P as "[Recalled]", in `Triage-Fi-PAC.md` §4. This is a proof.)

**Theorem S′.** Let $F\subseteq\mathbb R_{\rm alg}$ be closed under real roots of trinomials. The following are equivalent:
1. $F$ is real closed.
2. $\mathbb Q^{\rm tr}_{\rm symm}\subseteq F$: every totally real $S_d$-Galois extension of $\mathbb Q$ lies in $F$.
3. Every totally real irreducible $f\in\mathbb Q[x]$ with $\mathrm{Gal}(f/\mathbb Q)\cong S_{\deg f}$ has **a** root in $F$.
4. (*Infinitely-many-members form.*) For every $h$ with $(h,1)\in\mathcal H$, there are infinitely many $a\in\mathbb Q\cap[-1,1]$ such
   that $h(a,Y)$ has a totally real root in $F$.

*Proof.*
- (1)$\Rightarrow$(2)$\Rightarrow$(3) is trivial: a real closed $F\subseteq\mathbb R_{\rm alg}$ is $\mathbb R_{\rm alg}$.
- (3)$\Rightarrow$(4): in the proof of Theorem S, take $g$ vanishing at finitely many previously found values of $a$. The chosen
  $h(a,Y)$ is a totally real $S_d$-polynomial over $\mathbb Q$, so it has a root in $F$ by (3).
- (4)$\Rightarrow$(1):
  - Put $M:=F\cap\mathbb Q^{\rm tr}$. For $(h,g)\in\mathcal H$, (4) gives infinitely many $a\in O$ with a totally real root $b\in F$ of
    $h(a,Y)$, so $b\in M$. Choose one with $g(a)\ne0$. So $M$ is weakly symmetrically $\mathbb Q$-stably PSC over $O$.
  - By the cited theorem, $M$ is PRC. By Lemma P, $F$ is PRC.
  - By S98.3 (audited S121.5), a PRC subfield of $\mathbb R_{\rm alg}$ closed under real trinomial roots is real closed. $\square$

**Corollary S1 (the three closures).**
- $M=\mathbb R_{\rm alg}$ iff every totally real $S_d$-polynomial over $\mathbb Q$ with $d\ge5$ has a root in $M$. The cases $d\le4$ are
  solvable, so they lie in $L\subseteq M$.
- $M_8=\mathbb R_{\rm alg}$, resp. $P=\mathbb R_{\rm alg}$, iff the same holds with $d\ge9$. The cases $d\le8$ are steps of $M_8$.

**Corollary S2 (the complex half; `Wall-Complex.md` $W_\mathbb C$).** $W_\mathbb C$ holds iff every $S_d$-polynomial over $\mathbb Q$ has a root in
$T_\mathbb C(\mathbb Q)$. If the cited $K^{(m)}_{\rm symm}$-PAC statement (GJR18 Ex. 9.1) holds, it suffices to take $d\ge m$, for any
fixed $m$.

*Proof.* $T_\mathbb C(\mathbb Q)$ is normal over $\mathbb Q$, because its defining rule is $\mathrm{Gal}(\mathbb Q)$-invariant. So a root gives the
whole splitting field, and the condition gives $\mathbb Q_{\rm symm}\subseteq T_\mathbb C(\mathbb Q)$ (resp. $\mathbb Q^{(m)}_{\rm symm}$). That field is PAC
(FrJ 18.10.4, resp. GJR18 Ex. 9.1). Then `Wall-Complex.md` Thm 1, (3)$\Rightarrow$(1), applies. The converse is trivial. $\square$

## 2a. Corollary S3: no first open degree `[proof-review]`, from reading GJR17

**Claim.** For every $m\ge1$, Theorem S holds for $\mathbb Q^{{\rm tr},(m)}_{\rm symm}$, the compositum of the totally real $S_d$-Galois
extensions of $\mathbb Q$ with $d\ge m$. Hence, for $F$ as in Thm S′ and **any** $m$:
$$F=\mathbb R_{\rm alg}\iff\text{every totally real }S_d\text{-polynomial over }\mathbb Q\text{ with }d\ge m\text{ has a root in }F.$$

*Why.*
- In GJR17, Def. 12.1 is used in one place only. That is the proof of Prop. 12.3 (curves over $K$). Prop. 12.4 (varieties over
  $K$, via the reduction Lemmas 4.10 and 4.12) and Lemma 13.2 / Prop. 13.3 (varieties over $K'$, via Weil descent) reduce to it.
- In Prop. 12.3 the polynomial $h$ fed to Def. 12.1 is the minimal polynomial over $K(t)$ of a generator of $F/K(t)$. Here $t$
  is built from sections $s,s^*$ of $\mathcal O_{\bar X}(k)$ (Prop. 11.2, Part A of the proof of 12.3). So
  $\deg_Yh=[F:K(t)]$ is at least $d_k=\deg\mathcal O_{\bar X_K}(k)=(k/k_0)\,d_0$.
- Every constraint on $k$ that I found reads "$k$ a large (positive) multiple of $k_0$": Prop. 7.6 and (4a) there, Setup 9.3 (4e),
  Lemma 9.5, Setup 10.1, Prop. 10.6, Prop. 11.2 and Setup 12.2. Each lower bound is of the form "for all large multiples". So $k$
  can be chosen with $d_k\ge m$. Then Def. 12.1 restricted to $d\ge m$ is all the proof uses, and the proof of Theorem S
  supplies that.

*Caveat.* This is a reading of an 80-page proof for the shape of its quantifiers, not a re-derivation. The claim fails only if
some step fixes $k$ by an upper bound, and I found none. Tag: `[proof-review]`, source-reading.

**Consequences.**
- For $M$: if every totally real $S_d$-polynomial over $\mathbb Q$ of degree $d\ge100$ has a root in $M$, then $M=\mathbb R_{\rm alg}$,
  and in particular every totally real quintic lies in $M$. The route is non-constructive (PRC, then S98.3). **The wall has no
  first open degree:** no finite set of degrees is necessary for a proof.
- For the disproof side: if $M\ne\mathbb R_{\rm alg}$, then for every $m$ some totally real $S_d$-polynomial over $\mathbb Q$ with $d\ge m$ has
  no root in $M$. **Failures occur in unboundedly large degree.**
- The same holds for $M_8$ and $P$, and (Cor. S2 with GJR18 Ex. 9.1) for $W_\mathbb C$.

---

## 3. What changes on the wall map

| Node | Before | After |
| --- | --- | --- |
| Target class of the wall (S81.1 `(MS-tr)`; S98.3 `(MS-Sym)`) | all of $\mathbb Q^{\rm tr}$; or real roots of $S_d$-polynomials over **number fields inside $F$**, which depend on $F$ | **one root of each totally real $S_d$-polynomial over $\mathbb Q$** (Thm S′). The list is absolute: it does not depend on $F$. Only one root is needed, the signature is totally real, and the group is full symmetric |
| Non-symmetric totally real targets ($A_n$, $\mathrm{PSL}_2(8)$, $\mathrm{P\Gamma L}_2(8)$, $\mathrm{PSp}_4(3)$, $W(E_6)$, ...) | open rows of the INDEX table, e.g. P8 and $A_9$ nonics | **not needed by any proof of the wall.** They follow from it, but a proof never has to treat them. The paused fronts `totally-real-nonics` (P8 part) and `nonics-over-P` ($A_9$ part) are off the wall's critical path |
| First open case for $M$ (INDEX §2, "5, $r=5$, $A_5/S_5$") | $A_5$ and $S_5$ totally real quintics, over $\mathbb Q$ and over base fields | over $\mathbb Q$, $S_5$ only. $A_5$ quintics and all base-field cases follow from the $\mathbb Q$-list. By Theorem I (`Wall-Isaacs.md`) each target is decisive-hard with $q_{\min}=d$ |
| `Wall-Complex.md` $W_\mathbb C$, first open case "$A_6/S_6$ sextics over a number field in $T_\mathbb C(\mathbb Q)$" | stated | $W_\mathbb C\iff$ every $S_d$-polynomial over $\mathbb Q$ has a root in $T_\mathbb C(\mathbb Q)$. With GJR18 Ex. 9.1 this needs only $d\ge m$, for any $m$, so **$W_\mathbb C$ has no first open degree**: any finite set of degrees can be dropped |
| "First open case" of the real wall | totally real quintics ($M$), nonics ($M_8$, $P$) | **no first open degree** (Cor. S3): for any $m$, the targets with $d\ge m$ suffice. Small degrees remain the natural *tests*, but they are not *necessary* for a proof |
| Disproof side | non-density on a curve of genus $\ge6$ and $P$-gonality $\ge9$ over a non-finitely-generated field (S98) | **sharper.** If $F\ne\mathbb R_{\rm alg}$, there is a family $h\in\mathbb Q[T,Y]$ with geometric and arithmetic monodromy $S_d$ and an interval $J\ni0$ of totally real fibres such that **only finitely many rational $a\in J$** have a root of $h(a,Y)$ in $F$. A disproof must exhibit a one-parameter $\mathbb Q$-family of totally real $S_d$-fields that $F$ misses cofinitely (negation of Thm S′(4)) |
| L2-arithmetic inventory (`Wall-Arith.md` §6, Next 2) | "state the strongest known form of (c)" | done. The strongest known global-field existence theorem in closure-usable form is GJR17/JR18. It consumes (i) Hilbert irreducibility over $\mathbb Q$ with archimedean density and (ii) the global-field PSC machinery of GJR17. It supplies a target reduction, not a construction: it says *which* fields must be reached, not *how* |

**What this does not do.**
- It proves no new membership in $M$, $M_8$ or $P$. Every target in Thm S′(3) with $d\ge5$ (resp. $\ge9$) is still open, and
  by Theorem I each needs a sign-admissible decisive point (N1-key).
- It does not touch the RD meta-wall. Theorem S′ is a statement about the wall over $\mathbb Q$. Its proof uses global-field
  arithmetic, consistent with `Wall-Arith.md` Thm 3: an L2 proof must use such inputs. Whether an analogue holds over
  $F_0(c^0)$ was not examined; nothing depends on it.
- The order-free half: Cor. S2 restates $W_\mathbb C$, it does not decide it.

**Why "one root over $\mathbb Q$" matters for a proof.** Every earlier equivalent form needed targets over number fields
inside $F$, which is the self-referential piece of W3: to reach $\theta$ you must first reach the base field of $\theta$'s
polynomial. Thm S′(3) removes the base field, but not the self-reference: the decisive point for $\theta$ lives over some
reached field $E_j$. The quantifier shape is now
$$\forall f\ \text{(totally real, } S_d,\ \text{over }\mathbb Q)\quad\exists\ \text{a real tower over }\mathbb Q\text{ reaching one root of }f.$$
Thm S′(4) weakens it further: one family $h$ needs infinitely many members, not all of them, and the members may be chosen.

---

## 4. Open sub-questions (uniform; each changes a node)

1. **The degree threshold for the real case: settled by reading the source** `[proof-review]`, with the source-reading caveat
   below. See Corollary S3 in §2a.
2. **Use the freedom in (4).** For a given family $h$, a proof may choose the rational members $a$. Is there a family-level
   statement (for example, for the decisive surface of $h$ over the $T$-line) that yields infinitely many $a$ without being
   uniform in $a$? Uniform in $a$ is L1, which is excluded conditionally (`Wall-Arith.md`, `Wall-Ladder.md`). Pointwise in $a$
   is the wall. Thm S′(4) asks for "infinitely many": that is the middle ground, and it is untested.
3. **Outreach (for Jason).** The expert question (Q-a) of `Triage-Fi-PAC.md` gets a companion with a known positive half:
   "$\mathbb Q^{\rm tr}_{\rm symm}$ is PRC (by GJR17/JR18). Is $\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}$ PRC (Taylor's question)?" Thm S′
   says that the wall sits between them: $M$ is real closed iff it contains $\mathbb Q^{\rm tr}_{\rm symm}$. If Taylor's question has a
   positive answer, then $M$ is real closed too (`FRONT` §1 item 8).

Do not enumerate totally real $S_d$-fields over $\mathbb Q$ and test them for membership. Thm S′ does not make any single
field more important than before.

---

## 5. Sources and checks

- **[GJR17]** W.-D. Geyer, M. Jarden, A. Razon, *Strong approximation theorem for absolutely integral varieties over PSC
  Galois extensions of global fields*, New York J. Math. 23 (2017) 1447–1529. Read: abstract, §12 (Def. 12.1, Props 12.3,
  12.4 and the start of the proof of 12.3: $t=ss^*$ symmetrically stabilises, $k$ a large multiple of $k_0$), §13 (Def. 13.1,
  Lemma 13.2 by Weil descent, Prop. 13.3 for varieties over $K'$).
- **[JR18]** M. Jarden, A. Razon, *Strong approximation theorem for absolutely irreducible varieties over the compositum of
  all symmetric extensions of a global field*, Glasgow Math. J. 61 (2019) 373–380 (author's preprint of 18 May 2018, read in
  full). Def. 1.1, Lemmas 1.3, 1.4, 2.3, Cor. 2.4, Props 3.1, 3.2, Lemma 3.3, Thm 3.4, Thm B (PSC of
  $K_{\rm tot,S}\cap K_{\rm symm}$), Thm C ($K_{\rm symm}[\sigma]$ PAC and Hilbertian for almost all $\sigma$).
- **[GJR18]** W.-D. Geyer, M. Jarden, A. Razon, *Composita of symmetric extensions of $\mathbb Q$* (preprint, 14 Oct 2018):
  Thm 8.5 (cites FrJ Thm 18.10.4: $K_{\rm symm}$ PAC and Hilbertian), Example 9.1 ($K^{(m)}_{\rm symm}$ PAC, proof sketched via
  FrJ Thm 18.9.3), Prop. 9.3 ($\bigcap_{m\ge5}K^{(m)}_{\rm symm}=K^{(2)}$).
- Fried–Jarden Thms 13.3.5, 18.9.3 and 18.10.4 are cited through these papers. They were not opened.
- **Own steps:** the Def. 12.1 check for $\mathbb Q^{\rm tr}_{\rm symm}$ (§1), Lemma P, the equivalences of Thm S′, and Cor. S2.
  These are paper proofs, `[proof-review]`.
- **Caveat.** The JR18 abstract, and the cited form of Prop. 12.4, have the archimedean and non-archimedean inequalities in the
  conclusion swapped relative to the hypotheses. This is a typo in the source. It does not matter here, because
  $\mathcal V=T=S=\{\infty\}$ and only the PSC conclusion (Lemma 3.3) is used.
