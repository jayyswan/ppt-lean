# Wall — is "$\mathbb Q^{\rm solv}$ ample" the right target? The ladder of sufficient statements, and a no-go for special points

2026-12-21 · Claude Code · Front 4 · Written at Jason's question: *should we attack "$\mathbb Q^{\rm solv}$ is ample" directly,
or find which weaker version suffices for $P=\mathbb R_{\rm alg}$?*

Status tags:
- §1 is bookkeeping. Every implication there is already in the repo or standard. It is recorded once so that no session spends
  time on it (PLAN-wall §0.1: a reformulation is not a result).
- §2 is new: a decided, unconditional no-go with stated scope, `[proof-review]`.
- §§3–4 are the assessment and recommendation.

## 0. Relevance gate

- **Uniform statement.** "Ampleness-type statements about $\mathbb Q^{\rm solv}$ are the right input for the offset line, for all
  totally real $S_D$ targets."
- **Outcomes.**
  - If the only known unconditional mechanisms for producing solvable points reach the curves $C_f$, then attacking a special case of
    ampleness is a live route.
  - If they provably do not, the ampleness route is a famous open problem with no foothold, and effort should go to the inductive
    number-field form (§1.3) instead.
- **Test.** §2 decides one of the two known mechanisms (special points). §3 recalls why the other (local conditions) is void.

## 1. The ladder (bookkeeping; no new result)

Notation: $E=\mathbb Q^{\rm solv}$; $f\in\mathbb Q[X]$ totally real, monic, group $S_D$, $D\ge m$ (Wall-Sym Cor. S3: any threshold
$m$ suffices); $\alpha$ a root; $\Omega$ the splitting field; $C_f=\{[v]\in\mathbb P(A):v^2\in\langle1,x\rangle\}$ (Ampleness §0).

### 1.1 The order-free chain

$$
\text{(A1) }\mathbb Q^{\rm ab}\text{ ample}\ \Rightarrow\ \text{(A2) }E\text{ ample}\ \Rightarrow\ \text{(A3)}\ \Rightarrow\ \text{(A4)}\ \Rightarrow\ \text{(A5)}\ \Rightarrow\ P=\mathbb R_{\rm alg}.
$$

- (A1)⇒(A2): algebraic extensions of ample fields are ample.
- (A3): every smooth curve over $\mathbb Q$ with a rational point has infinitely many $E$-points. This is a special case of (A2).
- (A4) **Solvable Kummer vanishing.** For every target $f$, the set
  $$Z_f=\{z\in E:\ \alpha-z\in E(\alpha)^{\times2}\}$$
  is infinite. Equivalently, $C_f(E)$ is infinite. Over $E$ the scalar $b$ is a square, so the certificate $v^2\equiv b(X-z)$
  normalises to $b=1$. Equivalently ($D\ge6$, Ampleness §4 and Theorem C), all $\alpha_j-z$ are squares in $E\Omega$: the
  stabiliser $A_{D-1}$ is perfect, so the sign character on it is trivial. Equivalently, $f(X^2+z)=\pm g(X)g(-X)$ with $g\in E[X]$.
- (A5) $|Z_f|\ge3D-7$, or one $z\in Z_f$ of degree $>3D-8$ (Ampleness Theorems A and C, improved by Nearby Poles to $3D-10$).
- (A5)⇒wall: Ampleness Theorem A together with Wall-Sym S′.

### 1.2 The bootstrap end

Replace $E$ by any conjugation-stable field whose real part lies in $P$. Over $P$ itself (Certificate Theorem P) the statement
"$C_f$ or $S_f$ has enough $P$-points" is **equivalent** to the wall. The converse direction holds because $C_f$ has the smooth
real point $[1]$. So no weakening sits strictly between "enough points over $P$" and the wall. The only freedom is in *which* field
the points are taken over.

### 1.3 The inductive form

This is the form the recent sessions actually use (Reciprocal Lift §4, Nearby Poles, Elliptic Shifts §§3–6). Fix $n\ge9$ and assume

> **IH$(<n)$:** every totally real $S_d$ polynomial over $\mathbb Q$ with $d<n$ has its real roots in $P$.

(The base case $d\le8$ is the degree-$\le8$ engines.) Elliptic Shifts §§3–5 prepares a totally real helper $J=\mathbb Q(t)$ with
group $S_k$, where $k=n-5$, or $n-4$ / $n-3$ in the preprint-free version. Its roots are in $P$ by IH. Then the target is drawn as
soon as

> **(CV$_K$)** for the input field $K$, *some* admissible preparation $(Y,t)$ has trivial unramified character
> $d=t^{n\bmod2}(Y+t)$ on $F=KJ$, i.e. $d\in F^{\times2}$ (or the §6 two-orbit comparison succeeds).

So **IH$(<n)$ ∧ (CV$_K$ for all totally real $S_n$ fields $K$) ⇒ IH$(<n+1)$**, and induction gives the wall.

What (CV) asks for is different from ampleness:
- it is about **number fields only**: one success among infinitely many explicitly parametrised fields $F=KJ$;
- it uses the toolkit (degree-$\le8$ engines, offsets, recursion on smaller degree), which the order-free chain (A1)–(A5) throws away;
- the wall may be true while (A2) is false. Routing the wall through (A2) means proving something possibly strictly harder than
  needed, and order-free.

**Answer to the "weaker version" question.** It is already settled. The sufficient statements are (A4)/(A5) in the order-free world
and (CV) in the inductive world. Anything weaker than "enough $P$-points on $C_f$" is the wall itself (§1.2). Further work on
"which version suffices" would be reformulation drift.

## 2. Proposition SP: no special-point supply for $C_f$ `[proof-review]`

The only unconditional theorem producing solvable points on a whole class of curves of positive genus over $\mathbb Q$ is
Çiperiani–Wiles (genus one, semistable Jacobian, everywhere locally soluble). It uses Heegner points over ring class fields of
imaginary quadratic fields, which are solvable over $\mathbb Q$. The natural transfer to $C_f$ is through a dominant map
$X\to C_f$ from a curve rich in special points: CM points or cusps on modular and Shimura curves, and torsion or cuspidal points on
Fermat curves. All of these lie over abelian extensions of CM fields, hence over $E$.

**Lemma 2.1.** Let $A$ be an abelian variety over a number field $k$, and suppose $\operatorname{End}^0_k(A)$ contains a field $T$
with $[T:\mathbb Q]\ge\dim A$. Then every simple $\bar k$-isogeny factor $B$ of $A$ with $\operatorname{End}^0_{\bar k}(B)=\mathbb Q$
is an elliptic curve.

*Proof.* Write $A_{\bar k}\sim B^r\times A'$, where $A'$ has no factor isogenous to $B$. Then
$\operatorname{End}^0(A_{\bar k})=M_r(\mathbb Q)\times\operatorname{End}^0(A')$. The projection of $T$ to $M_r(\mathbb Q)$ is
unital on that factor, hence nonzero, hence injective, since $T$ is a field. So $[T:\mathbb Q]\le r$. But
$[T:\mathbb Q]\ge\dim A\ge r\dim B$, so $\dim B=1$. $\square$

**Proposition SP.** Let $D\ge6$ and let $f\in\mathbb Q[X]$ be separable of degree $D$ with group containing $A_D$. Then $C_f$ is not
dominated over $\bar{\mathbb Q}$ by any of the following:
- a modular curve $X(\Gamma)$, for any congruence subgroup $\Gamma\subseteq{\rm SL}_2(\mathbb Z)$;
- a quaternionic Shimura curve over any totally real field;
- a Fermat curve.

More generally, $C_f$ is not dominated by any curve whose Jacobian is, over a number field, isogenous to a product of abelian varieties
$A_i$, each with a field of degree $\ge\dim A_i$ in its endomorphism algebra.

*Proof.*
- **The factor.** By the character decomposition of the $(\mathbb Z/2)^{D-1}$-cover (Kummer §3), $J(C_f)\sim_{\bar{\mathbb Q}}\prod_{|I|\ge4\text{ even}}J(H_I)$,
  where $H_I:y^2=\prod_{j\in I}(z-\alpha_j)$. Take $|I|=6$. The sextic is defined over the fixed field of the stabiliser of $I$, and its
  group there contains $A_6$ (Kummer Prop. 3.4 proof). By Zarhin, $\operatorname{End}_{\bar{\mathbb Q}}J(H_I)=\mathbb Z$, so $J(H_I)$
  is a simple abelian surface over $\bar{\mathbb Q}$ with $\operatorname{End}^0=\mathbb Q$.
- **Domination.** A dominant $X\to C_f$ makes $J(C_f)$, hence $J(H_I)$, an isogeny factor of $J(X)$ over $\bar{\mathbb Q}$.
- **The curves.**
  - $X(\Gamma)$ is dominated over $\bar{\mathbb Q}$ by $X_1(N^2)$, where $N$ is the level of $\Gamma$. $J_1(N^2)$ is $\mathbb Q$-isogenous
    to $\prod A_g$ over newforms, with the Hecke field of degree $\dim A_g$ acting.
  - Quaternionic Shimura curves over totally real $F$ have Jacobians $F$-isogenous to products of $A_g$ of ${\rm GL}_2$-type, with Hecke
    fields of degree $\dim A_g$ (Shimura; Jacquet–Langlands).
  - Fermat Jacobians are products of CM abelian varieties, with CM fields of degree $2\dim$ (Koblitz–Rohrlich).
- **Conclusion.** Lemma 2.1 makes every factor with $\operatorname{End}^0=\mathbb Q$ an elliptic curve. This contradicts
  $\dim J(H_I)=2$. $\square$

**Scope.**
- **Excludes:** producing points of $C_f$ over $E$ as images of special points (CM, Heegner, cusps, Fermat torsion) under a dominant
  map from these curves. The exclusion holds for every target with group $\supseteq A_D$, $D\ge6$, at every level and every map degree.
  The same argument applies to every curve $X$ admitting a nonconstant map to $C_f$, or to some $H_I$ with $|I|\ge6$.
- **Does not exclude:**
  - special points of higher-dimensional Shimura varieties used through correspondences. For example, CM points of $\mathcal A_2$ give
    genus-2 Jacobians, but not points on the fixed curve $H_I$.
  - Heegner-type points on auxiliary varieties that are not dominated in this way, such as the elliptic fibrations of Elliptic
    Shifts §1. That route uses rank growth, not special points.
  - Anything about $M$ or $M_8$ (there is no offset certificate there).
- **Not checked:** whether the $|I|=4$ factors are $\mathbb Q$-curves. The argument does not need it.

## 3. Assessment: do not attack ampleness of $\mathbb Q^{\rm solv}$ directly

> **Amendment 2026-12-22 ([Wall-Review-2026-12-22](Wall-Review-2026-12-22.md) §6.1).** This section is an assessment, not a rule.
> Reason 3 (overshoot) stands for full ampleness (A2). Reason 1 is not a reason under the project's goal. Reason 2 is scoped to
> the listed mechanisms. The §4 premise (density machinery makes (CV) the better bet) fell with Governing Field Theorem GF. By
> Entry-Steps Theorem A, (A4) is the base-field certificate problem with solvable residue fields, so it is part of the square
> certificate program (Arena B), not excluded.

1. **It is a well-known open problem.** Bary-Soroker–Fehm, *Open Problems in the Theory of Ample Fields* (arXiv 1106.1310), list
   ampleness of $\mathbb Q^{\rm ab}$ as open; it would imply the Shafarevich conjecture. Ampleness of $\mathbb Q^{\rm solv}$ is weaker
   and still open, and "$\mathbb Q^{\rm solv}$ PAC" is a long-standing conjecture. Even *existence* of solvable points on curves over
   $\mathbb Q$ is known only in low genus: Çiperiani–Wiles (genus one, semistable, locally soluble, Duke 2008) and Pál (low genus).
2. **The repo has no foothold on it.** Every tool built here (offsets, engines, Theorem P) concerns $P$, not $E$. The known mechanisms for
   points over infinite algebraic extensions are blocked for $C_f$:
   - **Local conditions** (Pop, Moret-Bailly: $\mathbb Q^{\rm tr}$, totally $S$-adic fields). $E$ has no local condition, and every local
     invariant is void on fields containing $L$ (S98.1).
   - **Low-degree fibres.** Gonality is monotone under dominant maps, and $C_f$ and $S_f$ have no curves of gonality $\le D$ apart from
     sign lines (Offset Gonality Theorem 1, $D\ge28$).
   - **Special points.** Excluded by Proposition SP.
   - **Finite formula lists.** Thin (Joint Witness).

   What is left is unstructured field growth. That is the open problem itself.
3. **It overshoots.** (A2) is order-free and concerns all varieties. The wall needs one explicit family, over a field ($P$) much larger
   than $E$.

## 4. Recommendation: best use of effort

**Main line: the inductive number-field statement (CV), attacked as an arithmetic-statistics / class-field-theory existence problem.**
- (CV) asks that one character out of an infinite, explicitly parametrised supply vanish. There is active machinery for statements of
  this shape: governing fields and Rédei matrices, Chebotarev in a fixed auxiliary field controlling a character along a family, as in
  Smith and Koymans–Pagano for 2-parts in families. None of it is known for these degree-$nk$ fields. Still, it is the right kind of
  hard: the induction closes on number fields, with no infinite-field arithmetic.
- **Named mechanism for the next session (write first).** A *governing field* for the character as $t$ varies. Find a fixed finite
  extension $G_K/K$, independent of the helper, such that triviality of $d$ on $F=KJ$ is decided by the Frobenius classes in $G_K$ of a
  finite set of primes attached to $t$. This removes the obstacle "split primes must be chosen before $J$". Pre-registered failure:
  show that no field governs the character, because its Rédei-type matrix entries are not Frobenius conditions in any fixed field. That
  failure would be a decided no-go for the governing-field method on this step.
- **Elliptic Shifts Theorem 1 is usable** (update 2026-12-22). The Sha input has an **external Lean proof**. In openai/math (commit 25d68c0), `lean/OAI/NumberTheory/ShaAV/Comparator.lean` proves `finite_tateShafarevich` for every abelian variety over every number field (full Sha). The definitions match the statement-only `lean/ComparatorChallenges/ShaAV.lean` word for word. A text audit of the 5,640-module import closure (only Lean and upstream Mathlib outside it) finds no `sorry`, no `axiom`, no `native_decide` and no kernel bypass (`scripts/EXT_lean_closure_audit.py`). Not yet kernel-checked here (`#print axioms` after a build). Jason's rule: an external result with a Lean proof
  may be used. So the $k=n-5$ version is available, alongside the version that needs only the first square.

**Cheap first test, already flagged open by Joint Families §7.** Do families exist at $r_0\le2$, where the base $X_{n,r_0}$ is rational
and Theorems U and E say nothing? A rational or elliptic family of preparations with trivial character over a field in $P$ would settle
(CV$_K$) for that input. A no-go would close the family question on the whole step.

**Not recommended:**
- a direct attack on (A1)/(A2);
- further sufficient-condition variants of §1;
- special-point constructions on $C_f$ (Prop. SP);
- outreach (Jason, 2026-12-19).

## References

- L. Bary-Soroker, A. Fehm, *Open problems in the theory of ample fields*, arXiv:1106.1310 (Sémin. Congr. 27, SMF).
- M. Çiperiani, A. Wiles, *Solvable points on genus one curves*, Duke Math. J. 142 (2008).
- A. Pál, *Solvable points on genus one curves over local fields*, J. Inst. Math. Jussieu (cited for the low-genus status, from its
  introduction).
- Yu. G. Zarhin, *Hyperelliptic Jacobians without complex multiplication*, Math. Res. Lett. 7 (2000) (as in Kummer §3).
- N. Koblitz, D. Rohrlich, *Simple factors in the Jacobian of a Fermat curve*, Canad. J. Math. 30 (1978).
- B. Poonen, *Gonality of modular curves in characteristic p*, Math. Res. Lett. 14 (2007), Prop. A.1 (monotonicity of gonality).
- Shimura, *Introduction to the arithmetic theory of automorphic functions*, Thm 7.14, for ${\rm GL}_2$-type factors of modular
  Jacobians.

These are cited from abstracts and standard statements, not re-read in full (PLAYBOOK hygiene).
