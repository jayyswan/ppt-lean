# Audit: Elliptic Shifts Theorem 1 (non-Lean parts) and its Sha input
2026-12-23 · Claude Code (subagent: audit) · Front 4 · audit

**Audited note.** [Wall-Elliptic-Shifts.md](Wall-Elliptic-Shifts.md). Its header line reads
"2026-12-21 · Codex (GPT-6) · Front 4 · Full $P$ route", and its Theorem 1 is tagged
[proof-review, external theorem in §1]. **Auditor.** A Claude Code subagent, independent of the author.

**Scope.**
- Theorem 1: the note's §1 (twists and parity) and §2 (doubling and density).
- The external Sha theorem it cites: the statement, what it covers, and the evidence that the proof is complete.
- Where Theorem 2 depends on Theorem 1.
- The uses in [Wall-Chain-Check.md](Wall-Chain-Check.md) and in Lemma Q1 of [Wall-Quadratic-Layer.md](Wall-Quadratic-Layer.md).

**Not audited:** the proofs of Theorem 2 in the note's §§3–7 (Lemma 3, valuations, class field theory, §6, §7). Only some
of their identities are spot-checked ([A8] below).

**Relevance gate (AGENTS §5.1).** Theorem 1 is a uniform statement: it covers every totally real $S_n$ field with $n\ge9$. It
supplies two of the square certificates for the current wall target, leaving $n-5$ still needed in Nearby Poles
([PLAN-wall.md](PLAN-wall.md) §4; [Wall-Review-2026-12-22.md](Wall-Review-2026-12-22.md) §6).
- If it passes, Theorem 1 can be cited with one named external input.
- If it fails, the count and Remark H fall back to the note's independent version ($n-4$).

Every computation below checks a step of the written proof (AGENTS §5.2, first bullet). None is a census.

## 0. Verdicts

| Step | Verdict | Tag and source |
|---|---|---|
| A. Algebra of §§1–2: identity (4), the twist, invariants, the three squares, signs, $B/A=b$ | **PASS** | [exact] `notes/algebraic/scripts/AUDIT_es_algebra.py` [A1]–[A7] |
| B. §1 root-number vectors (3), $(1,n)$ and $(1,n-1)$; exactly one twist with $(w_{\mathbb Q},w_K)=(-1,+1)$ | **PASS** | [proof-audited] §2.1–2.2 here; [exact] `notes/algebraic/scripts/AUDIT_es_rootno.gp` |
| C. §1 parity step: root number ⇒ parity of the Mordell–Weil rank over $\mathbb Q$ and $K$ | **CONDITIONAL** on the single input that $Ш(E_d/\mathbb Q)[2^\infty]$ and $Ш(E_d/K)[2^\infty]$ are finite. Given that input the implication **PASSES** | [proof-audited] implication (DD Cor. 5.8 / Thm. 1.2, hypotheses checked in §2.3). The input is [conditional] until the external Lean proof is kernel-checked (§3) |
| D. Rank conclusion: $\mathrm{rk}\,E_d(K)\ge\mathrm{rk}\,E_d(\mathbb Q)+1\ge2$ | **PASS** (given C) | [proof-audited] |
| E. §2: injection of the permutation module, Kronecker density, the real assertion, primitivity, fixed $A,B$ | **PASS WITH REPAIR** (notation only, R1) | [proof-audited] §1.2; [exact] [A4]–[A5] |
| F. Sha input: scope of the external Lean statement | **Covers the use**: every abelian variety over every number field, the classical $Ш$ | [exact] statement identity, `notes/algebraic/scripts/AUDIT_es_lean_statement.py`; [proof-review] Lemma S (formal Ш = classical Ш), §3.2 |
| G. Sha input: is the proof complete? | **Not verified by a kernel check.** The source text is clean in two independent passes | text scan, `notes/algebraic/scripts/AUDIT_es_lean_closure.py`. No build, comparator run or `#print axioms` (§3.3) |
| H. Theorem 2 | Depends on Theorem 1 only through (1) and the density of conjugate tuples. §§3–7 were not audited | [exact] spot checks [A8] |
| I. Wall-Chain-Check (uses formula (4) at planted points) | **PASS**, independent of the Sha input | [exact] [A1], [A4], [A7] |
| J. Lemma Q1 (Wall-Quadratic-Layer) | **PASS**, pure algebra, independent of ES §1 | [proof-audited] §5; [exact] [A6] |

**Errors found: none of substance.** One notation repair (R1). Two clarifications, no change of content:
- **C1.** The minimal arithmetic input is the 2-primary part.
- **C2.** The "5,640 modules" figure recorded in the ledger is the union of two import closures.

## 1. Algebra and the doubling step (note §2)

### 1.1 Identities [exact]

`notes/algebraic/scripts/AUDIT_es_algebra.py` was run with SymPy 1.14 in about 2 s; the output is in `AUDIT_es_algebra.out`. Every point
is computed independently of the note's formulas, using the chord-and-tangent law and Weierstrass invariants built from
$a_1,\dots,a_6$.

- **[A1]** For $y^2=(X-e)(X-e')(X-e'')$ and $U=(X,y)$ with $y\ne0$, the note's (4)
  $w_e(U)=((X-e)^2-(e-e')(e-e''))/(2y)$ satisfies $w_e(U)^2=x([2]U)-e$. This holds for all three roots with generic $e$'s.
- **[A2]** $E_d:\ y^2=X(X+d)(X+bd)$ is the quadratic twist of $E:\ y^2=X(X+1)(X+b)$ by $d$, via $(X,Y)\mapsto(dX,d^2Y)$.
- **[A3]** The invariants are:
  - $c_4(E)=16(b^2-b+1)$ and $\Delta(E)=16b^2(b-1)^2$;
  - $c_4(E_d)=d^2c_4(E)$ and $\Delta(E_d)=d^6\Delta(E)$.

  Modulo a prime dividing $b$, the reduction is $y^2=X^2(X+1)$. Its node at $(0,0)$ has tangents $y=\pm X$, so the reduction is
  split multiplicative, and $c_4\equiv16$ is a unit there.
- **[A4]** Take $A=d$ and $B=bd$. Then $Y=x([2]U)=w_0^2$, $Y+A=w_{-A}^2$ and $Y+B=w_{-B}^2$, and all three witnesses lie in the
  field of $U$. Also $B/A=b$, and $0<A<B$ when $d>0$ and $b>1$.
- **[A5]** On the positive branch $X>0$, $y>0$, the function $w_0=(X^2-AB)/(2y)$ tends to $-\infty$ as $X\to0^+$ and to $+\infty$
  as $X\to\infty$. It is continuous in between.
- **[A7]** Sanity check of the signs: $d=5$ and $U=(5/4,75/8)$ give $s=-31/12$, $Y=961/144$, $Y+5=(41/12)^2$ and $Y+10=(49/12)^2$.

### 1.2 The doubling and density argument [proof-audited]

Re-derived step by step.

1. **Choosing $P_1$.** Choose $P_0\in E_d(K)$ outside $E_d(\mathbb Q)\otimes\mathbb Q$. It exists by D. Choose
   $Q\in E_d(\mathbb Q)$ of infinite order. It exists because $\mathrm{rk}\,E_d(\mathbb Q)$ is odd. Then
   $\mathrm{Tr}(P_0+jQ)=\mathrm{Tr}(P_0)+njQ$ is torsion for at most one $j$. **Both** rank conclusions are used: the rational
   point gives the trace, and the excess over $K$ gives $P_0$.
2. **Injection.** Let $\sigma_i:K\to N$ be the embeddings, where $N$ is the normal closure, which is totally real.
   - The map $\mathbb Q^n=\mathbf 1\oplus V\to E_d(N)\otimes\mathbb Q$, $e_i\mapsto\sigma_iP_1$, is $S_n$-equivariant.
   - $\mathbf 1$ maps to the trace, which is nonzero.
   - If $V$ mapped to zero, then all $\sigma_iP_1$ would agree in $E_d(N)\otimes\mathbb Q$. Then $P_1=\frac1n\mathrm{Tr}(P_1)$
     would lie in $E_d(\mathbb Q)\otimes\mathbb Q$, and so would $P_0$, which is false.
   - $V$ is irreducible, by the note's transposition argument. Since $\mathbf 1\not\cong V$, the only submodules of
     $\mathbf 1\oplus V$ are $0$, $\mathbf 1$, $V$ and $\mathbf 1\oplus V$. So the kernel is $0$.
3. **Density.** Fix a real embedding $\iota:N\to\mathbb R$; it is injective on $E_d(N)$.
   - $[2]$ maps $E_d(\mathbb R)$ into the identity component $E_d(\mathbb R)^0\cong\mathbb R/\mathbb Z$.
   - Suppose the closure of $\{(\iota\sigma_i[2m]P_1)_i:m\in\mathbb Z\}$ in $(E_d(\mathbb R)^0)^n$ were proper. Then a nonzero
     $a\in\mathbb Z^n$ would satisfy $\sum_i a_i\,\iota\sigma_i([2]P_1)=O$.
   - That would give $\sum_i 2a_i\sigma_iP_1=O$ in $E_d(N)$, contradicting step 2.
4. **The real assertion.** $w_0$ maps the positive branch onto $\mathbb R$ ([A5]), and the branch is open in
   $E_d(\mathbb R)^0$. So for any open intervals $I_i$, the set $\prod_i\{P\in\text{branch}:w_0(P)\in I_i\}$ is a nonempty open
   subset of the torus, and step 3 gives an $m$ with all conjugates inside it.
   - Since $w_0$ has rational coefficients, $\iota\sigma_i(s)=w_0(\iota\sigma_iU)$.
   - Prescribing $s_i\in(\sqrt{\alpha_i},\sqrt{\beta_i})$ puts $Y_i$ in any box $\prod_i(\alpha_i,\beta_i)\subset(0,\infty)^n$.
   - Disjoint boxes give $n$ distinct conjugates, so $\mathbb Q(Y)=K$.
5. **Order of quantifiers.** $b$, $\ell_0$, $\ell_1$, $d$, $P_0$, $Q$ and $j$ are chosen before the box, and only $m$ depends on
   it. So $A=d$ and $B=bd$ are fixed, as the theorem claims, and $B/A=b$ lies in the prescribed interval.

**Repair R1 (notation).** The note writes "the tuples of conjugates of $[2j]P_1$ are dense". Here $j$ is already fixed by
$P_1=P_0+jQ$. Read instead: "the tuples of conjugates of $[2m]P_1$, $m\in\mathbb Z$, are dense". The variable $m$ must be fresh.
With this reading the argument is complete.

## 2. Twists, root numbers and parity (note §1)

### 2.1 The cited root-number theorem, with its exact hypotheses

The note cites [Cowland Kellock–Dokchitser, arXiv:2303.07883, Thm 2.3](https://arxiv.org/abs/2303.07883). CKD attribute
(ii)–(vii) to Rohrlich (CRM Proc. 4 (1994) §19; Compos. Math. 100 (1996) Thm 2). They say (i)–(v) and (vii) appear as written in
T. & V. Dokchitser, Annals 172 (2010), Thm 3.1. The theorem is stated for $E$ over a local field $K_v$ of characteristic 0 with
residue field $k$. The cases used are:
- (ii) good reduction gives $+1$;
- (iii) split multiplicative reduction gives $-1$;
- (v) additive, potentially multiplicative reduction with $\mathrm{char}\,k\ge3$ gives $\left(\frac{-1}{k}\right)$;
- (vii) additive, potentially good reduction with $\mathrm{char}\,k\ge5$ gives $(-1)^{\lfloor v(\Delta_{\min})|k|/12\rfloor}$.

The hypotheses hold as follows. Write $S$ for the selected subset of $\{\ell_0,\ell_1\}$ and $m=\prod_S\ell$.

- **Above $\ell\in S$** ($\ell>3$, unramified in $K$, $v_\ell(b)>0$; the same holds above $\ell$ in $K$, with the residue degree
  $f_v$ changing only $|k|$):
  - $E$ is minimal with $v(c_4)=0$, and its reduction is split multiplicative ([A3]), so (iii) applies.
  - After twisting by $d=\ell\cdot$unit we get $v(c_4)=2<4$, hence minimal, and $v(\Delta)=6+2v_\ell(b)$.
  - $v(j)=-2v_\ell(b)<0$, so the reduction is additive and potentially multiplicative of type $I^*_{2v(b)}$, and (v) applies.
- **Above $q$** ($q>3$, good for $E$, unramified in $K$):
  - $E_d$ has $v(\Delta)=6<12$, so the model is minimal, of type $I_0^*$, and $j$ is integral.
  - By (vii) the sign is $(-1)^{\lfloor 6q^{f}/12\rfloor}=\left(\frac{-1}{\mathbb F_{q^f}}\right)$. This agrees with (viii).
- **At 2, at $\infty$, and at the odd bad primes outside $S$, including an unselected $\ell$:** $d\equiv1\bmod8$, $d\equiv1$
  modulo those primes, and $d>0$. So $d$ is a square in every such completion, also after extension to $K$, and
  $E_d\cong E$ there.
- **At every other prime:** $d$ is a unit at an odd prime and $E_d$ stays good.

### 2.2 The vectors (3) [proof-audited], [exact]

Let $L$ be $\mathbb Q$ or $K$, and let $g_\ell(L)$ be the number of primes of $L$ above $\ell$. The residue degrees above each
prime add up to $[L:\mathbb Q]$. Multiplying the changes from §2.1 over all places gives
$$
\frac{w(E_d/L)}{w(E/L)}=\prod_{\ell\in S}(-1)^{g_\ell(L)}\left(\tfrac{-1}{\ell}\right)^{[L:\mathbb Q]}\cdot\left(\tfrac{-1}{q}\right)^{[L:\mathbb Q]}
=(-1)^{\sum_{\ell\in S}g_\ell(L)}\left(\tfrac{-1}{mq}\right)^{[L:\mathbb Q]}=(-1)^{\sum_{\ell\in S}g_\ell(L)},
$$
since $mq=d\equiv1\bmod4$.

Here $g_\ell(\mathbb Q)=1$, and $g_\ell(K)$ is the number of cycles of $\mathrm{Frob}_\ell$. That number is $\equiv n$ for an even
permutation (for example the identity) and $\equiv n-1$ for an odd one (for example a transposition). This gives the vectors
$(1,n)$ and $(1,n-1)$ mod 2. They are distinct and nonzero, hence independent, so the four twists realise all four sign
pairs and exactly one has $(w_{\mathbb Q},w_K)=(-1,+1)$.

Dirichlet's theorem supplies $q$: take $q\equiv m^{-1}$ modulo $8\prod(\text{odd bad primes}\notin S)$, which is coprime to $m$.
Chebotarev supplies $\ell_0,\ell_1$, and weak approximation supplies $b$ in the prescribed interval with
$v_{\ell_0}(b),v_{\ell_1}(b)>0$. All correct.

**Check [exact].** `notes/algebraic/scripts/AUDIT_es_rootno.gp` was run with PARI/GP 2.15.4 in about 3 s; the output is in `AUDIT_es_rootno.out`.

*Test fields:*
- $\prod_{i=0}^8(x-i)+1$, totally real, with group $S_9$ certified at 7, 19 and 857;
- $\prod_{i=0}^9(x-i)+x+13$, totally real, with group $S_{10}$ certified at 29, 7 and 3797.

*Configurations:* seven in all, covering identity/transposition Frobenius and the note's "any even/odd" variant, with $b$
either integral or with a denominator. Examples:
- $\ell_0=263533$ (totally split) and $\ell_1=857$ (a transposition);
- $\ell_0=7$ and $\ell_1=5$, of cycle types $[9]$ and $[4,5]$.

*Results:* in every configuration PARI's global root numbers over $\mathbb Q$ and over $K$ equal the prediction (3).
- All four sign pairs occur, and exactly one twist has $(-1,+1)$.
- Over $\mathbb Q$, place by place:
  - the new sign at each twisting prime is $(-1/\ell)$;
  - the signs at 2 and at the other bad primes are unchanged.
- Over $K$, the Kodaira types are $I^*_{2v(b)}$ above $\ell\in S$ and $I_0^*$ above $q$.

PARI 2.15 has no local root numbers over number fields, so the check over $K$ is global. One example cannot prove the step,
but a mismatch would have refuted it.

### 2.3 From root numbers to ranks: the exact hypotheses of the cited parity theorems

The source is [T. & V. Dokchitser, Root numbers and parity of ranks of elliptic curves, J. reine angew. Math. 658 (2011);
arXiv:0906.1815](https://arxiv.org/abs/0906.1815). The text was checked against the arXiv version.
- **Thm 1.2 (= Thm 7.1).** "Let $E$ be an elliptic curve over a number field $K$, and suppose $Ш(E/K(E[2]))$ has finite 2- and
  3-primary parts. Then $(-1)^{\mathrm{rk}\,E/K}=w(E/K)$."
- **Thm 1.8 (= Cor. 5.8).** "Let $p=2$ or $3$ and $K$ a number field. The $p$-parity conjecture holds for every elliptic curve
  $E/K$ that admits a $K$-rational $p$-isogeny." Here $p$-parity means $(-1)^{\mathrm{rk}_p E/K}=w(E/K)$, where
  $\mathrm{rk}_p$ is the $\mathbb Z_p$-corank of the $p^\infty$-Selmer group. DD note that $\mathrm{rk}_p-\mathrm{rk}$ "is the
  number of copies of $\mathbb Q_p/\mathbb Z_p$ in" $Ш$.
- **The proof of Thm 7.1 in our case** reads: "If $E$ has a $K$-rational 2-torsion point, the result follows from
  Corollary 5.8."
- **Thm 1.7 (= Thm 2.4)**, an alternative over $K$: if $K$ is totally real and $j$ is non-integral, then $p$-parity holds for
  every $p$.

The checks against the task's items:
- **Field of definition.** $E_d$ is defined over $\mathbb Q$. DD is applied twice, to $E_d/\mathbb Q$ and to the base change
  $E_d/K$. Both are elliptic curves over number fields. In both cases $L(E_d[2])=L$, because the 2-torsion $(0,0)$, $(-d,0)$,
  $(-bd,0)$ is rational. So the hypothesis of Thm 1.2 reads: $Ш(E_d/L)$ has finite 2- and 3-primary parts, for $L=\mathbb Q$
  and for $L=K$. The root numbers are those of the base changes, as computed in §2.2.
- **Semistability and reduction.** Neither Thm 7.1 nor Cor. 5.8 has a reduction hypothesis. DD write that Thm 1.2 "is already
  known under mild technical restrictions on $E$" and that they "remove the restrictions". $E_d$ has additive reduction at $q$
  and at $\ell\in S$, which is allowed.
- **Sha finiteness versus 2-parity.** 2-parity holds **unconditionally** for $E_d$ over $\mathbb Q$ and over $K$, by Cor. 5.8:
  there is a rational 2-isogeny. Passing to the Mordell–Weil rank needs the corank $\delta_2(L)$ of $Ш(E_d/L)[2^\infty]$ to be
  even, for example $0$. **C1:** so the minimal input is finiteness of $Ш(E_d/\mathbb Q)[2^\infty]$ and $Ш(E_d/K)[2^\infty]$.
  The 3-primary part is not needed. The note says so in its last sentence of that paragraph. Its earlier phrase "exactly the
  part needed is … 2- and 3-primary" describes the hypothesis of Thm 1.2, not the minimum.
- **How the rank gain is concluded.**
  - $w(E_d/\mathbb Q)=-1$, so $\mathrm{rk}\,E_d(\mathbb Q)$ is odd, and in particular $\ge1$.
  - $w(E_d/K)=+1$, so $\mathrm{rk}\,E_d(K)$ is even.
  - $E_d(\mathbb Q)\subseteq E_d(K)$, so $\mathrm{rk}_K\ge\mathrm{rk}_{\mathbb Q}$.
  - The parities differ, so $\mathrm{rk}_K\ge\mathrm{rk}_{\mathbb Q}+1\ge2$.

  This is exactly what §2 of the note uses (§1.2 step 1 above).

### 2.4 The gap between "rank parity odd" and "rank $\ge1$"

Once the *rank* is known to be odd, "rank $\ge1$" is immediate. The real gap lies one step earlier, between the root number
(equivalently, the 2-Selmer parity, which is unconditional) and the rank parity. That gap is closed only by the Sha input.

Without that input one has, unconditionally:
- $\mathrm{rk}_2(E_d/\mathbb Q)$ is odd and $\mathrm{rk}_2(E_d/K)$ is even;
- the 2-Selmer corank over $K$ is at least the corank over $\mathbb Q$, since restriction followed by corestriction is $[n]$;
  by the two parities it is at least that corank plus 1.

All of this could sit in the divisible part of $Ш$, with no new point at all. The rank excess over $K$ is the multiplicity of
the $(n-1)$-dimensional standard representation of $S_n$ in $E_d(N)\otimes\mathbb C$. The note offers no unconditional way to
produce such points, and this audit knows of none for $n\ge9$ (assessment).

A per-instance illustration: PARI's `ellrank` gives $[r,R]=[1,1]$ over $\mathbb Q$ for each selected twist. In six of the seven
cases it found no point. With no point, the bound $r=1$ can only come from the parity of the 2-Selmer data together with the
evenness of the 2-rank of $Ш$, which PARI's documentation calls "conjecturally even". So $r=1$ is itself a parity statement.
One twist, $d=32641$, has an explicit point (`AUDIT_es_rootno.out`).

## 3. The Sha input

### 3.1 Statement and location

The repository is [openai/math](https://github.com/openai/math) at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`
(read-only shallow clone).
- **Statement.** `lean/ComparatorChallenges/ShaAV.lean` is statement-only and ends in `sorry`:
  `theorem finite_tateShafarevich (k : Type) [Field k] [NumberField k] (A : AbVar k) : Finite A.tateShafarevich`.
- **Proof.** `lean/OAI/NumberTheory/ShaAV/Comparator.lean`, as named by `ShaAV.json`. The same JSON gives the permitted axioms
  `propext`, `Quot.sound` and `Classical.choice`. The proof injects the formal group into the internal classical $Ш$ and applies
  the internal `SAV.main`.
- **Mathlib.** The pinned revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. `lean/patches/` patches other dependencies,
  but not Mathlib, and none of the patched packages is in this closure.
- The user's rule that "an external result with a Lean proof is usable" is recorded at [PLAN-wall.md](PLAN-wall.md) line 276
  and in IDEAS line 42. It is read here as requiring a *complete* (sorry-free, kernel-accepted) proof of the exact statement.

### 3.2 What the statement covers [exact] + [proof-review]

- **Abelian varieties.** `AbVar k` is a scheme over $\mathrm{Spec}\,k$ that is proper and geometrically integral, with a group
  object structure. Commutativity comes from Mathlib's rigidity lemma `isCommMonObj_of_isProper_of_geometricallyIntegral`.
  Every elliptic curve qualifies, in particular $E_d$ over $\mathbb Q$ and over $K$.
- **Fields.** Every number field.
- **The group.** The cohomology is continuous cohomology with discrete coefficients $A(\bar K)$, which is ordinary Galois
  cohomology. `A.tateShafarevich` is the intersection, over all infinite places (`v.Completion`) and all finite places
  (`v.adicCompletion`), of the kernels of the restriction to $G_{K_v}$ **with coefficients $A(\bar K)$**, not $A(\bar K_v)$.
  By the following lemma this is the classical $Ш$.
- **Statement identity [exact].** `notes/algebraic/scripts/AUDIT_es_lean_statement.py` compares the 14 declarations the
  statement depends on between the challenge and the solution sources. They are textually identical after whitespace
  normalisation. The Comparator tool performs the real check on elaborated terms; this is only a proxy for it.

**Lemma S [proof-review; new here; a standard henselisation comparison].** Let $A$ be an abelian variety over a number field
$K$, let $v$ be a place, and let $G_v=\mathrm{Gal}(\bar K_v/K_v)$ act on $A(\bar K)$ through a fixed embedding
$\bar K\subset\bar K_v$. Then $H^1(G_v,A(\bar K))\to H^1(G_v,A(\bar K_v))$ is injective. Hence the formal $Ш$ of `ShaAV.lean`
equals the classical $Ш(A/K)$.

*Proof.* If $v$ is complex, $G_v=1$. Otherwise put $F=\bar K\cap K_v$.

(a) *$A(F)$ is dense in $A(K_v)$.*
- Near a point $P\in A(K_v)$, choose an affine open $U$ over $K$ and an étale map $\varphi:U\to\mathbb A^g_K$; these exist
  because $A$ is smooth.
- By the inverse function theorem over $K_v$, each $c\in K^g$ near $\varphi(P)$ has a preimage $P_c$ near $P$.
- $P_c$ lies in the fibre over a $K$-point, which is étale over $K$. So its coordinates are algebraic over $K$ and lie in $K_v$,
  that is, $P_c\in A(F)$.

(b) *$mA(K_v)$ is open.* The map $[m]$ is étale in characteristic 0, so the image contains a neighbourhood of $O$. Since every
coset of an open subgroup meets the dense set $A(F)$, we get $A(K_v)=A(F)+mA(K_v)$.

(c) *The injectivity.*
- Let $\xi$ be a cocycle with values in $A(\bar K)$ and $\xi(\sigma)=\sigma P-P$ for some $P\in A(\bar K_v)$.
- The class $[\xi]$ is torsion, say $m\xi(\sigma)=\sigma R-R$ with $R\in A(\bar K)$. Then $mP-R\in A(\bar K_v)^{G_v}=A(K_v)$.
- By (b), write $mP-R=P_2+mP_3$ with $P_2\in A(F)$ and $P_3\in A(K_v)$. Then $m(P-P_3)\in A(\bar K)$.
- $A(\bar K)$ is $m$-divisible and $A(\bar K_v)[m]=A(\bar K)[m]$, so $P-P_3\in A(\bar K)$.
- Therefore $\xi(\sigma)=\sigma(P-P_3)-(P-P_3)$ is a coboundary in $A(\bar K)$.

For real $v$ the same argument works with $K_v=\mathbb R$. $\square$

The inclusion "formal ⊆ classical" is trivial. Lemma S gives equality. So the external statement is finiteness of the full
classical $Ш$, all primary parts, of every abelian variety over every number field. That is strictly more than the note needs.

### 3.3 Evidence of completeness, and what is missing

`notes/algebraic/scripts/AUDIT_es_lean_closure.py` is a second, stricter text pass after
`notes/algebraic/scripts/EXT_lean_closure_audit.py`. Its lexer strips nested comments, strings and character literals.

**Closure of `OAI.NumberTheory.ShaAV.Comparator`:** 5,493 in-repository modules and 694,620 lines. Its only external import
roots are Lean core (11 modules) and Mathlib (570).

**Tokens not found:**
- `sorry` or `admit`;
- `axiom` declarations;
- `unsafe`, `implemented_by` or `extern`;
- `native_decide`, `+native` or `ofReduceBool`;
- options that skip the kernel;
- `addDecl`, `sorryAx` or `mkSorry`.

**Tokens found, none of which can add an axiom:**
- 11 `opaque` constants, all with witnesses;
- 146 `partial def` (meta code);
- 67 `initialize` (trace classes, environment extensions);
- `allowUnsafeReducibility`, which acts only in the elaborator.

**Clarification C2.** The ledger records "5,640 modules". That is the union of this closure with the ShaFiniteness closure
(4,946 modules). The import graphs agree.

**Not done, and needed for "complete":**
- No `lake build`, Comparator run or `#print axioms` has been run here. This container has no Lean toolchain; the task is open
  in IDEAS line 42.
- A text scan cannot detect a proof that fails to elaborate.
- The repository publishes no build or Comparator log at this commit; its only workflow is `lock-prs.yml`.
- `lean/formalization.yaml` says `review: status: unchecked` and `automation: methods: agent`.

**Context.** The repository also lists comparator challenges for RH, GRH and ERH, BSD, Beal and others. The Sha closure
contains 21 small modules under `OAI.NumberTheory.ExtendedRiemannHypothesis.{Price,Pressure}` (3,966 lines). Utility modules
from EllipticRank, HeckeWeil and RankCircuits import them. The closure does not contain the ERH solution module
`…ExtendedRiemannHypothesis.FormalConjectures`. These facts are reasons to insist on the kernel check. They are not evidence of
an error in the Sha proof.

The 606-page manuscript (dated 19 December 2026, unrefereed) was not audited.

**Status.** The external theorem has the right statement and covers the use, and its source text is clean in two passes. That
it is a *complete* Lean proof, in the sense of the user's rule, is plausible but unverified. **Recommended tag:** `[external
Lean: statement-identical, closure text-clean (2 passes), build/Comparator not run]`. A strict reading keeps step C
`[conditional]` until the build passes.

## 4. Theorem 2 and the independent version

- **Theorem 2** says "we can simultaneously arrange (1) and the following". It uses Theorem 1 only through (1) and the density
  of conjugate tuples: §3 says "Choose $Y$ from §2 in the real box off the exceptional closed set".
  - Its (1)-part has exactly Theorem 1's status.
  - Its own §§3–7 stay [proof-review] and are not audited here.
- **Spot checks [A8] [exact]**, for $(n,k)\in\{(9,5),(10,5),(10,7),(11,6),(12,7),(13,8)\}$ and random monic $D$:
  - $\deg E\le k-1$;
  - $G_a=E+aR_*+a^2/4$, with leading coefficient $a$;
  - $R_*$ does not depend on the coefficients of $D$ of degree $<n-k$;
  - $[Z^{k-1}]E$ has slope $-1$ in the coefficient of $Z^{n-k-1}$;
  - the first norm identity of (7) holds at every root $-t$ of $G_a$ (the second checks by hand: $G_a(Y)=R(Y)^2$);
  - the limit $G_{u^{2k}}(-u^2T)/u^{4k}\to(-1)^kT^k+\frac14$.

  These are identities only. They do not check the monodromy, valuation or class-field arguments.
- **The independent version** does not use the Sha input. Its free form is the trivial identity $r^2-s^2=1$ for
  $s,r=(u\mp u^{-1})/2$. **The Sha input buys exactly one form**: $n-4\to n-5$.

## 5. Downstream uses

- **[Wall-Chain-Check.md](Wall-Chain-Check.md).** It uses only formula (4) of the note's §2, at planted points
  ($f=XR_1^2-(X+A)(X+B)$). It says explicitly that ES §1 is not tested (its §1 and §4). So it is independent of the Sha input,
  and (4) is re-verified here ([A1], [A4], [A7]). **PASS.**
- **[Wall-Quadratic-Layer.md](Wall-Quadratic-Layer.md) Lemma Q1.** Re-derived.
  - Modulo $\rho$, the coefficient of $x$ and the constant term give $4w_1^2Y=1+2pw_1^2+\Delta w_1^4$.
  - Conversely, $w_1=w$ and $w_0=(1+pw^2)/(2w)$ give $Y+x-(w_0+w_1x)^2=-w^2\rho(x)$.
  - The split case uses interpolation and needs no hypothesis on subfields.

  This is pure algebra and does not depend on ES §1. The link to ES on the split fibre is [exact] by [A6]: take $p=-(A+B)$,
  $\Delta=(A-B)^2$ and $(w,\sigma)=(X/y,(X^2-AB)/((X+A)(X+B)))$. Then $\sigma/2w=w_0$ and $w_0+w_1t$ equals $w_{-A}$ at $t=A$
  and $w_{-B}$ at $t=B$. The map is birational, since $\sigma/w^2=X-X'$ with $XX'=AB$. Only the remark headed "Unification"
  (rank growth through ES §1) would need the Sha input, and that note does not pursue it. **PASS.**
- **Remark H** ([PLAN-wall.md](PLAN-wall.md) line 810; Wall-Odd-Towers-General) says "ES Thm 1 proves there are solutions
  for every $K$". That holds given the external Sha theorem and should carry that qualifier.
- **"ES Thm 1 usable"** (PLAN-wall §4, [Wall-Ampleness-Ladder.md](Wall-Ampleness-Ladder.md) §4). This is consistent with the
  user's rule, subject to the build in §3.3.

## 6. Consequences for the ledger (suggestions only; this audit edits no ledger file)

1. **`CLAIMS.md`, row "Elliptic Shifts 1".**
   - Replace "[proof-review] independent rank parities and doubling" with: "[proof-audited] root-number vectors, parity
     deduction from the Sha input, doubling and density (Audit-Elliptic-Shifts.md, 2026-12-23; one notation repair R1);
     [exact] `AUDIT_es_algebra.py`, `AUDIT_es_rootno.gp`".
   - Keep the Sha tag as `[external Lean]`, adding "statement-identical; formal Ш = classical Ш (Audit-ES Lemma S,
     [proof-review]); closure text-clean in 2 passes (5,493 modules for ShaAV alone); build/Comparator not run".
2. **`PLAN-wall.md` §4** (line 762, "Elliptic Shifts Thm 1 (non-Lean parts) is still unaudited") should become: "audited
   2026-12-23. PASS, with notation repair R1. The only remaining input is the external Sha theorem, 2-primary part over
   $\mathbb Q$ and $K$."
3. **`IDEAS.md` line 42** has the open task "build that module and run `#print axioms SAV.AbVar.finite_tateShafarevich`"; the
   Comparator run with `ShaAV.json` is the stronger form. That task is now the **only** gap between ES Thm 1 and an
   unconditional citation.
4. The owner of `Wall-Elliptic-Shifts.md` may apply R1 and C1. Remark H should carry the qualifier in §5.
5. **Wall status is unchanged.** Theorem 1 supplies two forms. No new root is acquired, as the audited note itself says (§8).

## 7. Files and reproduction

| File | Content | Run |
|---|---|---|
| `notes/algebraic/scripts/AUDIT_es_algebra.py` / `.out` | [A1]–[A8], SymPy 1.14 | `python3 -I AUDIT_es_algebra.py` (about 2 s) |
| `notes/algebraic/scripts/AUDIT_es_rootno.gp` / `.out` | root numbers, Kodaira types, `ellrank` side check; PARI/GP 2.15.4 | `gp -q -f AUDIT_es_rootno.gp < /dev/null` (about 3 s) |
| `notes/algebraic/scripts/AUDIT_es_lean_statement.py` / `.out` | challenge versus solution text, permitted axioms | `python3 -I AUDIT_es_lean_statement.py <clone>/lean` |
| `notes/algebraic/scripts/AUDIT_es_lean_closure.py` / `.out` | import closure and token scan | `python3 -I AUDIT_es_lean_closure.py <clone>/lean OAI.NumberTheory.ShaAV.Comparator` |

The external clone used was `/home/user/openai/math`, at the commit in §3.1. It is outside this checkout, was used read-only,
and is not part of the repository.
