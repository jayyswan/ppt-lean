# Witness traces: every witness field contains a trace field, and Arena E is the target restated

2026-12-22 · Claude Code · Square-certificate program, Arena E (`PLAN-wall.md` §4, `Wall-Review-2026-12-22.md` §6.2).
Full $P$ (statements about arbitrary fields $E\subseteq P$). New proofs are **[proof-review]**. Checks:
`scripts/WALL_witness_traces.gp` (output `_out.txt`): **[exact]** degrees, factorizations and one square root in $\mathbb Q(s)$,
**[numerical]** (300 digits) trace identities. No Lean. The checks test steps of the written proofs (AGENTS §5.2); none is a
census or a search over fields.

## 0. Gate, named mechanism, pre-registration, outcome

**Named positive mechanism (PLAN-wall §4).** An engine equation over a $P$-base $B$ with non-generic group realises an
*entangled witness field*. That is a field $E\subseteq P$ whose Galois closure contains $N$ and over which $\ge n-3$ distinct
positive definite forms are honest at $s$. Nearby Poles Theorem 1 over $E$ then puts $s$ in $P$. Entry-Steps Cor. 4.1 shows that
only entangled fields can add anything beyond projective witnesses over the base.

**Relevance gate.**
- (i) *Uniform statement $U$:* for every totally real $f$ with group $\supseteq A_n$, $n\ge5$, every choice of forms, and every
  field $E\subseteq P$: is there a witness field whose membership in $P$ is strictly weaker than "the roots of $f$ are in $P$"?
- (ii) *Outcomes, pre-registered:*
  - **(P)** Yes, for some class of fields. Then Arena E is a route, and the next step is to name the engine that builds such fields.
  - **(F1)** No. Every witness field contains an explicit field $L$, and $L\subseteq P$ is *equivalent* to the
    $E$-conjugates of $s$ lying in $P$. Then Arena E is a restatement of the target, not an intermediate step (§0.1), and is
    retired, exactly as Reciprocal Extensions Theorem D retired "descending the drawing".
  - **(F2)** Partial. Some engine families are excluded and the question stays open.

**Outcome: (F1), decided unconditionally.**
- **Theorem T** (§1). For any field $E$, $\sqrt{Q(s)}\in E(s)$ holds iff the *twisted traces* $\tau_k=\sum_{i\in O}s_i^k\sqrt{Q(s_i)}$
  lie in $E$, for one coherent choice of signs. Here $O$ is the set of $E$-conjugates of $s$. The proof is one line: a trace, plus
  Lagrange interpolation. No group theory and no genericity are needed.
- **Corollaries T1–T2** (§2). Every witness field $E$ contains the *trace field* $L\subseteq E$, and $L$ is again a witness field.
  For totally real $f$, $L\subseteq P$ holds iff every root in $O$ is in $P$. When $f$ stays irreducible over $E$, this means iff
  $N\subseteq P$.
- **Corollary T3** (§2). Over a non-entangled shift field $B$, each form is of one of two kinds. Either it is projective
  (Arena B), and then it is already honest over $B(\sqrt c)$ or $B(\sqrt{cd})$, a subfield of $P$. Or $L$ is entangled with
  $[L:B]\ge2^{n-1}$.
- **Corollary T4** (§3). Hence Arena E is closed as a certificate route. The only certificate input that is not equivalent to
  the target is the Arena B one: projective witnesses over shift fields.

A side result: **Prop. 4.1** (§4) decides projectivity of a form by a single signed sum of square roots. This gives a
hypersurface model of the honest-form problem as signed sums of distances to the roots, and one exact honest form for a
totally real $S_5$ quintic.

**What is not claimed.** No membership and no exclusion of the wall. Root-free entry steps (Entry-Steps (NE)) remain open as a
question about **towers** (R5-rf). Only their use as a source of witness fields is settled here.

## 1. Theorem T (twisted traces) [proof-review]

Notation:
- $F\subseteq B\subseteq E$ are fields of characteristic $0$, and $s$ is algebraic over $B$.
- $f_E$ is the minimal polynomial of $s$ over $E$, of degree $m=[E(s):E]$. Its roots are $s=s_1,\dots,s_m$; write
  $O=\{1,\dots,m\}$. These are the $E$-conjugates of $s$.
- For $x\in B(s)^\times$, $x_i$ is the image of $x$ under $s\mapsto s_i$. This is well defined because $f_E$ divides the
  minimal polynomial of $s$ over $B$.
- Write $f_E(X)/(X-s)=\sum_{k<m}e_k(s)X^k$. Then $\delta_k:=e_k(s)/f_E'(s)$ is the basis of $E(s)/E$ dual to $1,s,\dots,s^{m-1}$
  under the trace form.

> **Theorem T.** For $x\in B(s)^\times$ the following are equivalent.
> 1. $x\in E(s)^{\times2}$.
> 2. There are square roots $y_i$ of $x_i$ ($i\in O$) such that $\tau_k:=\sum_{i\in O}s_i^k\,y_i\in E$ for $0\le k<m$.
>
> In that case $\sqrt x=y_1=\sum_{k<m}\tau_k\,\delta_k$. Moreover the **trace field**
> $L:=B(\text{coefficients of }f_E,\ \tau_0,\dots,\tau_{m-1})\subseteq E$ satisfies $x\in L(s)^{\times2}$ and $[L(s):L]=m$.

*Proof.*
- (1)⇒(2). Let $y=\sqrt x\in E(s)$. The $E$-embeddings of $E(s)$ are $\sigma_i:s\mapsto s_i$ ($i\in O$). Put $y_i=\sigma_i(y)$.
  Then $\tau_k=\mathrm{Tr}_{E(s)/E}(s^ky)\in E$.
- (2)⇒(1). Lagrange interpolation gives $\sum_{k<m}s_i^k\,e_k(s_j)=f_E(s_i)/(s_i-s_j)=0$ for $i\ne j$, and $=f_E'(s_j)$ for $i=j$.
  So for any values $c_i$,
  $$\textstyle\sum_{k<m}\big(\sum_{i\in O}s_i^kc_i\big)\,e_k(s_j)/f_E'(s_j)=c_j .$$
  With $c_i=y_i$ and $j=1$ this reads $y_1=\sum_k\tau_k\delta_k$. The right side lies in $E(s)$.
- *Trace field.* The $\tau_k$ and the coefficients of $f_E$ lie in $L$, so $\sum_k\tau_k\delta_k\in L(s)$. Also $f_E\in L[X]$ is
  irreducible over $E\supseteq L$, hence over $L$. $\square$

**Remarks.**
- No hypothesis on the Galois group, the Kummer module or reality is used.
- Taking $E=B$ gives the base-field criterion: $x$ is honest at $s$ iff its twisted traces are in $B$ (§4).
- Several forms: apply the theorem to each form. The trace field of a family of forms is the compositum of the
  individual trace fields; all share the coefficients of $f_E$.
- `scripts/WALL_witness_traces.gp` (A), (B) [numerical]. The interpolation identity recovers $y_1$ from the $\tau_k$ for the
  entangled field $J_1$ of Entry-Steps Ex. 2.3 ($n=5$, error $<10^{-306}$). It does the same for a group-drop field
  $E=\mathbb Q(s_1+s_2)$ with $O=\{1,2\}$; there $y_1+y_2$ has an irreducible minimal polynomial of degree $40=\binom52\cdot4$
  [exact].

## 2. Consequences for witness fields

Standing hypotheses for this section:
- $B\subseteq P$ is real, $f\in B[X]$ is totally real, and $s=s_1$ is a root.
- $Q_1,\dots,Q_r$ are distinct positive definite forms over $B$, and $x^{(j)}=Q_j(s)$.
- $E\supseteq B$ is a field with every $x^{(j)}$ honest at $s$ over $E(s)$, and $m=[E(s):E]$.
- Choose $y^{(j)}_i$ as in Theorem T. Since $Q_j\gg0$ and $s_i\in\mathbb R$, every $y^{(j)}_i$ is a real number $\pm\sqrt{Q_j(s_i)}$.

**Corollary T1 (witness fields shrink to trace fields).** The trace field
$L=B\big(f_E,\ \tau^{(j)}_k:\ j\le r,\ k<m\big)$ satisfies $L\subseteq E$, and every $Q_j$ is honest at $s$ over $L(s)$. Moreover
$L\subseteq B(s_i,\ y^{(j)}_i:\ i\in O,\ j\le r)$. So **every witness field contains one that is generated by the roots in $O$
and real square roots of the form values there.** *Proof:* Theorem T, form by form. $\square$

**Corollary T2 (target equivalence).** Suppose $r\ge m-3$ (any $r$ if $m\le8$). Then
$$L\subseteq P\iff \{s_i:\ i\in O\}\subseteq P .$$
If $f$ is irreducible over $E$, so that $O$ is all the roots, this reads $L\subseteq P\iff N\subseteq P$.

*Proof.*
- (⇐) Every generator of $L$ in Cor. T1 lies in $P$. The $y^{(j)}_i$ are $\pm$ positive square roots of positive elements of
  $P$, and the coefficients of $f_E$ are symmetric functions of $\{s_i\}_{i\in O}$.
- (⇒) Fix $i\in O$ and let $\sigma_i:L(s)\to L(s_i)$ be the $L$-embedding with $s\mapsto s_i$. Apply it to the witnesses: since
  $Q_j$ has coefficients in $B\subseteq L$, $\sigma_i(y^{(j)}_1)^2=Q_j(s_i)$. So the same $r$ forms are honest at $s_i$ over
  $L(s_i)$, a real field of degree $m$ over $L\subseteq P$.
  - If $m\ge5$, Nearby Poles Theorem 1 over the base $L$ gives $s_i\in P$.
  - If $m\le8$, the degree-eight rule gives $s_i\in P$ directly. $\square$

So, whenever a witness field supplies the forms, membership of its trace field in $P$ is the same proposition as membership of
the $E$-conjugates of $s$. The witness method turns the target into "$L\subseteq P$". It is a reduction exactly when
$L\subseteq P$ is known by other means. The next corollary shows that this happens precisely for the Arena B forms.

**Corollary T3 (projective or entangled).** Suppose $f$ has group $\supseteq A_n$ over $B$, $n\ge5$, and the Galois closure of
$B$ does not contain $N_B$ (non-entangled shift field). Fix one form $Q$ honest at $s$ over $E(s)$, with $f$ irreducible over
$E$ ($m=n$), and let $W_x$ be its Kummer module over $B$ (Entry-Steps §1). Then exactly one of the following holds.
- (a) $\dim W_x\le1$. Then $x\in c\{1,d\}B(s)^{\times2}$ with $c\in B$ (projective; Arena B). So $x$ is honest over $B'(s)$
  with $B'=B(\sqrt c)$ or $B(\sqrt{cd})$, and $B'\subseteq P$ because $c>0$ (resp. $cd>0$). Its trace field over $B'$ is $B'$
  itself.
- (b) $\dim W_x\ge n-1$. Then the Galois closure of $L$ contains $N_B$, and $[L:B]\ge2^{\dim W_x}\ge2^{n-1}$.

*Proof.*
- (a) $\dim W_x\le1$ means all classes $[x_i]$ coincide in $N_B^\times/N_B^{\times2}$. Entry-Steps Thm A, step 5, gives
  $x\in c\Lambda B(s)^{\times2}$. Write $x=cz^2$ or $x=cdz^2$ with $z\in B(s)$. Over $B'$ take $y_i=\sqrt c\,z_i$ (resp.
  $\sqrt{cd}\,z_i$, as $d\in B$); then $\tau_k=\sqrt c\,\mathrm{Tr}(s^kz)\in B'$ (resp. $\sqrt{cd}\,\mathrm{Tr}(s^kz)$). Positivity:
  $x\gg0$ and $z$ real.
- (b) If $\hat L\not\supseteq N_B$, Theorem A applied to the auxiliary field $L$ (honesty over $L(s)$ holds by Cor. T1) gives
  $\dim W_x\le1$. For the degree, let $\Omega=N_B(\sqrt{x_1},\dots,\sqrt{x_n})$, $V'=\mathrm{Gal}(\Omega/N_B)$ with
  $|V'|=2^{\dim W_x}$, and $U=\mathrm{Gal}(\Omega/\Omega\cap L)$. An element $v\in U\cap V'$ fixes $N_B$ and sends $y_i\mapsto\varepsilon_iy_i$.
  It fixes every $\tau_k$, so $\sum_is_i^k(\varepsilon_i-1)y_i=0$ for $k<n$. The Vandermonde matrix is invertible, so all
  $\varepsilon_i=1$ and $v=1$. Hence $U$ embeds in $\mathrm{Gal}(N_B/B)$, and
  $[\Omega\cap L:B]=|\mathrm{Gal}(\Omega/B)|/|U|\ge|V'|$.
- By Mortimer's lattice, $\dim W_x\in\{0,1,n-1,n\}$. $\square$

`scripts/WALL_witness_traces.gp` (C) [exact], a check of (b) in the sum-zero case. For
$f=x^5-5x^3+4x-1$ (group $S_5$, totally real) and the forms $(T\pm1)^2+6$, with $\prod Q(s_i)$ a nonzero square, the
$2^5$ signed sums factor as $[16,16]$: degree $2^{n-1}$, as predicted.

## 3. Corollary T4: Arena E is closed as a certificate route

Combine Cor. T2, Cor. T3 and Entry-Steps Thm A / Cor. A2. Take any configuration of the square-certificate program: a shift field
$B\subseteq P$, an auxiliary field $E\subseteq P$, and $r\ge n-3$ forms over $B$ honest at $s$ over $E(s)$.
1. **Projective forms** (Cor. T3(a)) need nothing beyond $B(\sqrt c)$ or $B(\sqrt{cd})$. They are the Arena B data: $B$-points on the
   projective twists of the form surface.
2. **Any non-projective form** forces $E\supseteq L$ with $L$ entangled. By Cor. T2, together with the other forms,
   $L\subseteq P$ is equivalent to $\{s_i\}_{i\in O}\subseteq P$, which is the target, or the part of it carried by $O$. An
   engine construction of an entangled witness field is therefore a construction of those roots, through the explicit numbers
   $\tau^{(j)}_k$. Nothing weaker is available. *This is outcome (F1).*
3. **Group drop** ($m<n$, so $f$ factors over $E$). $L$ contains the coefficients of the factor $f_E$, so
   $B(f_E)\subseteq P$ is a root-free *factorization field* of $f$. Under IH$_P(<n)$ (real roots of polynomials of degree $<n$
   over $P$ lie in $P$), $B(f_E)\subseteq P$ alone already gives the roots in $O$, and the witnesses are not needed. Without
   IH$_P$, Cor. T2 still makes $L\subseteq P$ equivalent to the $O$-roots.
4. **Entangled shift fields.** If $B$ itself is entangled ($N\subseteq\hat B$), apply 1–3 over $B$. The projective-over-$B$ case
   is Arena B over the field $B$. No source of such $B$ inside $P$ is known: a field obtained from IH$(<n)$ (solvable fields,
   totally real $S_k$-fields with $k<n$, their composita) has no composition factor $A_n$, so by Jordan–Hölder its closure
   cannot contain $N$. Building such a $B$ needs a root-free entry step (Entry-Steps Thm C).

**Map consequence.**
- The program's Arena E, as defined in Wall-Review-2026-12-22 §6.2 ("entangled auxiliary fields"), is a restatement of the
  target. Retire it as a route (§0.1), as Reciprocal Extensions Theorem D did for drawing descent.
- The square-certificate program now has **one** arena: projective witnesses over shift fields $B\subseteq P$.
- (NE) survives only as the tower question (R5-rf), which is not scheduled.
- The IDEAS lead on trinomial $m$-cycle inertia (root-free trinomial entries) is moot for certificates. It would matter
  only for R5.

## 4. The base-field case: one signed sum decides projectivity

> **Prop. 4.1.** Let $f\in F[X]$ have group $\supseteq A_n$, $n\ge5$, and let $x\in K^\times$. Then $x$ is projective
> ($x\in c\{1,d\}K^{\times2}$, $c\in F$) iff some signed sum $\sum_i\varepsilon_i\sqrt{x_i}$, with any fixed choice of roots, has
> degree $\le2$ over $F$. If $x\in K^{\times2}$, the signed sum with $\varepsilon$ the sign pattern of a square root $z\in K$
> equals $\mathrm{Tr}_{K/F}(z)\in F$.

*Proof.*
- (⇒) This is the computation in Cor. T3(a) with $B=F$: the signed sum with the sign pattern of $z$ is
  $\sqrt c\,\mathrm{Tr}(z)$ or $\sqrt{cd}\,\mathrm{Tr}(z)$.
- (⇐) If $x$ is not projective, then $\dim W_x\ge n-1$. The classes $[x_i]$ are then pairwise distinct in $N^\times/N^{\times2}$,
  because the images of the $e_i$ in $\mathbb F_2^n$ or $\mathbb F_2^n/\langle\mathbf1\rangle$ are distinct. So the $\sqrt{x_i}$ are
  $N$-linearly independent, and $V'=\mathrm{Gal}(\Omega/N)$ acts freely on the $2^n$ signed sums. Each signed sum therefore has
  $\ge2^{n-1}>2$ conjugates over $N$, so it does not lie in any quadratic extension of $F$. $\square$

**Remark 4.1 (signed distances; a model, not a result).**
- Write $Q=(T-p)^2+q^2$. Then $\sqrt{Q(s_i)}=|(p,q)-(s_i,0)|$, the distance from $(p,q)$ to the $i$-th root on the
  axis.
- By Prop. 4.1, $Q$ is honest at $s$ iff some signed sum of the distances from $(p,q)$ to the $n$ roots of $f$ is rational
  (and nonzero, or $x\in K^{\times2}$ directly).
- Equivalently, $\Phi_f(p,q^2,X)=\prod_\varepsilon\big(X-\sum_i\varepsilon_i|(p,q)-(s_i,0)|\big)\in F[p,q^2,X]$ has a root in $F$.
  This is the Zariski closure of the $n$-ellipse family with foci at the roots (Nie–Parrilo–Sturmfels' $k$-ellipse
  polynomial), a $2^n$-sheeted model of the form surface $S_f$ over the $(p,q^2)$-plane.
- So Arena B at a fixed generator asks for rational points on this hypersurface. This is a model of an existing object
  (§0.1), recorded because it gives a one-factorization test.
- `scripts/WALL_witness_traces.gp` (C)–(E) [exact] (one example, a check of Prop. 4.1, not a search result). For
  $f=x^5-5x^3+4x-1$ and $Q=(T-1)^2+4$:
  - the signed sums factor as $[1,1,5,5,10,10]$;
  - indeed $(2s^4-8s^2-s+3)^2=s^2-2s+5$ in $\mathbb Q(s)$;
  - the signed distance sum from $(1,2)$ to the five roots, with signs $(+,-,+,-,+)$, equals $\mathrm{Tr}(z)=3$.

## 5. Scope and what is not covered

- **Theorem T:** any characteristic-0 fields, any $x\in B(s)^\times$.
- **Cor. T2:** totally real $f$ and positive definite forms. Reality is used in (⇐) for $y_i\in\mathbb R$, and in (⇒) through
  Nearby Poles.
- **Cor. T3, Prop. 4.1:** group $\supseteq A_n$ over the base, $n\ge5$. They use Theorem A and Mortimer's lattice.
- *Honest up to a scalar of $E$* ($x\in c\,E(s)^{\times2}$, $c\in E$, $c>0$) reduces to the above with $E(\sqrt c)\subseteq P$.
- *Not touched:*
  - root-free entry steps as a tower phenomenon (R5-rf), and Question (DE);
  - the Arena B demand itself (points on projective twists of $S_f$ over shift fields);
  - whether some engine builds the $\tau^{(j)}_k$ directly. By Cor. T2 that would be a construction of the roots in $O$, to be
    judged as such, not as a certificate.
- *Cited, not re-proved:* Entry-Steps Theorem A and §1 (Mortimer), audited; Nearby Poles Theorem 1, audited; Nie–Parrilo–Sturmfels
  (only for the name in Remark 4.1).
