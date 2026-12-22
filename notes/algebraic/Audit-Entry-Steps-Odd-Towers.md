# Audit: Entry Steps (Thm A, Thm C, Prop. 3.2) and Odd Towers General (Thm C′, Prop. E, Lemma F)

2026-12-22 · Claude Code · R-d of [Wall-Review-2026-12-22](Wall-Review-2026-12-22.md) §6 (audit before building) ·
an independent session in the same model family, which neither wrote nor edited the two notes.

Audited: [Wall-Entry-Steps.md](Wall-Entry-Steps.md) §§2–4 and [Wall-Odd-Towers-General.md](Wall-Odd-Towers-General.md) §§1–4.
Method: every proof step re-derived on paper; all three check scripts rerun.
- `scripts/WALL_odd_towers_general.py` (SymPy 1.14): `All checks passed.`
- `scripts/WALL_entangled_example.gp` (PARI/GP 2.15, `gp -f -q -s 512M`): output identical to the committed `_out.txt`.
- `scripts/WALL_entry_degrees.g` (GAP 4.12, transitive library to degree 30): result in §3 below.

**Verdict.** All audited statements **pass**. Their tag moves from [proof-review] to **[proof-audited]**, with the
same caveat as the earlier audits: the auditor is in the same model family. There are no errors. The notes below are scope
notes and one replacement of a citation by a self-contained argument. No statement changes.

## 1. Entry Steps

| Item | Verdict | Notes |
|---|---|---|
| §1 setting: $\Lambda=\{1,[d]\}$ ($S_n$) or trivial ($A_n$); $\dim W_x\in\{0,1,n-1,n\}$ | pass | Mortimer's lattice is cited; the $\Lambda$ computation uses only that $K/F$ is primitive. |
| Thm A step 1 ($\hat E\cap N\subseteq F(\sqrt d)$, $H\supseteq A_n$) | pass | |
| Step 2 (fibre product; $(1,h)$ centralises $\mathrm{Gal}(\hat EN/N)$) | pass | $(1,h)$ lies in the fibre product exactly because $h$ fixes $\hat E\cap N$. |
| Step 3 (Kummer pairing; $[x_i]=[x_{h(i)}]$) | pass | Conjugation by $(1,h)$ is trivial on $\mathrm{Gal}(\hat EN/N)$, hence on its quotient $\mathrm{Gal}(N(\sqrt{W_x})/N)$; perfectness and equivariance give $h\xi=\xi$ for every $\xi\in W_x$. $\sqrt{x_i}\in\hat EN$ because $\hat EN/F$ is Galois. |
| Step 4 (invariance) | pass | Redundant: once all $[x_i]$ are equal, $g[x_1]=[x_{g(1)}]=\xi$ for every $g\in G$. |
| Step 5 (transgression, descent) | pass | Uses $\mathrm{res}\circ\mathrm{tg}_G=\mathrm{tg}_{G_1}$ on $H^1(N)^G\subseteq H^1(N)^{G_1}$ (standard), and $\mu_2\subseteq F$. |
| Lemma A1, $S_n$ | pass | Nakaoka ($H_2(S_m)\to H_2(S_{m+1})$ iso for $m\ge4$); five lemma on the natural UCT sequence. |
| Lemma A1, $A_n$ | pass | For $n=6,7$ the Schur multiplier is $\mathbb Z/6$, but $\mathrm{Hom}(\mathbb Z/6,\mathbb F_2)=\mathbb F_2$, so the argument is unchanged. A double transposition lifts to order 4 in $2\cdot A_n$, so the restriction to $A_{n-1}\supseteq A_4$ is non-split. |
| Cor. A2 | pass | $\mathrm{Gal}(NB/B)=\mathrm{Gal}(N/N\cap B)\supseteq\mathrm{Gal}(N/N\cap\hat B)\supseteq A_n$. |
| Ex. 2.3 | pass | Distinct Kummer classes make the $\sqrt{x_i}$ $N$-linearly independent, so $\mathrm{Stab}(\theta_t)\cap V=1$; sign-correcting lifts give a complement. Rerun [exact]. |
| Thm C(1) | pass | The bound $m\ge n$ is the order bound $|S_{m}|\le(n-1)!<n!/2$ for $m<n$. Lemma 3.1 is applied correctly twice; $\tau^{-1}$ preserves $N$ and $\hat B'$ because both are Galois over $F$. |
| Thm C(2) | pass | $\hat B'(\beta)\subseteq N\hat B'$ of degree $n$; index-$n$ subgroups of $A_n$ ($n\ne6$) are point stabilisers; normaliser descent is correct, since $\hat B'(\beta)/B(\beta)$ is Galois. |
| Thm C(3), Prop. 3.2 | pass | See §2 for the primitive case with $\ker\pi=1$. |
| Remark 3.4 | not audited | Labelled sketch/exploratory in the note; it stays as is. |
| Cor. 4.1–4.3 | pass | For infinite $E$ in Cor. 4.1(2), pass to a finite subextension whose closure contains $N$. "Root-free" is right because $E_{j+1}\subseteq E\subseteq P$ and $f$ has no root in $P$. |

## 2. Prop. 3.2: the primitive case with $\ker\pi=1$, without Dixon–Mortimer 5.2B

As quoted, the note's citation ("for $n\ge9$ every proper subgroup of $A_n$ of index $<\binom n2$ is a point stabiliser") is
true. Theorem 5.2B in the book carries extra hypotheses, though, and small exceptions exist (for example $A_5$ on 6 points,
index $6<\binom52$). A reader checking the citation could be misled. Here is a self-contained replacement for the only case
used ($n\ge9$, index $m$ with $n<m<2n$).

Let $S<A_n$ have index $m<2n$, with $A_n$ acting naturally on $\{1,\dots,n\}$. (For $n\ne6$ every automorphism of $A_n$ is
induced by $S_n$, so the natural action is canonical.)
- *$S$ intransitive*, with a smallest orbit of size $k\le n/2$. Then $S\le(S_k\times S_{n-k})\cap A_n$, of index
  $\binom nk$ in $A_n$. For $2\le k\le n/2$ this is $\ge\binom n2\ge2n$. So $k=1$, $S\le A_{n-1}$ and $[A_{n-1}:S]=m/n<2$.
  Hence $S=A_{n-1}$ and $m=n$.
- *$S$ transitive and imprimitive*, with $b$ blocks of size $a$, $a,b\ge2$. The index is at least the number of such block
  systems, which is at least the number of choices of the block through the point $1$, namely $\binom{n-1}{a-1}$. For $a\ge3$
  (and $a\le n/2$) this is $\ge\binom{n-1}2\ge2n$. For $a=2$ the number of perfect matchings is $(n-1)!!\ge2n$ ($n\ge6$).
  (The wreath products contain transpositions, so the indices in $A_n$ and in $S_n$ agree.)
- *$S$ primitive and $S\not\supseteq A_n$.* By Bochert's theorem $[S_n:S]\ge\lfloor(n+1)/2\rfloor!$, so
  $[A_n:S]\ge\tfrac12\cdot5!=60>2n$ at $n=9$, and the bound grows with $n$.

So $m=n$ or $m\ge2n$, which is what the proof needs. The other cases of the proof (imprimitive $H$; abelian socle with
$|\mathrm{GL}_k(p)|<m^k$; nonabelian socle via Schreier and Easdown–Praeger) check as written. In the abelian case the margin is
comfortable: $m=p^k\le2n-1$ forces $p^k\le17$ at $n=9$, and $\max|\mathrm{GL}_k(p)|=|\mathrm{GL}_4(2)|=20160<9!/2$.

## 3. GAP rerun of `WALL_entry_degrees.g`

Rerun on 2026-12-22 with GAP 4.12 (2 min 16 s). The output is identical to the committed `WALL_entry_degrees_out.txt` on
every result line; only the timing lines differ.
- No transitive group of degree $m$ with $n<m<2n$ has an $A_n$ quotient, for $n=7$ and $9\le n\le15$.
- The exceptions are exactly $\mathrm{PSL}_2(5)$ on 6 points, $\mathrm{PSL}_2(9)$ on 10 and $\mathrm{GL}_4(2)$ on 15.
- Degree $2n$ is attained for every $n\le15$, and the minimal disjoint-entry degree for $n=5,6,7$ is 16.

This is an independent counterexample search for §2 in the range $9\le n\le15$. It agrees.

## 4. Odd Towers General

| Item | Verdict | Notes |
|---|---|---|
| Setting; $J\subseteq\mathbb Q(\zeta_q)^+$, $q\equiv1\bmod2^{r+1}$ | pass | **Scope note S1** below. |
| ON Lemma S (used) | pass | $(x)=\mathfrak a^2$, $x\gg0$ ⇒ $[\mathfrak a]^2=1$ in $\mathrm{Cl}^+$ ⇒ $\mathfrak a=(y)$, $y\gg0$ ⇒ $x/y^2\in U^+=U^2$, since $h^+=h\,[U^+:U^2]$ is odd. No 2-adic condition needed. |
| ON Thm G (used, case "$q$ inert in $K$") | pass | $KJ/K$ is cyclic of degree $2^r$, totally ramified at the single prime $q\mathcal O_K$ and unramified at infinity. In Chevalley's ambiguous class formula for $\mathrm{Cl}^+$ the ramification product equals the degree, so $|(\mathrm{Cl}^+_F)^G|$ divides $h^+(K)$, which is odd. A 2-group acting on a nontrivial 2-group has nontrivial fixed points, so the 2-part of $\mathrm{Cl}^+_F$ is trivial. |
| Thm C′, primes $\nmid\mathrm{disc}\,D$ | pass | Étale ⇒ maximal; $Y+t\in\mathfrak P_\varphi$ iff $\varphi=X+\bar t$; at most one such prime, of residue degree 1, so $v_{\mathfrak P_0}(Y+t)=v_{\mathfrak p}(N_{F/J}(Y+t))$. Needs $t\in\mathcal O_J$ (assumed). |
| Thm C′, conclusion, conjugates, converse | pass | $F$ is totally real ($J$ real abelian, so totally real). $J\cap K=\mathbb Q$, since $K$ is primitive and non-abelian. |
| Cor. C′1 | pass | $E=J_1\cdots J_m$ real abelian, so $E\subseteq L\subseteq P$ [Lean]; $[E(s):E]=n$; Nearby Poles Thm 1 [proof-audited] over $E$. |
| §2 comparison table, (HJ) | pass (bookkeeping) | |
| Prop. E (i) | pass | $\det(\lambda Q_1+\mu Q_2)=\lambda(q\lambda^2-\mu^2)(a\lambda+b\mu)$ re-derived and rerun; the root $\lambda=0$ is distinct from the others iff $b\ne0$. |
| Prop. E (ii) | pass | $K(\sqrt q)$ has $K$-basis $1,\sqrt q$ because $K$ has no quadratic subfield. |
| Prop. E remark on the Jacobian | not audited | Not used anywhere. |
| Lemma F (i)–(iii) | pass | Smoothness and Riemann–Hurwitz re-derived; (ii) needs a Galois-equivariant choice of $w_j$ on each $\mathrm{Gal}(\bar K/K)$-orbit of $T$, which is what a $K$-point of the twisted curve is. |
| Remark H | n/a | A labelled heuristic; the inference drawn ("heuristic finiteness is not evidence here") is correct as a methodological statement. |

**Scope note S1 (Thm C′ and ON Thm C need an $n$-cycle).** A one-step odd-tower field needs a prime $q$ inert in $K$, so
Frobenius at $q$ must be an $n$-cycle in $G$. For $G=A_n$ with $n$ even there are no $n$-cycles, so no such $J$ exists and
Theorem C′ is vacuous. For the target class of `(MS-Sym/Q)` ($G=S_n$), and for $G=A_n$ with $n$ odd, Chebotarev gives inert
primes of positive density, in every residue class $q\equiv1\bmod2^{r+1}$ compatible with Frobenius. The phrase "works in both
parities" in Odd Towers §0 holds for $S_n$ targets. Record this in the CLAIMS scope column.

**Scope note S2.** Corollary C′1's count "$n-5$ at an ES Thm 1 generator" needs the ES rational shifts $A,B$ to be distinct from
the helper conjugates. It also needs honest witnesses over one common base $E$. Both hold, because ES witnesses lie in $K$
itself.

## 5. What this audit does not cover

- Elliptic Shifts Theorem 1 (non-Lean parts), listed under R-d in Wall-Review-2026-12-22 §4. It is not audited here; it stays
  in the audit queue.
- Odd Narrow beyond Lemma S and the inert case of Theorem G.
- Entry Steps Remark 3.4 and Question (DE).
