# Wall-BaseChange: silentness is not stable under reachable base change

2026-12-19, Claude Code (Opus 5.5). This session follows `Wall-Twist.md` §6 Next 1 and IDEAS Lead I. Write-first. The only
computation is the group check in §2, a check of one step of the written proof (k = 3, 4, 5, 6).

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* `Wall-Twist.md` §4 says that the real parts $\operatorname{Re}z$ of the nonreal roots of
  $Z^{2q}-uZ+u$ are **silent** over $R(u)$: $m(S_{2q},c)=2$, so Theorem I says nothing about them, and (Y-av) "depends on
  silent targets, whose difficulty is of RD type". `Wall-Isaacs.md` §2 lists real-data $\mathrm{CRT}_6$ as silent. The
  uniform claim tested here: *for every $k\ge4$, the pair $(S_{2k},c)$ with $c$ a fixed-point-free involution is 4-real.*
  Then any target built from the nonreal roots of a polynomial whose real roots are reachable is Isaacs-structured over a
  reachable base. Trinomials are the main example.
- (ii) *Outcomes.*
  - If the claim holds, the "silent" label in `Wall-Twist.md` §4 is wrong for $q\ge5$. Real-data $\mathrm{CRT}$ for
    trinomials with $\ge8$ nonreal roots is decisive-hard, and **one** real part already refutes (Y-av).
  - If it fails for all $k$, silentness is stable under this base change and §4 stands.
- **Outcome: the claim holds** (Theorem B). For $k=4,5,6$ this is `[exact]` (GAP). For $k\ge7$ it is a paper proof
  `[proof-review]`. For $k=3$ it is false ($m=2$), in agreement with the real-data $\mathrm{CRT}_6$ row of `Wall-Isaacs.md`.

Notation as in `Wall-Isaacs.md` §0: $(G,c)$, $G^\infty$, $G^*=G^\infty\langle c\rangle$, $\mathrm{fix}_c$, "$k$-real",
$m(\theta/E)$.

---

## 1. Theorem I can be applied over any reachable base `[proof-review]`

**Lemma 1 (base change).** Let $E\subset\mathbb R$, $\theta$ real algebraic over $E$, $N$ the Galois closure of $E(\theta)/E$,
and $E\subseteq E_*\subseteq\mathcal T_M(E)$ a field with $\theta\notin E_*$. Put $G_*=\mathrm{Gal}(NE_*/E_*)$, viewed inside
$G=\mathrm{Gal}(N/E)$, and suppose:
- $(G_*,c)$ is 4-real;
- $G_*^\infty$ does not fix $\theta$.

If $\theta\in\mathcal T_M(E)$, then every real $\mathcal T_M$-tower over $E_*$ that reaches $\theta$ contains a decisive step as in
`Wall-Isaacs.md` Theorem I, with $\ge m(\theta/E_*)$ $c$-stable blocks. Hence (Y-av)$_E$ fails (`Wall-Twist.md` Theorem Y).

*Proof.* $\mathcal T_M(E_*)=\mathcal T_M(E)\ni\theta$. Apply Theorem I with base $E_*$. The decisive point lies over a field
$E_k$ with $E\subseteq E_*\subseteq E_k\subseteq\mathcal T_M(E)$, so Theorem Y (a)⇒(b) applies with base $E$. $\square$

**Definition.** $m^*(\theta/E)=\sup m(\theta/E_*)$, over the $E_*$ of Lemma 1 at which $G_*^\infty$ does not fix $\theta$. Call
$\theta$ **silent over $E$** if $m^*(\theta/E)\le3$, and **Isaacs-structured** if $m^*\ge4$. The silent entries of
`Wall-Isaacs.md` §2 were computed with $m(\theta/E)$ at $E_*=E$ only.

**Remark (what cannot be cured).** Suppose $\theta$ is a root of a trinomial and nonsolvable over $E_*$. Then $E_*(\theta)$ has
at most 3 real embeddings, so $m(\theta/E_*)\le3$ for every $E_*$. Directly reachable elements stay silent, as they must:
Theorem I would otherwise forbid them. Base change helps only for targets whose cheap real conjugates can be adjoined
without adjoining the target.

---

## 2. Theorem B: fixed-point-free involutions `[exact]` for $k\le6$, `[proof-review]` for $k\ge7$

**Theorem B.** Let $k\ge4$, $G=S_{2k}$ and $c$ a fixed-point-free involution. Then $(G,c)$ is 4-real. More precisely:
- $m=4$ for $k=4$, attained by the stabiliser of a 2-set (index 28). The least admissible index is $q_{\min}=15$, from
  $\mathrm{AGL}(3,2)$, which has $\mathrm{fix}=7$.
- $m\ge4$ for $k=5,6$, where the smallest fix found among the subgroups of order $\ge|C(c)|/3$ is $5$, resp. $6$, again at
  the 2-set stabiliser.
- For $k=3$, $m=2$, attained by $C_2\times A_4$ (index 30). This is the real-data $\mathrm{CRT}_6$ row of `Wall-Isaacs.md` §2.

*Check, $k=3,4,5,6$* `[exact]`: `scripts/WALL_basechange_fpf.g` (GAP 4, about 2 min; output in
`scripts/WALL_basechange_fpf.out`). Since $\mathrm{fix}_c(G^*/K)=|C_{G^*}(c)|\,|c^{G^*}\cap K|/|K|$, $\mathrm{fix}\le3$ forces
$|K|\ge|C_{G^*}(c)|/3$. The script enumerates every conjugacy class of subgroups of $G^*$ of at least that order, by descent
through maximal subgroups, and takes the minimum of $\mathrm{fix}$ over those $K$ with $\mathrm{fix}>0$ and
$K\not\supseteq A_{2k}$. The $q_{\min}$ check for $k=4$ uses the full subgroup lattice of $A_8$.

*Proof for $k\ge7$.* Let $W=C_2\wr S_k$ be the centraliser of $c$ in $S_{2k}$. It is the stabiliser of the pairing $\mathcal P$
into $c$-orbits, with base $V=C_2^k$. Let $E_V\le V$ be the even-weight subgroup. For pairs $P\ne Q$, $\tau_{PQ}\in E_V$
denotes the element that swaps inside $P$ and inside $Q$. Note $[W:C_{G^*}(c)]\le2$.

Let $c\in K\le G^*$ with $K\not\supseteq A_{2k}$, and suppose $\mathrm{fix}_c(G^*/K)\le3$.

1. **Large centraliser.** Grouping fixed cosets by the $K$-class of $g^{-1}cg$ gives
   $\mathrm{fix}_c(G^*/K)=\sum_x[C_{G^*}(x):C_K(x)]$, summed over representatives $x$ of the $K$-classes in $c^{G^*}\cap K$.
   The term for $x=c$ is $\le3$. So $H:=C_K(c)$ has $[W:H]\le6$.
2. **$H$ is big on pairs and contains $E_V$.**
   - The image of $H$ in $S_k$ (its action on $\mathcal P$) has index $\le6<k$. So it contains $A_k$.
   - $[V:H\cap V]\le6$, so $[V:H\cap V]\le4$. The group $H\cap V$ is normalised by $H$, so it is an $A_k$-submodule of $\mathbb F_2^k$.
     These are $0$, $\langle\mathbf1\rangle$, $E_V$ and $V$. The index forces $H\cap V\supseteq E_V$.
   - So $K\supseteq E_V$, and every $\tau_{PQ}\in K$.
3. **Blocks.** Let $\mathcal B$ be a nontrivial block system of $K$. Suppose a block $B$ contains $p\in P$ and a point $y\notin P$.
   Pick $Q\ne P$ with $y\notin Q$. Then $\tau_{PQ}$ fixes $y$ and moves $p$ to its partner $p'$, so $p'\in B$. Hence every block
   either lies inside one pair or is a union of pairs.
   - Blocks inside pairs: the system is $\mathcal P$.
   - Unions of pairs: they give a block system on $\mathcal P$ invariant under a group containing $A_k$, which is primitive. So
     the system is trivial.
   - Hence $K$ preserves $\mathcal P$, or $K$ is primitive.
4. **Primitive is impossible.** Suppose $K$ does not preserve $\mathcal P$. Choose $g\in K$ and a pair $P=\{p,p'\}$ with
   $\{gp,gp'\}=\{a,b\}\notin\mathcal P$. Let $a'$ be the partner of $a$. Choose $Q\ne P$ with $a'\notin gQ$; at most one $Q$ fails.
   Then $\sigma=g\tau_{PQ}g^{-1}=(a\,b)(x\,y)$ with $\{x,y\}=gQ$, and $a'\notin\{b,x,y\}$.
   - Choose a pair $Z=\{z,z'\}$ disjoint from $\{a,a',b,x,y\}$. At most 4 pairs are excluded and $k\ge7$.
   - Put $\rho=\tau_{\{a,a'\}Z}=(a\,a')(z\,z')\in K$. The supports of $\sigma$ and $\rho$ meet only in $a$. So $(\sigma\rho)^2$ is
     a 3-cycle on $\{a,a',b\}$.
   - $K$ is primitive (step 3) and contains a 3-cycle, so $K\supseteq A_{2k}$ (Jordan). This is a contradiction.
5. **Pairing-preserving is impossible.** If $K$ preserves $\mathcal P$, then $K\le W\cap G^*=C_{G^*}(c)$. So
   $\mathrm{fix}=|C_{G^*}(c)|\,|c^{G^*}\cap K|/|K|\ge|c^{G^*}\cap K|$.
   - The class of $c$ does not split in $A_{2k}$ (no odd cycle lengths). So $c^{G^*}\cap K$ is the set of all fixed-point-free
     involutions in $K$.
   - Let $\pi$ be an involution in the image of $K$ in $S_k$, with lift $h=(v;\pi)\in K$. Elements $(w;\pi)$ with $w_R=1$ on every
     $\pi$-fixed pair $R$, and $w$ constant on each 2-cycle of $\pi$, are fixed-point-free involutions. Such a $w$ is reachable from $v$
     inside $K$ if $K\cap V=V$. It is also reachable if $K\cap V=E_V$ and the weight parity matches $k$.
   - When $K\cap V=E_V$, weight parity is a homomorphism on the image. It is trivial on $A_k$ ($A_k$ is perfect), and $c=(\mathbf1;1)$
     has weight $k$. So if $k$ is odd, then $K\cap V=V$, and if $k$ is even, the parity of lifts of $\pi\in A_k$ is even $\equiv k$.
     Either way, every involution $\pi\in A_k$ lifts to a fixed-point-free involution of $K$.
   - So $|c^{G^*}\cap K|\ge1+3\binom k4\ge106$, and $\mathrm{fix}\ge4$. This is a contradiction. $\square$

The only citation is Jordan's theorem (a primitive group containing a 3-cycle contains $A_n$), which is standard. Steps 1–5
were written before the GAP run. The run covers $k=4,5,6$, where step 2's "index $<k$" fails.

---

## 3. Consequences

**Corollary B1 (real-data CRT for trinomials).** Let $E\subset\mathbb R$ and $f=x^n+ax+b\in E[x]$ with Galois group $S_n$ over
$E$. Let $s\le3$ be its number of real roots and $2k=n-s$ the number of nonreal ones, with $k\ge4$. Let $E_*=E(r_1,\dots,r_s)$; it lies
in $\mathcal T_M(E)$, since the $r_i$ are trinomial roots. Then $G_*=S_{2k}$ on the nonreal roots, and $c$ is fixed-point-free.
So for every real $\theta\in N$ not in $E_*(\sqrt{\operatorname{disc}})$, for example $\theta=\operatorname{Re}z$ or $|z|^2$
for a nonreal root $z$:

$$\theta\in\mathcal T_M(E)\ \Longrightarrow\ \text{every tower over }E_*\text{ reaching }\theta\text{ has a decisive step with}\ \ge4\ c\text{-stable blocks},\ q\ge q_{\min}(S_{2k}),$$

and (Y-av)$_E$ fails. For $k=4$: $q\ge15$, decisive degree $\ge30$. The same holds for any polynomial with group $S_n$ whose
real roots lie in $\mathcal T_M(E)$. `[proof-review]` (Theorem B is `[exact]` for $k\le6$.)

**Corollary B2 (the Wall-Twist instance; corrects `Wall-Twist.md` §4).** For $f=Z^{10}-uZ+u$ over $E=R(u)$, ordered at
$u\to+\infty$: $s=2$, $k=4$, $m(\operatorname{Re}z_k/E_*)=4$. So:
- **a single** $a_k=\operatorname{Re}z_k\in\mathcal T_M(R(u))$ already refutes (Y-av)$_{R(u)}$. Before, all four were needed
  (§4's $\lambda$);
- the $a_k$ are **not silent** in the sense of Lemma 1. Every tower reaching one of them passes through a decisive point,
  with $\ge4$ stable blocks and $q\ge15$, over a reachable field;
- so the MO draft's question (`MO-draft-real-quadratic-factors.md`) is Isaacs-structured, not RD-type. A "yes" for even one
  $a_k$ exhibits a reachable decisive point over $R(u)$. A "no" is (Y-av)-type information, not RD information.

The sentence in `Wall-Twist.md` §4, "Each $\operatorname{Re}z$ is a silent target over $R(u)$ … so Theorem I says nothing about
it, and (Y-av) depends on silent targets, whose difficulty is of RD type", is **superseded** for $q\ge5$. It is correct for
$m$ at the base $R(u)$ itself, which was the only base checked. For $Z^{2q}-uZ+u$ with $q\ge5$ (so $k=q-1\ge4$), the same
correction holds.

**Corollary B3 (silent table, `Wall-Isaacs.md` §2).** Rerun the table with $m^*$:
- real-data $\mathrm{CRT}_6$ ($k=3$) stays silent: $m(S_6,c)=2$. The base change through a real-root adjunction is the only
  one tried here.
- real-data $\mathrm{CRT}_n$ for trinomials with $\ge8$ nonreal roots becomes Isaacs-structured (B1).
- Real roots of non-trinomial polynomials (the sextic rows, the totally real targets): base change by their own real roots
  is circular, and no other reachable base change was examined. **Unchanged.**

---

## 4. What this does and does not change

| Node | Before | After |
| --- | --- | --- |
| Silentness (`Wall-Isaacs.md` §2) | measured over the given base | must be measured over reachable bases ($m^*$, Lemma 1). Directly reachable elements stay silent |
| `Wall-Twist.md` §4, real parts of $Z^{2q}-uZ+u$ | silent, "RD type"; (Y-av) needs all of them | Isaacs-structured for $q\ge5$; one real part refutes (Y-av)$_{R(u)}$ (B2) |
| Real-data CRT (`Wall-Complex.md`) | $\mathrm{CRT}_5$ decisive-hard (complex data); real-data $\mathrm{CRT}_6$ silent | adds: real-data CRT for trinomials with $\ge8$ nonreal roots is decisive-hard (B1). The $\mathrm{CRT}$ half of the factorisation $W_\mathbb C\wedge\mathrm{CRT}(M)$ is Isaacs-structured in all large degrees, apart from the silent residue |
| (Y-av)$_{R(u)}$ (the break point) | unchanged | unchanged. B2 makes its first instance cheaper to refute, not easier to prove |

**What this does not do.** It proves no membership and no non-membership. It does not decide (Y-av) over any base. The
remaining break point is still whether a decisive point on some $Y_\Pi$ is reachable from $R(u)$ (`Wall-Twist.md` §4).
What changed is that the MO question and real-data CRT for trinomials now sit on that break point. They do not sit on an
RD-type silent residue.

**Drift stop.** The obvious next step, "compute $m^*$ for more groups or more base changes", is a census. It is not proposed.
The uniform content is Lemma 1 plus Theorem B. The open uniform question is whether **every** target that is not silent
for trivial reasons is Isaacs-structured over some reachable base. That is, is the silent core exactly the elements reachable
without a decisive step? This is recorded as a question in IDEAS, not as a work item.

## Not checked / caveats

- Step 2 uses the list of $A_k$-submodules of the permutation module $\mathbb F_2^k$, which is standard for $k\ge5$.
- Step 5 assumes that the generic pair sums are distinct, so that the stabiliser of $\operatorname{Re}z$ is $S_2\times S_{2k-2}$, which does not
  contain $A_{2k}$. For $Z^{10}-uZ+u$ this is the distinct-pair-sums fact of the MO draft. It is `[numerical]` there and was not
  re-derived.
- The GAP descent through maximal subgroups lists each class of subgroups of order $\ge|C(c)|/3$. Classes are identified by
  `IsConjugate` in $G^*$.
