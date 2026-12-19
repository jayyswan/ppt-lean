# Wall-Loop (R5, session 1): the W3 loop with exact degrees, which measures fail, and the Klein boundary

2026-12-19, Claude Code (Opus 5.5). This is the main line R5 of `Wall-Review-2026-12-19.md` §3: attack (B-ar) by finding a
measure that strictly drops around the W3 loop. Write-first. The only computation is one exact table,
`scripts/WALL_loop_numbers.py` (output `scripts/WALL_loop_numbers_out.txt`, under 1 s).

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* Every positive route to the wall goes around one loop: a decisive turn (a 4-real target needs a point on a
  decisive curve) and a silent turn (a silent field needs a point on its trinomial Tschirnhaus curve). A proof by induction needs a
  measure on auxiliary fields that strictly drops somewhere on the loop, for **all** targets. The question is which measures can drop, and
  for which classes of constructions.
- (ii) *Outcomes.* A measure that provably drops for a named class gives an induction scheme, i.e. a proof shape whose single remaining
  input is strictly smaller than (B-ar). A proof that a class cannot make any measure drop is a scoped no-go for that class.
- **Outcome.**
  - Degree, real count $m$ and the 2-part fail as measures (§2).
  - The measure that does drop in every known positive case is the **monodromy of the auxiliary pencil**. At $D=5$ that monodromy is solvable.
  - **Theorem K** (unconditional, §3): the pencil mechanism that makes the loop drop at $D=5$ (Bring–Jerrard; Klein's icosahedral
    resolvent) is *Galois-stable*, and for $D\ge6$ every Galois-stable pencil has nonsolvable monodromy. More generally, every equivariant
    descent stops at a curve of genus $\ge1+D!/168$.
  - The remaining input is **(GP)**, solvable pencils whose conjugates are not projectively equivalent (§4). It is strictly smaller than
    (B-ar), because Theorem K removes the stable class from it.

---

## 1. The loop with exact degrees `[exact]` (table) / `[proof-review]` (identifications)

**Silent turn.** Let $f\in k[x]$ have degree $D$, a real root $\alpha$, and group $\supseteq A_D$, with $k\subset\mathbb R$. Write $N_f$ for its
splitting field. The **trinomial Tschirnhaus curve** is
$$T_f=\{c\in\mathbb P^{D-1}:\ p_j\big(\textstyle\sum_ic_i\alpha^i\big)=0,\ 1\le j\le D-2\},$$
where $p_j$ is the $j$-th power-sum trace. A point $c\in T_f(E)$ with $E\supseteq k$ gives $\beta=\sum c_i\alpha^i$, a root of a trinomial
$y^D+ay+b$ over $E$, and $\alpha\in E(\beta)$ off a proper closed subset. Over $N_f$, the coordinates $y_j=\sum_ic_i\alpha_j^i$ identify $T_f$ with
$$X_D=\{y:\ e_1(y)=\dots=e_{D-2}(y)=0\}\subset\mathbb P^{D-1},$$
the Galois closure of the 3-point trinomial cover (monodromy $S_D$; branch cycles a $D$-cycle, a $(D-1)$-cycle and a transposition). $T_f$ is
the twist of $X_D$ by the $S_D$-torsor of $f$. $X_D$ is smooth: a trinomial has at most one double root, so the Jacobian contains a
$(D-2)$-Vandermonde (digest 07, Obstruction 2). It is a complete intersection of degrees $2,\dots,D-2$ in $\mathbb P^{D-2}$.

**Decisive turn.** A totally real $S_d$ target $K$ needs a sign-admissible point on the labelled curve $C_K$. $C_K$ is the twist of
$C_0=X_{2d}/(S_2)^d$ by the $S_d$-torsor of $K$ (`Wall-Twist.md` Thm T). Its quotient is $Y_\Pi=C_0/S_d$, the unlabelled curve.

**Both turns are parametricity questions.** This is the twisting lemma (Dèbes; see `Wall-Twist.md` Thm T for the decisive case). It is
standard and was not re-proved here.
- $T_f(E)\ne\varnothing$ iff some trinomial over $E$ has étale algebra $\cong E[x]/f$, i.e. the specialisation of $X_D\to\mathbb P^1_t$ at some
  $t\in E$ realises $f$'s torsor.
- $C_K(E)\ne\varnothing$ iff some $w\in Y_\Pi(E)$ has label torsor $\cong K\otimes E$.

`scripts/WALL_loop_numbers.py`:

| $D$ | $\deg T_D=(D-2)!$ | $g(T_D)$ (adjunction = Riemann–Hurwitz) | gonality $\ge(D-2)!/2$ | gon $>D$? | genus of a faithful $A_D$-curve $\ge$ |
| ---: | ---: | ---: | ---: | :---: | ---: |
| 5 | 6 | 4 | 3 | no | (0 allowed: $A_5\subset\mathrm{PGL}_2$) |
| 6 | 24 | 49 | 12 | yes | 6 (Hurwitz) |
| 7 | 120 | 481 | 60 | yes | 31 |
| 8 | 720 | 4 681 | 360 | yes | 241 |
| 10 | 40 320 | 524 161 | 20 160 | yes | 21 601 |

| target $d$ | $n=2d$ | $\deg(Y_\Pi\to\mathbb P^1)$ | $\deg(C_0\to\mathbb P^1)$ | $g(C_K)$ | gon$(Y_\Pi)\ge$ | gon$(C_K)\ge$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 10 | 945 | 113 400 | 13 225 | 6 | 630 |
| 6 | 12 | 10 395 | 7 484 400 | 1 048 921 | 40 | 28 350 |
| 9 | 18 | 34 459 425 | $1.25\times10^{13}$ | $2.23\times10^{12}$ | 56 307 | $2.04\times10^{10}$ |

- The gonality bound for $T_D$ is Lazarsfeld's bound for smooth complete intersections, $\mathrm{gon}\ge(d_1-1)d_2\cdots d_{r}$ (Lazarsfeld,
  *Lectures on linear series*, 1997, Ex. 4.12; cited, not re-proved). With $(d_i)=(2,3,\dots,D-2)$ it gives $(D-2)!/2$. At $D=5$ it is sharp: the
  Bring curve is trigonal.
- The decisive gonality bounds are (2.4) of digest 07. The two genus formulas for $T_D$ agree for $5\le D\le12$; the script asserts this.

## 2. Candidate measures tested against the loop

**2.1 Degree of the auxiliary field: fails for $D\ge6$ and for every decisive turn** `[proof-review]`.
- *Prop. 2.1 (pencil regress).* Suppose the auxiliary point is taken in a Hilbert-generic fibre of a pencil $\varphi:C\to\mathbb P^1$. Then its
  residue degree is $\deg\varphi\ge\mathrm{gon}(C)$, and its Galois closure has group $\mathrm{Mon}(\varphi)$.
- Silent turn: $(D-2)!/2>D$ for all $D\ge6$. Decisive turn: $6>5$ unlabelled and $630>5$ labelled, and the gap grows with $d$.
- So the degree drops only on silent turns with $D\le5$. That is exactly where the ledger's unconditional positive results stop: quintics with
  1 or 3 real roots are in $M$. The ledger's positive results sit exactly where the degree drops.
- Points outside generic fibres (sporadic points) evade Prop. 2.1. On each curve there are only finitely many of each degree $<\mathrm{gon}/2$
  (Frey). For the decisive turn one such point is needed for every twist $C_K$; nothing is known about them in either direction.

**2.2 The real count $m$ (`Wall-Isaacs.md`): drops once, then stays put.** One decisive turn whose point is chosen in a fibre with one
real point takes $m\ge4$ to $m\le1$. Silent turns keep $m\le1$. So $m$ measures only the order-sensitive half: it says when a decisive step is
forced, not how to pay for the silent ones.

**2.3 The 2-part of the index (`Wall-Review` §3 no-go): constant.** $L$ supplies every 2-power extension. Silent auxiliaries can be taken
of odd degree with one real place.

**2.4 Monodromy of the auxiliary pencil: the measure that drops in the known cases.** At $D=5$ the Bring–Jerrard step takes a point
of $T_f$ in a fibre of a degree-3 pencil with group $S_3$. The pencil itself is defined over a quadratic extension of $k(\sqrt{\operatorname{disc}f})$
(§3.1). The new auxiliary field is solvable, so it lies in $L$ and the loop closes. **An induction can only run on this measure:**
around the loop, the auxiliary field's nonsolvable content must drop. §3 asks which pencils can make it drop.

## 3. Theorem K: the Klein boundary `[proof-review]`, unconditional

Let $k'\subset\mathbb R$ with $k'\subseteq k\cdot L$. Then $N_f\cap k'L$ is solvable over $\mathbb Q$, so $\mathrm{Gal}(N_fk'/k')\supseteq A_D$. Let
$\pi:T_f\to\mathbb P^1$ be a pencil defined over a field $k''\supseteq k'$ in $k\cdot L$. Over $N_fk''$ it becomes $\tilde\pi:X_D\to\mathbb P^1$. The
condition that $\pi$ be $k''$-rational reads
$$\sigma(\tilde\pi)=\tilde\pi\circ\xi_\sigma\qquad(\sigma\in\mathrm{Gal}(\bar{\mathbb Q}/k'')),$$
where $\xi_\sigma\in S_D$ is the permutation of roots. So the Galois conjugates of $\tilde\pi$ are the maps $\tilde\pi\circ g$, $g\in A_D$.
Call $\pi$ **stable** if every $\tilde\pi\circ g$ ($g\in A_D$) is projectively equivalent to $\tilde\pi$, i.e. $\tilde\pi\circ g=\rho(g)\circ\tilde\pi$
with $\rho(g)\in\mathrm{PGL}_2(\bar{\mathbb Q})$. Since $\tilde\pi$ is nonconstant, $\rho(g)$ is unique and $\rho:A_D\to\mathrm{PGL}_2$ is a
homomorphism. In general the stabiliser $H=\{g:\tilde\pi\circ g\in\mathrm{PGL}_2\circ\tilde\pi\}$ is a subgroup of $A_D$.

> **Theorem K.** Let $D\ge6$.
> 1. Every stable pencil on $T_f$ has nonsolvable geometric monodromy.
> 2. More generally, let $\tilde\pi:X_D\to B$ be a nonconstant map with $\tilde\pi\circ g=\rho(g)\circ\tilde\pi$ for a homomorphism
>    $\rho:A_D\to\mathrm{Aut}(B)$. Then either $\rho$ is trivial and $\tilde\pi$ has nonsolvable monodromy, or $\rho$ is faithful and
>    $g(B)\ge1+D!/168$.
> 3. A non-stable solvable pencil has an $A_D$-orbit of at least $D$ projectively inequivalent pencils, which are Galois conjugates of each
>    other.

*Proof.*
1. The finite subgroups of $\mathrm{PGL}_2(\bar{\mathbb Q})$ are cyclic, dihedral, $A_4$, $S_4$ and $A_5$. $A_D$ is simple of order $>60$, so
   $\rho$ is trivial. Hence $\tilde\pi$ is $A_D$-invariant and factors through $q:X_D\to X_D/A_D$. Let $\Omega$ be the Galois closure of
   $\tilde\pi$. Then $\mathrm{Gal}(\Omega/\bar{\mathbb Q}(X_D/A_D))$, a subgroup of $\mathrm{Mon}(\tilde\pi)$, surjects onto
   $\mathrm{Gal}(X_D/(X_D/A_D))=A_D$. Twisting does not change geometric monodromy, so $\mathrm{Mon}(\pi)=\mathrm{Mon}(\tilde\pi)$ is
   nonsolvable.
2. $A_D$ is simple, so $\rho$ is trivial or faithful. If trivial, argue as in 1. If faithful: a genus-0 curve is excluded by 1. A genus-1 curve
   is excluded because its automorphism group $E\rtimes C_{2,4,6}$ has only solvable finite subgroups. So $g(B)\ge2$, and Hurwitz's
   bound $|A_D|\le84(g(B)-1)$ gives the claim.
3. The orbit of the pencil class has size $[A_D:H]$. A proper subgroup of $A_D$ ($D\ge5$) has index $\ge D$. If $H=A_D$ the pencil is stable,
   so 1 applies. $\square$

**Lemma K.4 (every solvable pencil factors equivariantly)** `[proof-review]`. Work over $\bar{\mathbb Q}$ with $D\ge6$. Let
$\psi:X_D\to\mathbb P^1$ have solvable monodromy, and let $H$ be its stabiliser as above. Let $g_1=1,\dots,g_N$ be representatives of
$H\backslash A_D$, and put $\Phi=(\psi\circ g_i)_i:X_D\to(\mathbb P^1)^N$, with image curve $B$. Then:
1. $\Phi$ is $A_D$-equivariant for an action of $A_D$ on $(\mathbb P^1)^N$ that permutes factors and applies $\rho(h_i)$ to them. Here
   $g_ih=h_ig_{\tau(i)}$ with $h_i\in H$.
2. $A_D$ acts faithfully on $B$.
3. $\psi=\mathrm{pr}_1\circ\Phi$, and $X_D\to B$ has solvable monodromy.
4. Either $X_D\to B$ is birational, or $g(B)\ge1+D!/168$ and the pencil problem moves to $B$.

*Proof.* (1) is the displayed computation. (2) If the action were trivial, every $\psi\circ g$ would be $A_D$-invariant, and K.1 would
contradict solvability. (3) The Galois closure of $\bar{\mathbb Q}(X_D)/\bar{\mathbb Q}(B)$ lies in that of
$\bar{\mathbb Q}(X_D)/\bar{\mathbb Q}(\mathbb P^1)$, and a subquotient of a solvable group is solvable. (4) is K.2. $\square$

So Theorem K's floor applies to **every** solvable pencil, not only stable ones. Either the pencil is "primitive", meaning its conjugates
already separate points of $X_D$, or it factors through a faithful $A_D$-curve of genus $\ge1+D!/168$.

**3.1 The $D=5$ case is exactly Bring–Jerrard** `[proof-review]`, standard facts.
- $T_f$ is the $(3,3)$-curve $Q\cap\{p_3=0\}$ on the quadric surface $Q=\{p_1=p_2=0\}\subset\mathbb P^3$. The two rulings give its two $g^1_3$'s.
- $A_5$ preserves each ruling and acts on it icosahedrally: the 4-dimensional representation is $2\otimes2'$ of $2.A_5$. So the ruling pencil is
  stable, with $\rho$ icosahedral and monodromy $\subseteq S_3$.
- The twisted target is the conic $B_f$, defined over $k(\sqrt{\operatorname{disc}f})$. It has points over a quadratic extension, and that is
  the square root in Bring–Jerrard. Over $\mathbb R$ the rulings are real iff $Q$ has signature $(2,2)$, i.e. $f$ has exactly one real root.
  This is the ledger's "1-real quintics close by Bring–Jerrard".
- **Theorem K says this mechanism has no analogue in any degree $D\ge6$.** The exceptional fact behind it is $A_5\hookrightarrow\mathrm{PGL}_2$,
  together with Tsen-type splitting of the twisted target (a conic).

**3.2 Equivariant chains stop at a genus floor.** The classical continuation (Klein–Gordan) replaces $\mathrm{PGL}_2$ by $\mathrm{PGL}_3$
($A_6$, Valentiner group) or $\mathrm{PGL}_4$ ($A_7$). A curve has no equivariant map onto $\mathbb P^k$ with $k\ge2$. What it gets is an
equivariant map to a curve $B\subset\mathbb P^k$ with a faithful $A_D$-action, and by K.2 such a $B$ has genus $\ge1+D!/168$. Example: the Wiman
sextic, genus 10, which as far as I know is the least genus with an $A_6$-action (cited, not re-checked). The twist $B_f$ needs a point over
a reachable field, and by the twisting lemma this is again a parametricity question, now for the $A_D$-cover $B\to B/A_D$.
- So **equivariant descent can lower the genus of the parametricity problem from $g(X_D)\approx D!/4$ to at best about $D!/168$**, a bounded factor
  ($\le42+o(1)$), and never to genus $\le1$ once $D\ge6$.
- In K.2, an equivariant chain in which every step has solvable monodromy must have a faithful $\rho$ at every stage, so it ends at such a floor
  curve.

**3.3 The decisive turn.** The same argument applies to $C_0\to Y_\Pi$, using the label action of $A_d$.
- For $d\ge6$: stable pencils on $C_K$ have nonsolvable monodromy, and equivariant chains stop at genus $\ge1+d!/168$.
- For $d=5$, an icosahedral layer exists over $\bar{\mathbb Q}$ (Tsen splits the conic over $\bar{\mathbb Q}(C_0/A_5)$). But it only peels off a
  conic: the point on $C_0/A_5$ with prescribed fibre is still needed.

**Scope.**
- Theorem K is about pencils that are twists of equivariant ones (stable), and about equivariant chains. It says nothing about non-stable
  pencils (§4), about sporadic points, or about towers in which a silent target is reached by several steps rather than one Tschirnhaus point.
- It is unconditional and needs no RD hypothesis. It is about the *mechanism* of Bring–Jerrard/Klein, not about resolvent degree: RD measures
  parameter counts over $\mathbb C$, whereas Theorem K concerns which pencils descend to fields solvable over $k$.

## 4. The new break point (strictly smaller): non-stable solvable pencils

> **(GP$_D$).** For a degree-$D$ field $k(\alpha)$ with one real place and group $\supseteq A_D$, over $k\subset M$: is there a field
> $k''\subset k\cdot L$ and a $k''$-rational pencil $\pi:T_f\to\mathbb P^1$ with **solvable** geometric monodromy and a real arc of
> $T_f(\mathbb R)$ (the branch through the real root) mapping homeomorphically onto an interval?

- **What a yes gives.** Rational parameters on that interval give real points of $T_f$ with solvable residue fields over $k''$, so in
  $k\cdot L$. Hence $\alpha\in\mathcal T_M^L(k)$ in one trinomial step. A yes for all $D$ and all $k\subset M$ gives the silent half of
  (MS-2). The analogous statement for $C_K$, with sign-admissibility, gives the decisive turn, and with Wall-Sym the wall for $M$.
- **What Theorem K adds.** Any such pencil is non-stable. Its stabiliser $H\subsetneq A_D$ has index $\ge D$, $\rho(H)$ is cyclic,
  dihedral, $A_4$, $S_4$ or $A_5$, and the pencil comes in $\ge D$ Galois-conjugate, projectively inequivalent copies on $X_D$. So the stable
  class, which contains the only known mechanism, is excluded. What remains is strictly smaller than (B-ar).
- **What a no would give.** A scoped no-go: one-step silent turns over solvable base change never close for $D\ge6$. Then a proof must use
  sporadic points or multi-step silent towers.
- **First test (finite, uniform in the sense of §5.2: it is a counterexample search for "(GP$_6$) fails").** Enumerate $H\le A_6$ with
  $\rho:H\to\mathrm{PGL}_2$ nontrivial, and ask whether $X_6/\ker\rho$ admits an $H/\ker\rho$-equivariant map to $\mathbb P^1$ of degree $\le4$
  whose $A_6$-orbit satisfies the Galois-twisted rationality condition of §3. This needs GAP and explicit models of $X_6$ (genus 49). It was
  **not run** this session.

## 5. What this does not do

- It proves no new membership, and it does not change whether the wall is true.
- It is not a reformulation. Theorem K is a decided, unconditional no-go for a named class of constructions: stable pencils and equivariant
  chains, the Bring–Jerrard/Klein mechanism. The new break point (GP) is (B-ar) with that class removed.
- No search for sporadic points was run. The ledger's sieve analogue (`LeadB-M8-benchmark.md`, $n=18$) found nothing, and at genus 106
  (unlabelled, $d=5$) the heuristic count over $\mathbb Q$ is $\ll1$. Running it would be per-instance drift.
- Cited, not re-proved: Lazarsfeld's gonality bound, the twisting lemma, Hurwitz's bound, the finite subgroups of $\mathrm{PGL}_2$, the
  Bring-curve geometry, the minimal genus 10 for $A_6$, and Frey's finiteness of low-degree points.

## 6. Next

1. **(GP$_6$) first test** (§4), GAP and explicit $X_6$. Pre-registered stop: one session. If no non-stable solvable pencil of degree
   $\le4$ on any $X_6/\ker\rho$ satisfies the twisted rationality condition, record the scoped negative "degree-$\le4$ non-stable pencils fail
   at $D=6$" and do not go to $D=7$ (drift stop). Write instead what the failure says about all $D$.
2. A uniform attempt at (GP), continuing Lemma K.4. The non-birational case moves (GP) to faithful $A_D$-curves of genus
   $\ge1+D!/168$. So the case to attack is the *primitive* one: $\psi$ with solvable monodromy whose $\ge D$ conjugates generate
   $\bar{\mathbb Q}(X_D)$. Its break point is to bound $\deg\psi$ from below using the solvable (affine, prime-power) structure of each primitive
   factor of $\psi$, against $g(X_D)$ via Riemann–Hurwitz on $\Phi$. A contradiction for large $D$ would make one-step silent turns over
   solvable base change impossible for large $D$, a decided scoped no-go. Its failure would give a candidate pencil shape.
