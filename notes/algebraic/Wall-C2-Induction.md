# Generic finiteness of the canonical map for every $n$ at $r_0=3$: induction on a divisor

*2026-12-31 · Claude Code (Opus 5.5) · Front 4 · continues [Canonical Forms](Wall-Canonical-Forms.md) §§6–7.*

**Result.** For every $n\ge6$ the circuit forms of [Canonical Forms](Wall-Canonical-Forms.md) Theorem R give a generically finite
canonical map on $X^{\rm pr}_{3,n-5}=X_{n,n-2}/(N_h\rtimes S_{n-5})$ (Theorem C2-3 below) [proof-review; base case exact mod p].
So $X^{\rm pr}_{3,n-5}$ is of **general type for every $n\ge6$**. This is the open step of
[Joint Variety](Wall-Joint-Variety.md) §6 ("is $X_{n,n-2}/(N_h\rtimes S_{n-5})$ of general type?"), so it decides Theorem C at
$k=n-5$ for all $n$. The descent of the forms to the quotient's resolution is the step that
[Canonical Quotient](Wall-Canonical-Quotient.md) (PR 29) settles; until that is merged, read "general type" with the
Joint Variety Lemma 4.1 proviso. The cases $r_0=1,2$ (Lead (RU)) stay open for $n\ge20$ (§6). §7 says plainly what this does to the wall: no part of the wall is closed; the family side of the $r_0=3$ open step is.

Scope: families only, as in Joint Variety §5. No root is acquired, and the wall status is unchanged.

## 0. Relevance gate

- *Uniform statement:* (C2) at $r_0=3$, all $n$. Equivalently, Theorem C at $k=n-5$, the open step of the joint-variety route.
- *Outcomes:* a proof decides that node (Joint Variety §6 target 1). A failure of the induction would have pointed back to lemma (W)
  of Canonical Forms §7. The end-to-end check (§4) could fail at any of its six steps.

## 1. Set-up

Columns $R_1,R_2,R_3$ are rational and the rest are helpers. $G$ is the complement graph of a circuit form (Theorem R) and $P_G$
its polynomial. By the determinant identity (Canonical Forms §7),
$P_G=\pm w^{S\cap\rm rat}\det[\prod_{i\in R_a}w_{i,h_l}]$.

**Anchor.** A family $\mathcal F$ of valid graphs on $n$ rows is *anchored* at distinct rows $(p,q,s,s_2)$ if in every member
$p,q,s,s_2\in N(R_1)$ and $p\in N(R_2)$. A member is *rich* if it has a row $w\notin\{p,q,s,s_2\}$ with $N(w)=\{R_1,R_2,R_3\}$.

**Moves** (new row $v$, new helper $u$):
- $D_s(G)$: the D-move of Canonical Forms §6 with $x_1=q$, $x_2=p$, $x_3=s$, $y_1=R_1$, $y_2=R_2$. So
  $N(v)=\{R_1,R_2,u\}$ and $N(u)=\{v,q,p,s\}$. Lemma D makes it valid.
- $D_{s_2}(G)$: the same with $x_3=s_2$.
- $G''=\sigma_{vw}\,D_s(G_{\rm rich})$: swap the labels of rows $v$ and $w$. Then $N(v)=\{R_1,R_2,R_3\}$ and $N(w)=\{R_1,R_2,u\}$.
  A relabelling of rows keeps (R1)–(R3), so $G''$ is valid.

**Propagation.** In all three, $N(R_1)$ loses $q$ and gains $v$, and $N(R_2)$ loses $p$ and gains $v$. So the new family is anchored at
$(v,p,s,s_2)$. The swap does not change $N(R_1)$ or $N(R_2)$ as sets, since both $v$ and $w$ lie in them. $D_s(G_{\rm rich})$ is
rich with the same $w$: the move does not touch $w\notin\{q,p,s\}$, and $w\notin\{v,p,s,s_2\}$.

## 2. Two restriction formulas on the divisor $Z=\{w_{vu}=0\}$

$X'=X_{n+1,n-1}$ is smooth at the general point of $Z$. There $(Y_{\rm old},z_{\rm old},z_u,w_{vu})$ are local coordinates and
$Y_v=w_{vu}^2-z_u$. $Z$ is irreducible: it is the multiquadratic cover of $X_n\times\mathbb A^1_{z_u}$ given by
$w_{iu}^2=Y_i+z_u$ and $w_{vj}^2=z_j-z_u$. Let $\nu={\rm ord}_Z$.

A term $w^{\pi S'}$ of $P_{G'}$ contains $w_{vu}$ iff the helper placed at position $u$ is not adjacent to $v$.

**(F1)** For $G'=D_s(G)$ the only helper adjacent to $v$ is $u$. So exactly the terms with $\pi(u)=u$ survive on $Z$. In them row $v$
fills every old helper column, whatever $\pi$ is. Hence
$$P_{D_s(G)}\big|_Z=\pm A_s\,w_{qR_1}w_{pR_2}\,P_G,\qquad A_s=\prod_{i\ {\rm old},\,i\notin\{q,p,s\}}w_{iu}\cdot w_{vR_3}\prod_{l\ {\rm old\ helper}}w_{vl}.$$
$A_s$ does not depend on $G$. Since $P_G\ne0$ and $Z\to X_n$ is dominant, $\nu(P_{D_s(G)})=0$.

**(F2)** In $G''$ no helper is adjacent to $v$, so every term contains $w_{vu}$. Hence $P_{G''}|_Z=0$. By Theorem R, $P_{G''}\ne0$. So
$\nu(P_{G''})\ge1$.

Both formulas are checked exactly at $\mathbb F_p$-points of $Z$, with $p=10^9+7$, on 21 base graphs:
`scripts/WALL_C2_factorization_check.py` (+ `.out`), 21/21 each [exact mod p].

## 3. Theorem C2-3

**Theorem C2-3.** Suppose $\mathcal F_n$ is anchored, contains a rich member, and its forms give a generically finite map on
$X_{n,n-2}$. Then
$$\mathcal F_{n+1}=\{D_s(G):G\in\mathcal F_n\}\cup\{D_{s_2}(G^*)\}\cup\{G''\}$$
(for any $G^*\in\mathcal F_n$) has the same three properties on $X_{n+1,n-1}$. The base case $n=6$ holds (§4). Hence the circuit forms give a
generically finite canonical map on $X^{\rm pr}_{3,n-5}$ for every $n\ge6$.

*Proof.* Anchoring and richness: §1. For finiteness we need $n+m$ algebraically independent ratios on $X'$, where $m=n-2$ and $\dim X'=n+m$.
1. *Residues from the old level.* Fix $G_0\in\mathcal F_n$. By (F1), the residue of $P_{D_s(G)}/P_{D_s(G_0)}$ on $Z$ is the pull-back of
   $P_G/P_{G_0}$ along the dominant map $Z\to X_n$. The $A_s$ and $w$-factors cancel. By hypothesis these generate a subfield of
   transcendence degree $n+m-2$.
2. *One fibre direction.* By (F1) again, the residue of $P_{D_{s_2}(G^*)}/P_{D_s(G^*)}$ is $A_{s_2}/A_s=\pm w_{su}/w_{s_2u}$. Its square
   $(Y_s+z_u)/(Y_{s_2}+z_u)$ is not constant on the fibres of $Z\to X_n$, while the subfield of step 1 is. So the residues reach
   transcendence degree $n+m-1=\dim Z$.
3. *Normal direction.* $g=P_{G''}/P_{D_s(G_0)}$ has $\nu(g)\ge1$ by (F2).
4. *Valuation lemma.* Let $f_1,\dots,f_{n+m-1}$ have $\nu=0$ and algebraically independent residues, and let $\nu(g)>0$. Suppose
   $F(f,g)=\sum_eF_e(f)g^e=0$. Each $F_e\ne0$ has $\nu(F_e(f))=0$, because its residue is $F_e(\bar f)\ne0$. So the terms have the
   distinct values $e\,\nu(g)$, the smallest is unique, and $F(f,g)\ne0$. Hence $f_1,\dots,f_{n+m-1},g$ are algebraically independent.
5. So the field generated by the ratios of the forms of $\mathcal F_{n+1}$ has transcendence degree $n+m=\dim X'$. The map is
   generically finite on $X'$, and hence on the quotient, since $X'\to X'/G$ is finite. $\square$

[proof-review]. The step most worth auditing is (F1), the claim that the surviving sum is exactly $\pm w_{qR_1}w_{pR_2}P_G$ times a
$G$-independent factor. It is checked numerically in §2, but the sign bookkeeping of the restricted permutations is written only in
words.

**Corollary.** $X^{\rm pr}_{3,n-5}$ is of general type for every $n\ge6$, with the descent caveat of the Result paragraph. By
[Joint Variety](Wall-Joint-Variety.md) Corollary 5.1 (easy addition), at the open step $(r_0,k)=(3,n-5)$ with varying helper field,
no family of solutions parametrised by a rational variety, a curve of genus $\le1$ or an abelian variety is Zariski dense in the
solution variety, for any $n$. Before this, that was known only for $n\le19$ (Canonical Forms §7). This was the "Elliptic Shifts
parameters are not covered" gap of Joint Variety §4.

## 4. Base case and end-to-end check [exact mod p]

`scripts/WALL_C2_anchor_induction.py` (+ `.out`):
- *Base case.* It enumerates all valid circuits on 6 rows and 4 columns ($r_0=3$, $k=1$) anchored at rows $(0,1,2,3)$. There are 307,
  with a rich member at row 4. A random subfamily of 31 has full gradient rank 9 at an $\mathbb F_p$-point, so the map is generically
  finite at $n=6$.
- *End-to-end check of the chain* (AGENTS §5 rule 2(b)). It runs the construction $\mathcal F_n\to\mathcal F_{n+1}$ for $6\le n\le12$.
  Every member is re-verified valid and anchored by the pebble game, and the family's gradient rank is full at every level.

## 5. Tropical attempts and a scoped no-go

**Monomial valuations** (`v(Y_i)=-M_i`, `v(z_j)=-N_j`). Then $v(w_{ij})=-\tfrac12\max(M_i,N_j)$. The initial term of $P_G$ is
governed by an assignment problem. Only the complement graph enters: minimise $\sum_a\sum_{i\in N_G(a)}\max(M_i,N_{\pi a})$. The
term dies iff the 0/1 matrix of edges lying in some optimal assignment has determinant 0. In tests, random weights kill almost
every form once $n\ge10$, because the ties cancel. There is also a scoped no-go [proof-review, short]: if every D-step puts the new
row above all weights and the new helper just below it, every D-image whose leading term survives gets the same exponents (3, 3) on the newest coordinates.
So the tropical rank of a family of D-images falls at least 2 short at every level. The working proof above avoids monomial
weights and uses the divisor $Z$ instead.

## 6. One or two rational columns (Lead RU): what works and the exact break point

*Added later on 2026-12-31.* Steps 1–2 of Theorem C2-3 work for $r_0=2$ with $y_1,y_2=R_1,R_2$: (F1) holds because $u$ is still the only
helper adjacent to $v$. The missing piece is step 3, an element with positive order along $Z=\{w_{vu}=0\}$.

**No-go 6.1 (scope: single forms) [proof-review].** For $r_0\le2$, no circuit form and no Lemma P form $\omega\sum_\pi{\rm sgn}(\pi)\,\pi\cdot(w^S(Y_v+z_u))$
vanishes on $Z$.
- *Circuit forms.* $v$ has degree $\ge3$ and at most two rational neighbours, so some helper $a\sim v$. The terms with $a$ placed at
  $u$ survive on $Z$. They are distinct basis monomials, so they do not cancel.
- *$Q=Y_v+z_u$ forms.* These vanish on $Z$ only if $v$ is adjacent to no helper in $H=S^c\setminus\{vu\}$. But the flat
  $V\setminus\{v\}$ requires $e_H(V\setminus v)=2|V|-1-\deg_Hv\le2|V|-5$, so $\deg_Hv\ge4$. With at most two rational columns that is impossible.
- *Test* (`scripts/WALL_C2_restriction_kernel.py` + `.out`) [exact mod p]. The restrictions to $Z$ of 40 random circuit forms stay linearly
  independent for $7\le n\le9$, $r_0=1,2,3$ (rank 40 on $Z$ and on $X'$). So a vanishing combination, if one exists, is not visible
  in small random spans.

**Half of a fix: the column swap (proof-review).** Use instead the flag $\Delta\supset L$, where
$\Delta=\{w_{\cdot u}=w_{\cdot R_1}\}$ is a component of $\{z_u=z_{R_1}\}$ (a prime divisor along which $X'$ is generically smooth), and
$L=\Delta\cap Z$. On $L$, columns $u$ and $R_1$ coincide, $Y_v=-z_u$, and the old coordinates are free. So $L$ is a cover of $X_n$ with
$\dim L=n+m-2$.
- D-images have value $(0,0)$, and by (F1) their residues on $L$ are the pull-backs $P_G/P_{G_0}$: transcendence degree $n+m-2$.
- Let $G_b=\tau_{uR_1}D_s(G)$ be the D-image with columns $u$ and $R_1$ exchanged. It is valid when $\deg R_1$ is even and $\ge4$, and
  it is anchored at $(v,p,s)$, since $N_b(R_1)=\{v,q,p,s\}$. On $L$ only the terms with $\pi(u)=u$ survive in both, and those agree term
  by term because columns $u$ and $R_1$ coincide there. So $P_{D_s(G)}-P_{G_b}$ has value $(0,\ge1)$.
- What is still missing is one element with **positive order along $\Delta$** that the induction can carry, i.e. one that is a ratio of
  anchored forms. The natural candidate is the $S_{k+1}$-alternation $\Psi$ that treats $R_1$ as a helper (an $r_0=1$-type circuit form). It
  is a valid $r_0=2$ form, since the $r_0=2$ flat conditions are a subset of the $r_0=1$ ones. It vanishes on $\Delta$ by antisymmetry.
  But it is a sum of graphs $\tau_{R_1h}G$ whose $R_1$-neighbourhoods vary with $h$, so they cannot share an anchor. With $\Psi$, the
  rank count closes at any single level. Without an anchored replacement it does not propagate.

**Break point (RU-C2).** Find, at each level, a ratio of anchored circuit forms with positive order along $\Delta$ or along $Z$.
Alternatively, replace the anchor by "admissibility chains": members linked by a shared D-choice, plus a hub member whose $R_1$ is adjacent
to almost every row, which keeps the $A$-factors in the field. A complete proof at this point gives (RU) at $r_0=1,2$ for every $n$, a node.
It is not a reformulation of the earlier gap: the $(0,1)$ direction is now supplied, and the remaining object is one named element.
For $r_0=1$ the D-move also needs a helper $y_2$, which adds a second survivor to (F1).

### 6.1 Why the anchored induction does not reach $r_0=2$ (scoped no-go, later on 2026-12-31) [proof-review]

*Scope:* inductions of the shape of Theorem C2-3. They use D-moves with both deleted edges at rational columns (needed so that $u$ is
the only helper adjacent to $v$, which keeps (F1) to one term), residues on a codimension-2 locus $L\subset Z\cap\{w_{\cdot u}=w_{\cdot R_c}\}$,
and one element of positive order along a divisor $D_1\supset L$ chosen among $Z$, $\Delta_c=\{w_{\cdot u}=w_{\cdot R_c}\}$ and
$Z_{R_c}=\{w_{vR_c}=0\}$.

1. *The factor that must be common.* On $L$, (F1) gives the residue $M_c\,P_X$ with
   $M_c=w_{x'R_{c'}}/(w_{x'R_c}w_{x_3R_c})$. Here $x'$ is the row whose edge to the other rational column $R_{c'}$ is deleted. So
   $x'$ and $x_3$ must be the same for all members, or the ratios of the $M_c$ must be supplied separately.
2. *Supply.* D-moves preserve column degrees, and the rational degrees are bounded ($\deg R_1+\deg R_2\le10$, since the helpers take
   $\ge4(n-4)$ of the $4n-6$ edges). The only row that enters a rational neighbourhood at a step is the new row $v$. So the common row
   $x'$, which is consumed from $R_{c'}$, must be the newest $v$ at every step.
3. *The positive-order element.*
   - $D_1=Z$ is impossible (No-go 6.1).
   - $D_1=Z_{R_c}$ needs a member with $v\not\sim R_c$. That member is compatible with $x'=v$ only when $x'$ is deleted from $R_{c'}$,
     i.e. $y_1=R_{c'}$. Then $x_2$ is consumed from $R_c$ and must lie in $N(R_1)\cap N(R_2)\setminus\{v,x_3\}$. That pool loses $x_2$ at
     each step and never gains a row, since the new common row $v$ is taken as the next $x'$. So it runs out after a bounded number of
     steps.
   - $D_1=\Delta_c$ needs the $S_{k+1}$-alternation $\Psi$. Its summands $\tau_{R_ch}Y$ have $R_c$-neighbourhoods $N_Y(h)$, so with
     $y_1=R_c$ they cannot share $x'$.

**The one variant still alive.** Take $D_1=\Delta_1$ and D-moves with $y_1=R_2$, $y_2=R_1$. Then $M_c=w_{x_1R_2}/(w_{x_1R_1}w_{x_3R_1})$
depends only on $x_1,x_3\in N(R_2)$, which is the same for every summand of $\Psi$. Each summand $\tau_{R_1h}Y$ still needs its own
$x_2\in N_Y(R_2)\cap N_Y(h)$. That holds if $N_Y(R_2)$ contains a row adjacent to all but one helper. By the row-degree count
($\sum\deg=4n-6$, every row $\ge3$) such a row (degree $\ge n-4$) exists only in near-extreme graphs in which all but at most two other rows have degree exactly 3. So
the invariant would have to keep that shape. **Break point (RU-C2′):** an induction that keeps a row of degree $\ge n-4$ adjacent to $R_2$
together with the $\Psi$-structure, or a proof that this extreme shape is not preserved. Not attempted further here.

## 7. What this does to the wall

Plainly: **no part of the wall itself is closed.** The wall asks for a root of every prescribed input in $P_{\rm Alg}$. Nothing here
acquires a root or rules one out. What changes is the status of one family of constructions.

- **Closed for every $n$ (families, $r_0=3$).** At the open step $(r_0,k)=(3,n-5)$ of the Elliptic Shifts route with a fourth
  (helper) form and varying helper field, the solution variety is of general type. Before, [Joint Families](Wall-Joint-Families.md) had
  excluded rational families (Theorem U) and covering families of genus $\le1$ curves (Theorem E), and listed "$\kappa=0$ families without
  elliptic curves" as open. Now no dominant family parametrised by any variety that is not of general type exists (Joint Variety Cor. 5.1,
  easy addition). That family side is done.
- **Fixed number field (reduction, not a closure).** With OpenAI's strong Bombieri–Lang (unrefereed, [proof-review] input, Joint Variety
  Cor. 5.2), for each fixed number field $K$ the solutions lie in a proper closed subset, now at the open step for every $n$. This is one
  field at a time. It is not effective, and it says nothing over $P$, which is not finitely generated.
- **Still open on this route:** (i) the sporadic and special points, i.e. points over the fields the construction can actually reach
  (the (B-ar)-type demand recorded in Joint Families §5); (ii) $r_0=1,2$ for $n\ge20$ (§6); (iii) the $S_n$ quotient (varying generator
  field) and the row-scalar variant of Elliptic Shifts §6, which Joint Variety §5 lists as untreated.
- **Unaffected:** the current assignment (the offset point test, Global Factors §8.3) and the (B-ar) node. The joint-variety route is a
  family-level no-go, so it removes one way a uniform construction could have worked. It cannot supply the missing root.

## 8. Scripts

| script | output | tag |
|---|---|---|
| `scripts/WALL_C2_anchor_induction.py` | `WALL_C2_anchor_induction.out`: base case, chain $6\le n\le12$ | [exact mod p] |
| `scripts/WALL_C2_factorization_check.py` | `WALL_C2_factorization_check.out`: (F1), (F2) | [exact mod p] |
| `scripts/WALL_C2_restriction_kernel.py` | `WALL_C2_restriction_kernel.out`: No-go 6.1 test | [exact mod p] |
| `scripts/WALL_C2_tropical.py`, `scripts/WALL_C2_tropical_dchains.py` | §5 tropical tests (printed, not kept) | [numerical weights; exact rank] |
