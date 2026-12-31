# Generic finiteness of the canonical map for every $n$ at $r_0=3$: induction on a divisor

*2026-12-31 · Claude Code (Opus 5.5) · Front 4 · continues [Canonical Forms](Wall-Canonical-Forms.md) §§6–7.*

**Result.** For every $n\ge6$ the circuit forms of [Canonical Forms](Wall-Canonical-Forms.md) Theorem R give a generically finite
canonical map on $X^{\rm pr}_{3,n-5}=X_{n,n-2}/(N_h\rtimes S_{n-5})$ (Theorem C2-3 below) [proof-review; base case exact mod p].
So $X^{\rm pr}_{3,n-5}$ is of **general type for every $n\ge6$**. This is the open step of
[Joint Variety](Wall-Joint-Variety.md) §6 ("is $X_{n,n-2}/(N_h\rtimes S_{n-5})$ of general type?"), so it decides Theorem C at
$k=n-5$ for all $n$. The descent of the forms to the quotient's resolution is the step that
[Canonical Quotient](Wall-Canonical-Quotient.md) (PR 29) settles; until that is merged, read "general type" with the
Joint Variety Lemma 4.1 proviso. The cases $r_0=1,2$ (Lead (RU)) stay open for $n\ge20$. The break point is in §5.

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

## 5. Tropical attempts, a scoped no-go, and the break point at $r_0\le2$

**Monomial valuations** (`v(Y_i)=-M_i`, `v(z_j)=-N_j`). Then $v(w_{ij})=-\tfrac12\max(M_i,N_j)$. The initial term of $P_G$ is
governed by an assignment problem. Only the complement graph enters: minimise $\sum_a\sum_{i\in N_G(a)}\max(M_i,N_{\pi a})$. The
term dies iff the 0/1 matrix of edges lying in some optimal assignment has determinant 0. In tests, random weights kill almost
every form once $n\ge10$, because the ties cancel. There is also a scoped no-go [proof-review, short]: if every D-step puts the new
row above all weights and the new helper just below it, every D-image whose leading term survives gets the same exponents (3, 3) on the newest coordinates.
So the tropical rank of a family of D-images falls at least 2 short at every level. The working proof above avoids monomial
weights and uses the divisor $Z$ instead.

**Break point at $r_0=1,2$.** Steps 1–2 work for $r_0=2$ (take $y_1,y_2=R_1,R_2$). Step 3 needs a form with $\nu_Z>0$, i.e. a valid graph
in which no helper is adjacent to $v$. With $r_0\le2$ rational columns, $v$ has degree $\ge3$, so some helper is adjacent to $v$ and
its terms survive on $Z$. No circuit form vanishes on $Z$, unless terms cancel. The missing object is one $\nu_Z$-positive element of
the field of ratios. Candidates: (a) a difference $f_1-f_2$ of two ratios with equal residues, or (b) a form with a polynomial
factor $Q=Y_v+z_u$ (allowed by Lemma P, with effective graph "$H$ with $vu$ of weight $-1$"). The obvious choice for (b),
$H=D_s(G)-vu+e$, fails at the flat $V\setminus\{v\}$. At $r_0=1$, steps 1–2 also need $y_2$ to be a helper, which adds a second surviving term.

## 6. Scripts

| script | output | tag |
|---|---|---|
| `scripts/WALL_C2_anchor_induction.py` | `WALL_C2_anchor_induction.out`: base case, chain $6\le n\le12$ | [exact mod p] |
| `scripts/WALL_C2_factorization_check.py` | `WALL_C2_factorization_check.out`: (F1), (F2) | [exact mod p] |
