# Audit of Reciprocal Lift §4: relation (8) is a low-degree point on $C_D$

2026-12-21 · Claude Code · Front 4 · Full $P$ · audit of
[Wall-Reciprocal-Lift.md](Wall-Reciprocal-Lift.md) §§4–6, with two new finiteness statements [proof-review]

**Summary.**
- The construction of Theorem 4 holds up step by step (§1). The only outside dependency is
  [Nearby Poles Theorem 1](Wall-Nearby-Poles.md), which has not been audited.
- The missing relation (8) is equivalent to a point of degree $k$ on the square-witness curve
  $C_D$ of the norm polynomial $D$ of $s^2$ (§2, Proposition A). That is the curve of the
  [Ampleness](Wall-Offset-Ampleness.md) certificate, with the field of the point relaxed from
  solvable to "totally real of degree $<n$".
- Frey's theorem applies. For each fixed generator $s$, only finitely many constants $R(0)$
  satisfy (8), over all fields at once (§3, Proposition B). In odd degree $n\ge11$, each fixed
  helper $G$ serves only finitely many pairs $(K,s)$ (Proposition C).
- So the "Next positive target" of Reciprocal Lift §7 and PLAN-wall, read as a search over $R(0)$
  or over helpers at fixed $u$, samples a finite set. This is the same reason the 2026-12-20 point
  census was declined (IDEAS, LOG 2026-12-20). The only freedom left is the joint choice of
  generator and helper.
- This does not move the wall. It locates the open step of Theorem 4 at the existing PLAN §0.3
  break point and gives two unconditional finiteness statements weaker than the wall (§0.1).

## 0. Relevance gate

Uniform statement under test: "for every totally real input $K/F$ of degree $n\ge9$ with group
$\supseteq A_n$, some preparation of Theorem 4 satisfies (8)". With induction on $k<n$ and the
degree-eight rule, this would give $P$ real closed by `(MS-Sym/Q)`. The audit asks:
- (a) does Theorem 4 actually reduce acquisition to (8)?
- (b) is (8) a new or smaller condition, or an existing break point?

If (a) failed, the target would leave the wall map. If (b) turns out to be an existing break
point, the target merges with PLAN §0.3 and the proposed searches are scoped. No computation was
needed. The three scripts of the commit were rerun (SymPy 1.12, all checks passed); they test
identities, not this question.

## 1. Step-by-step verdict on Theorem 4

| Step | Verdict |
|---|---|
| Top matching: $DH$ monic of degree $2k$, so $R$ monic of degree $k$ is fixed in orders $2k-1,\dots,k+1$ with $R(0)$ free, and $G=R^2-DH$ has degree $\le k$ | checked |
| (7): $G(s^2)=R(s^2)^2$ in $K$ | checked |
| Norms: $N_{KJ_j/J_j}(s^2+t_j)=(-1)^nD(-t_j)=t_j^p\,(R(-t_j)/(t_j^ph(-t_j)))^2$, using $n-p$ even | checked |
| Odd $n$: (9) $\iff t_1(s^2+t_1)\in(JK)^{\times2}$ (take norms: $c^n\equiv t_1$, so $c\equiv t_1$) | checked |
| Real box: $D(a)\approx2\varepsilon L(a)V(a)<0$ at roots of $H$ (Hermite makes $(V^2-g)/H$ regular at double roots); $D=-\varepsilon^2g/H<0$ at the zero of $R$ near each root of $L$; root count $2r+p+2e=n$ | checked |
| Parities: $k$ odd; $r=(n-9)/2$ (odd $n$) or $(n-6)/2$ (even $n$), so $r\ge0$ for $n\ge9$ | checked |
| Real parameters, then $F$-points in the open box (slot map is an isomorphism; $F$ dense) | checked |
| Geometric group $S_k$ via a transposition in the inertia over the discriminant of $G$, and unramifiedness of the $(u,R(0))$ cover there | plausible; the unramifiedness was not re-derived |
| Group stays $S_k$ over $N$ outside a thin set (apply Hilbert irreducibility to $S_k\times\mathrm{Gal}(N/F)$); thin sets contain no box | checked |
| $\mathbb F_2$ lemma: (7) gives $\sum e_j=0$; (8) and a transposition give $e_i=e_o$; transitivity and $k$ odd give $e_j=0$ for all $j$ | checked |
| (8) $\Rightarrow$ (9) when the group contains $A_n$ (no quadratic subextension of $BK/B$, then descent to $J$) | checked |
| Endpoint: $B\subseteq\mathbb R$; $c_j>0$ at the real embedding; $[BK:B]=n$ because $B\cap N=F$; the forms $T^2+t_j$ and $T^2+1$ are distinct monic definite and number $k+1\ge n-3$ | checked; relies on Nearby Poles Thm 1 [proof-review] |

Two scope notes for the claims table:
- "Unconditional for $k\le8$" covers $n\in\{9,10,11\}$ ($k=5,7,7$).
- In even degree the norm identity puts no condition on the scalar $c_1$ in (9), because $c^n$
  is a square for even $n$. This matters in Proposition C.

## 2. Relation (8) is a point of degree $k$ on $C_D$ [proof-review]

Let $y=s^2$, $D$ its minimal polynomial over $F$, and
$C_D=\{[v]\in\mathbb P(F[Z]/D):v^2\in\langle1,Z\rangle\}$ the square-witness curve of
[Ampleness §3](Wall-Offset-Ampleness.md):
- a smooth intersection of $n-2$ quadrics in $\mathbb P^{n-1}$;
- genus $1+(n-4)2^{n-3}$;
- the shift map $[v]\mapsto t$, where $v^2=\beta(Z+t)$, has degree $2^{n-1}$.

**Proposition A.** Assume the group of $K/F$ contains $A_n$, and let $J=F(t_1)$ have degree $k$.
1. For a preparation of Theorem 4, (8) holds iff (9) holds, iff $C_D$ has a $J$-point over the
   shift $t_1$. The residue field of that point is then $J$, so it is a closed point of degree
   exactly $k$.
2. Conversely, let $P_1\in C_D$ be a point of degree $k$ whose shift $t_1$ generates $J$, with
   positive conjugates different from $1$, and suppose $y+1\in K^{\times2}$. Then, with
   $a=N_{J/F}(c)^{-1}$ and $R(y)=N_{JK/K}(v)$, one gets
   $a\prod_j(y+t_j)=R(y)^2$. So (7) holds, all $k$ witnesses exist, and Nearby Poles applies
   once the $t_j$ are drawn. Equation (10) and the fixed $H$ are not needed.

*Proof.*
- Part 1: (9) says $v^2=c(y+t_1)$ with $v\in JK$ and $c\in J^\times$, which is the definition of
  a $J$-point of $C_D$ in the fibre over $t_1$. The equivalence of (8) and (9) is the last two
  rows of the table. Since $t_1$ is a function on $C_D$ defined over $F$ and generates $J$, the
  residue field is $J$.
- Part 2: take the norm from $JK$ to $K$ of $v^2=c(y+t_1)$. $\square$

**Comparison with the certificate count.** The data of Theorem 4 are points of $C_D$ at shifts
$0$ ($y=s^2$), $1$ (the first form) and the $k$ conjugates of $t_1$, for $k+2$ in all. This is
the all-real count "$D-2$" of [Nearby Poles §4](Wall-Nearby-Poles.md), with two differences:
- the shift field is any totally real field of degree $k<n$ that is drawable by induction, where
  §4 asked for a solvable one;
- the generator $y$ is free in $K$, as in Moving Line.

So the open step of Theorem 4 is the PLAN §0.3 target, "an exceptional shift on $C_{D(y)}$
without first solving $f$", with this wider field class. It is **not** a strictly smaller break
point. The degree of the required point drops from $3n-10$ to $k$, but §3 shows that degree is
already inside the finite range.

## 3. Finiteness [proof-review]

Tools:
- Lazarsfeld: a smooth complete intersection of quadrics $Q_1\cap\dots\cap Q_{r}$ in
  $\mathbb P^{r+1}$ has geometric gonality $\ge2^{r-1}$.
- Frey: if a curve over a number field $F$ has infinitely many points of degree $\le d$, then
  $\mathrm{gon}_F\le2d$.

**Proposition B (fixed generator).** Let $F$ be a number field and $n\ge7$. For each generator
$y$, $C_{D(y)}$ has only finitely many points of degree $\le n-3$ over $F$, of any field type.
Hence for each fixed $u$ in Theorem 4, at most finitely many $R(0)\in F$ satisfy (8).

*Proof.*
- $\mathrm{gon}\ge2^{n-3}>2(n-3)$ for $n\ge7$, and Frey applies.
- Changing $R(0)$ by $\delta$ changes $G$ by $2\delta R+\delta^2$. Distinct values of $\delta$
  give distinct $G$, and only finitely many of them give the same root set, since $R$ is monic
  of degree $k$.
- So each of the finitely many points is reached by finitely many $R(0)$. $\square$

Consequences:
- The success set $\Sigma\subset F^{n+1}$ of (8) meets each $R(0)$-line in a finite set.
- It is thin, being the image of the rational points of a finite cover of degree $>1$ with no
  rational section (Theorem 5).
- This gives Theorem 5's density of failures on every line, unconditionally.
- A search that factors $P_*(U^2)$ over many $R(0)$ at a fixed $u$ (§6) samples a fixed,
  ineffective finite set. This is the drift case of AGENTS §5.5.

**Proposition C (fixed helper, odd $n\ge11$).** Put $\Phi(Z)=Z(Z+1)\prod_j(Z+t_j)$, of degree
$N=k+2$, over $F$.
- A triple $(K,s,\text{witnesses})$ satisfying (9) in odd degree is a $K$-point of the twist
  $C_{\Phi,\theta}$, $\theta=(1,1,\tau)$, of the square-witness curve of $\Phi$. The twist is
  fixed by $c_1\equiv t_1$ (§1).
- Its parameter $y$ generates $K$, so the point has degree $n$.
- Geometric gonality is $\ge2^{k-1}$, and $2n<2^{n-5}$ for $n\ge11$.
- So each helper $G$ serves only finitely many pairs $(K,s)$.

In even degree the scalar class of $c_1$ is free. The statement then holds for each fixed pair
of helper and scalar class only. For $n=9$ the inequality fails, and nothing is claimed.

## 4. What is left, and what not to do

- Both one-sided searches are finite and ineffective: fixed $u$ with $R(0)$ varying, and fixed
  $G$ with the input varying. A positive construction must move the generator and the helper
  together. It needs, for each $K$, an $F$-point of the relative symmetric power
  $\mathrm{Sym}^k_U(\mathcal C)$ over the $n$-dimensional rational space $U$ of generators
  $s=(u-u^{-1})/2$. That variety has dimension $n+k$. Its fibres
  $\mathrm{Sym}^k C_{D(y)}$, with $k$ below the gonality, embed in Jacobians, so the fibres have
  no rational curves. Any rational family of successes must move $y$.
- Unconditional status of that question: open. I could not decide whether such a family exists.
  Its geometric type (Kodaira dimension of the total space) was not computed. Claims about it
  under Bombieri–Lang would be conditional and should not be logged as results (PLAN §0.1).
- Do not schedule "vary $R(0)$ at fixed $u$" or a census of §6 factorizations. These are
  covered by Proposition B and the 2026-12-20 decline.
- Not audited here: §§1–3 of Reciprocal Lift (the smooth (RD$_f$) exclusion), the proof of
  Theorem 5, and Nearby Poles Theorem 1. The audit items in IDEAS for those sections remain open.
