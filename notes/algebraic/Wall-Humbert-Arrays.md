# Centered MOG$_3$ through the split Jacobian: Humbert curves, square arrays, and where the height argument stops

2026-12-30 · Claude Code (Opus 5.5) · Front 4 (offset line), Arena B family node · [proof-review], [exact], [cited], [conditional] as marked

**Short answer.**
1. In the centered shape (forms $X^2+T_j$) the curve of three forms is the **Humbert curve** of the five points
   $\{0,\infty,-T_1,-T_2,-T_3\}\subset\mathbb P^1_y$, $y=X^2$. Its five elliptic quotients are the double covers of $\mathbb P^1_y$
   branched at four of the five points. A slot is a point $\Theta$ of the genus-2 curve $C_{123}:v^2=\prod(s^2+T_j)$ whose image
   in either elliptic quotient of $C_{123}$ is divisible by 2 (Lemma H). This is standard (Humbert curves; 2-descent), and
   it is a framing, not a result.
2. **Lemma A** [proof-review]: in this shape the non-isotriviality hypothesis of (MOG$_3$) is automatic over a rational
   base (and over gonality $\le3$ when $T_1$ is a square up to constants). Every nonconstant family of arrays over such a base has forms that are not constant up to Möbius.
3. **Prior work settles the "first open instance" of the MOG$_3$ search.** Parametric $4\times4$ arrays $a_j+b_i=\square$ over
   $\mathbb Q$ are classical (Jean Lagrange, quoted in Guy, *Unsolved Problems*, D14) and recent (Choudhry 2025, arXiv
   [2508.07806](https://arxiv.org/abs/2508.07806), Thms 3–4). With Lemma A they give eight honest slots over $\mathbb P^1$ with
   forms that are not Möbius-constant. So any valid $F$ has $F(8)\le1$ [cited; the two printed instances checked exact]. The
   first open case is now $4\times5$, which is open over $\mathbb Q$ too (Choudhry poses $(5,4)$ as open).
4. **Height attempt.** The five elliptic curves give the bound $n\le 8\,c^{1+r}$ with $r=\sum_p\operatorname{rk}E_{(p)}(K)$
   (uniform Mordell–Lang, Gao–Ge–Kühne). Over $K=k(\mu)$ the rank is bounded by the degrees of the $T_j$ (Shioda–Tate), so
   this gives a bound in terms of the forms only. This is no stronger than Caporaso's $N(g,q,s)$ of Moving Gonality §4.3.
   **Break:** a rank-free count. It is the function-field uniform boundedness problem for one explicit 2-parameter family.
   Under the geometric Lang conjecture it holds at gonality one ([conditional], §5). That is not enough for the wall,
   which needs gonality growing with $n$.
5. The canonical-class heuristic for the array variety fails already for $3\times N$ (§4). So "general type" cannot be the
   reason that $4\times N$ stops.

Status of (MOG$_3$), (MOG$_3^s$) and the wall: **unchanged**. No missing root acquired.

---

## 0. Relevance gate

**Uniform statement.** (MOG$_3^s$) of [Moving Gonality](Wall-Moving-Gonality.md) §4.3 in the centered shape (Elliptic Shifts,
forms $X^2+T_j$), which is the (F-mix) case of [Offset Families](Wall-Offset-Families.md) §4. A proof settles the family node
for bounded-gonality families (Moving Gonality §4.2). A counterexample at gonality one ($4\times N$ arrays over
$\overline{\mathbb Q}(\mu)$ for all $N$) shows that the node is arithmetic.

**Mechanism (named before work).** Use the explicit splitting $\operatorname{Jac}\Gamma_T\sim\prod_{p}E_{(p)}$ (Moving Gonality
§5 Next (b)). Push each slot to the five elliptic surfaces and look for either a forced relation or a height bound that does
not involve the number of singular fibres.

**Falsifiable test.** If the five images of a slot satisfy a relation that bounds $n$ uniformly, write the proof. If the only
available bound depends on Mordell–Weil ranks, record that exactly, and check whether ranks are forced to be bounded.

**Prior work read.** Moving Gonality §§4–5; MOG$_3$ Search (the transposition, $F(6)\le1$, $4\times4$ "first open"); Offset
Families §4; Helper E0 and its audit (two constant forms; a different shape). The literature on sumsets of squares (Guy D14,
Choudhry 2025) was checked because the transposed problem is exactly that classical problem. Repo hits for "Humbert" (Humbert-class
search, Humbert cones in PLAN-wall) concern other curves.

## 1. Lemma H: the Humbert picture [proof-review; standard]

Let $K$ be a field of characteristic $0$ and $T_1,T_2,T_3\in K^\times$ distinct. Put
$$\Gamma_T:\ w_j^2=s^2+T_j\ (j\le3)\qquad\subset\mathbb P^4_{[s:w_1:w_2:w_3:z]}\ (\text{homogenise } T_j\mapsto T_jz^2).$$
This is a complete intersection of three diagonal quadrics, i.e. a **Humbert curve** of genus 5. The group $(\mathbb Z/2)^4$ of
sign changes acts with quotient $\mathbb P^1_y$, $y=s^2$, and the branch locus is $B=\{0,\infty,-T_1,-T_2,-T_3\}$.

- **(H1) Five elliptic quotients.** The nontrivial characters of $(\mathbb Z/2)^4$ correspond to the even subsets of $B$. The ten
  2-subsets give conics and the five 4-subsets give the genus-one curves $E_{(p)}$, the double covers of $\mathbb P^1_y$ branched at
  $B\setminus\{p\}$. Since $5\cdot1=5=g$, $\operatorname{Jac}\Gamma_T\sim\prod_{p\in B}E_{(p)}$ over $K$, since the group acts over $K$. In
  coordinates: $E_{(0)}=E':v^2=\prod(y+T_j)$ and $E_{(\infty)}=E'':u^2=y\prod(y+T_j)$. $E_{(-T_l)}$ is isogenous to
  $v^2=(s^2+T_j)(s^2+T_k)$.
- **(H2) The genus-2 layer.** $C_{123}:v^2=\prod(s^2+T_j)$ is $\Gamma_T/H$ with $H$ the order-4 group of $w$-sign changes that
  fix $w_1w_2w_3$ ($v=w_1w_2w_3$), and $\operatorname{Jac}C_{123}\sim E'\times E''$ through $\pi':(s,v)\mapsto(s^2,v)$ and $\pi'':(s,v)\mapsto(s^2,sv)$.
- **(H3) Slots by descent.** For $\Theta=(s,v)\in C_{123}(K)$ with $sv\ne0$:
  $$s\text{ is a slot}\iff\pi'(\Theta)\in2E'(K)\iff\pi''(\Theta)\in2E''(K).$$
  *Proof.* $E'$ has full rational 2-torsion with roots $-T_j$. By the classical 2-descent, $Q\in2E'(K)$ iff all $x(Q)+T_j$ are
  squares, and $x(\pi'\Theta)=s^2$. On the quartic model of $E''$ with base point $O=(0,0)$, $(y+T_j)/y$ has divisor
  $2\big((-T_j,0)-O\big)$, so $Q\mapsto\big((y+T_j)/y\big)_j\in(K^\times/K^{\times2})^3$ is the 2-descent map, which has kernel
  $2E''(K)$. Since $y=s^2$, both conditions say that every $s^2+T_j$ is a square. $\square$
- **(H4) One elliptic curve suffices.** Equivalently $\Gamma_T$ is the double cover of $E'$ (in the $R$-coordinate, $2R=\pi'\Theta$)
  given by $w^2=N(x(R))$, where $N$ is the numerator of $x\circ[2]$. So slots are the $R\in E'(K)$ with $x(2R)\in K^{\times2}$,
  modulo $E'[2]$ and sign. Riemann–Hurwitz: $2\cdot0+8=8=2g-2$, so $g=5$.

Check [2] of `scripts/WALL_humbert_arrays.py` tests (H3) on random and planted rational data (no mismatch). It is the same
curve as the "$E'$ with square $Z$" of Moving Gonality §4.3. The new content is (H3)–(H4): the square condition is a 2-divisibility.

## 2. Lemma A: non-isotriviality is automatic [proof-review]

**Lemma A.** Let $C$ be a smooth projective curve and let $(T_j)_{j\le3}$, $(Z_i)_{i\le N}$ in $k(C)$, $N\ge1$, form a $4\times N$
array, i.e. every $Z_i$ and $Z_i+T_j$ is a nonzero square and the $Z_i$ are distinct. Suppose the forms $X^2+T_j$ are constant
up to one Möbius map, and either $\operatorname{gon}C=1$, or $\operatorname{gon}C\le3$ and $T_1\in k^\times k(C)^{\times2}$. Then the
whole array is constant up to a common scaling $\lambda^2$.

*Proof.* For centered forms, Möbius-constancy means that $T_2/T_1$ and $T_3/T_1$ are constant (MOG$_3$ Search §1). Write
$T_j=\lambda^2T_j^0$ with constant $T^0$ and $\lambda^2=T_1/T_1^0$. Each slot gives the point $[s_i:w_{i1}:w_{i2}:w_{i3}:\lambda]$ of the
constant Humbert curve $\Gamma_{T^0}$, defined over $C'$ with $k(C')=k(C,\lambda)$. Moving Gonality (D3) gives
$\operatorname{gon}\Gamma_{T^0}\ge2^{J-1}=4$, and gonality does not rise along nonconstant maps. Under either hypothesis
$\operatorname{gon}C'\le3$: either $\lambda\in k(C)$, or $C=\mathbb P^1$ and $C'$ is a conic or hyperelliptic. So each map
$C'\to\Gamma_{T^0}$ is constant, and $Z_i=\lambda^2Z_i^0$ with constant $Z_i^0$. $\square$

*Scope.* At gonality 2 or 3 with $T_1$ not a square up to constants the argument fails. $\lambda\mapsto-\lambda$ acts as
$z\mapsto-z$, so the maps factor through $C\to\Gamma_{T^0}/\langle z\mapsto-z\rangle$. This quotient has genus one (eight fixed points
at $z=0$, $8=2\cdot5-2-4(g'-1)$), and it receives nonconstant maps from curves of gonality 2.

So at gonality one, (MOG$_3$) in the centered shape is the statement that **$P(A_{4,N})$ contains no rational curve with
distinct entries for large $N$**, where $A_{m,n}$ is the array variety of §4. No separate isotriviality test is
needed.

## 3. Prior work: $4\times4$ arrays exist parametrically

The transposed problem of MOG$_3$ Search §1 is the classical problem of two sets $A,B$ with every $a+b$ a square (Guy,
*Unsolved Problems in Number Theory*, 3rd ed., D14). Choudhry (2025, arXiv 2508.07806) records:
- $m=2,3$ with $n$ arbitrary (Guy D14). This is our $3\times\infty$ from Mordell–Weil;
- a parametric $4\times4$ solution of Jean Lagrange (quoted in Guy);
- new parametric $3\times3$, $5\times3$ (seven parameters) and $4\times4$ families (Theorems 1–4), built from Euler's semi-magic
  $3\times3$ squares;
- $(5,4)$ and $5\times5$ posed as **open** over $\mathbb Q$.

**Consequence** [cited + exact instances]. A polynomial family over $\mathbb Q$ that is not constant up to scaling restricts
to a line $\mathbb P^1_\mu$ on which it is not constant up to scaling. By Lemma A its forms are not Möbius-constant. Choudhry's
families are not constant up to scaling: the Theorem 3 and Theorem 4 instances below have different invariants, and each
theorem is stated as a multi-parameter polynomial family. This was not re-derived here because the formulas were not
transcribed. So $4\times4$ arrays exist over $\overline{\mathbb Q}(\mu)$, there are **eight honest slots** at gonality one, and any valid $F$
has $F(8)\le1$. The search note's "first open instance" ($4\times4$ over $\overline{\mathbb Q}(\mu)$) is settled positively by prior work.

Check [1] [exact]: Choudhry's printed instances
$A=\{44782864, 340218025, 1738222864, 2777290000\}$, $B=\{0, 25777136, 1222007600, 1719217136\}$ (Thm 3) and
$A=\{14400, 266256, 435600, 12110400\}$, $B=\{0, 104625, 223744, 12096000\}$ (Thm 4). All 16 sums are squares, and the $A$ entries are
squares. In our coordinates $\{0,T_j\}=B$ and $Z_i=A$. The invariants are $T_2/T_1=6943225/146461$, $T_3/T_1=2192879/32879$ and
$223744/104625$, $3584/31$.

**Next open instance:** $4\times5$ (ten slots) over $\overline{\mathbb Q}(\mu)$. Over $\mathbb Q$ even single $5\times4$ arrays are not
known to come in families, by Choudhry's remark. This is evidence, not proof, that $N$ stops at 4 in rational families.

## 4. The array variety, and why "general type" is not the reason

$A_{m,n}\subset\mathbb P^{mn-1}$, with coordinates $x_{ij}$, is cut out by the $(m-1)(n-1)$ quadrics
$x_{ij}^2-x_{i1}^2-x_{1j}^2+x_{11}^2$. It has dimension $m+n-2$, and as a complete intersection $\omega=\mathcal O(mn-2m-2n+2)$
(check [3]). For $4\times N$ this is $\mathcal O(2N-6)$, ample for $N\ge4$. One might guess that this "explains" why
rational curves stop. **It does not:** $A_{3,N}$ has $\omega=\mathcal O(N-4)$, ample for $N\ge5$, and yet it carries rational
curves for every $N$ (the Mordell–Weil multiples of Theorem N2). These come from the fibration over the $a$-side, whose fibre
is the genus-one curve of three shifts. $A_{m,n}$ is singular along coordinate hyperplanes, so the adjunction count is not the
canonical class of a resolution anyway. **Structural difference:** over the $a$-side the fibre of $A_{3,N}$ is $E^N$, and the
fibre of $A_{4,N}$ is $\Gamma_T^N$ with $g(\Gamma_T)=5$. A proof that $4\times N$ stops must use that the fibre has no group law,
i.e. Mordell–Lang-type input, not adjunction.

## 5. Height attempt through the five elliptic curves, and the break

Let $K=k(C)$, with the family non-isotrivial (automatic by Lemma A), and $\Gamma=\Gamma_T$.

1. *Embedding.* Fix a base point. The Abel–Jacobi map composed with the isogeny of (H1) embeds $\Gamma(K)$, up to the finite kernel,
   into $\bigoplus_pE_{(p)}(K)$, a group of rank $r=\sum_p\operatorname{rk}E_{(p)}(K)$. Over $K$ the $E_{(p)}$ are non-isotrivial
   or constant. Constant ones contribute a finitely generated $\operatorname{Hom}(\operatorname{Jac}C,E)$ part.
2. *Uniform Mordell–Lang* (Gao–Ge–Kühne, arXiv 2105.15085, Thm 1.1: any algebraically closed field of characteristic 0,
   $X\subset A$, finite-rank $\Gamma$, at most $c(\dim A,\deg X)^{1+\operatorname{rk}\Gamma}$ cosets) [cited, statement read]. The curve
   $\Gamma_T$ has fixed degree in $\operatorname{Jac}$ (genus 5, fixed polarisation), so $|\Gamma_T(K)|\le c_5^{1+r}$ and
   $n\le|\Gamma_T(K)|/8\cdot2\le c_5^{1+r}$ slots.
3. *Ranks.* For $C=\mathbb P^1$ and $E_{(p)}$ non-isotrivial, Shioda–Tate gives $\operatorname{rk}E_{(p)}(K)\le\rho-2\le10\chi-2$. The
   Euler characteristic $\chi$ of the elliptic surface is at most about $\deg\Delta_{(p)}/12$, and $\Delta_{(p)}$ is a product of
   differences of points of $B$. So $r=O(\max_j\deg T_j)$ and $n\le c^{O(\deg T)}$. **This bounds slots by the height of the
   forms.** Combined with $s\le O(\deg T)$ it is the same kind of statement as Caporaso's $N(5,q,s)$ in Moving Gonality §4.3, and no
   stronger.
4. *Is the rank forced to be small?* No. The forms enter only through $B$, and the Mordell–Weil rank of a double cover of
   $\mathbb P^1_y$ branched at four moving points is unbounded over $k(\mu)$ as the degrees grow. The slots also do not have to be
   independent: in a $4\times4$ array the eight slots give at most eight classes in a group whose rank is not controlled by them.
   No relation among the five images $\varphi_p(P)$ is forced beyond $P\in\Gamma$. The character decomposition is a direct sum,
   so the trivial character carries nothing.

**Break point (rank-free count).** Is $|\Gamma_T(k(C))|$ bounded in terms of $\operatorname{gon}C$ alone, for non-isotrivial Humbert
curves $\Gamma_T$, $T:C\to M_{0,5}$? By Lemma A and §3 this is (MOG$_3^s$) in the centered shape, with the new information that
$N\ge4$ ($4\times4$) is attained at gonality one. **This is not a smaller break point.** It is (MOG$_3^s$) for the
explicit universal family over $M_{0,5}$. What the session adds is the descent form (H3)–(H4), the automatic non-isotriviality,
the location of the first open instance ($4\times5$), and the evidence that rank-dependent tools cannot close it.

**Conditional route** [conditional: geometric Lang conjecture]. The universal Humbert family $\mathcal X\to M_{0,5}$ has moduli
map finite onto its image in $M_5$, so by the Caporaso–Harris–Mazur correlation theorem a fibred power $\mathcal X^N_{M_{0,5}}$
dominates a variety of general type. Under the geometric Lang conjecture (rational curves on a variety of general type lie in a
proper closed subset), noetherian induction over the exceptional loci, as in CHM and Abramovich–Voloch, should give a bound on $N$
for **rational** bases. That is (MOG$_3^s$) at gonality one. This has not been checked against the sources, which must be done
before citing it. It does not help the wall. The helper application needs $F(n)>(n-5)\operatorname{gon}\Gamma$, so gonality grows
with $n$, and Lang's conjecture does not exclude curves of higher genus. So even conditionally the family node needs input beyond
uniform boundedness at fixed gonality.

## 6. What this changes

- **Settled (evidence):** the $4\times4$ case over $\overline{\mathbb Q}(\mu)$, positively, by prior work (Lagrange; Choudhry 2025). This corrects
  the "first open instance" in [MOG$_3$ Search](Wall-MOG3-Search.md) §4, which is frozen and not edited. $F(8)\le1$.
- **New, small:** Lemma A (non-isotriviality automatic over rational bases in the centered shape); (H3)–(H4) (slot = 2-divisibility on
  $E'$ or $E''$); the adjunction heuristic refuted at $m=3$.
- **Recorded:** uniform Mordell–Lang plus Shioda–Tate give a bound in terms of $\deg T$ only. The break is rank-free uniformity,
  which is (MOG$_3^s$) itself.
- **Direction review (AGENTS §3.1).** Since the Moving Gonality session the centered MOG$_3$ node has been searched
  (MOG$_3$ Search), placed (Offset Families) and now framed (this note) without a smaller break. By the reformulation stop, do not
  open another session on centered MOG$_3$ by restating it. The decisive next items are (i) a $4\times5$ array over
  $\overline{\mathbb Q}(\mu)$ or a proof that none exists, as a counterexample search with a stated scope, starting from Choudhry's
  multi-parameter $4\times4$ families (impose a fifth $Z$ on a line in the parameter space; a time-boxed exact search), or (ii) a
  route around the family node (PLAN-wall alternative (BP) of RU Families).

## 7. Checks

`scripts/WALL_humbert_arrays.py` → `scripts/WALL_humbert_arrays.out`:
- [1] [exact] Choudhry's two printed $4\times4$ instances: all 16 sums square, $A$ squares, invariants listed;
- [2] [exact on samples] (H3) on 20,000 random rational triples (no mismatch) and 2,000 planted slots (all pass the $E''$ test);
- [3] the canonical degrees of $A_{m,n}$.

Not checked: Choudhry's parametric formulas (not transcribed), the CHM/Abramovich–Voloch step of §5, and Shioda–Tate constants
(standard). Lemmas H and A are [proof-review].

## References

- A. Choudhry, *Two sets of integers such that all elements of the sumset of the two sets are perfect squares*, arXiv:2508.07806 (2025).
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer 2004, problem D14.
- Z. Gao, T. Ge, L. Kühne, *The uniform Mordell–Lang conjecture*, arXiv:2105.15085.
- L. Caporaso, J. Harris, B. Mazur, *Uniformity of rational points*, JAMS 10 (1997); D. Abramovich, J. F. Voloch, *Lang's conjectures, fibered powers, and uniformity*, New York J. Math. 2 (1996) (to be checked before use).
- A. Carocca, V. González-Aguilera, R. Hidalgo, R. Rodríguez, *Generalized Humbert curves*, Israel J. Math. 164 (2008) (the $(\mathbb Z/2)^n$ picture).
