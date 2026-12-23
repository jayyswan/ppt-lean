# Can Mordell–Weil groups put many honest forms at one moving generator? Not in row-separated families: the forms cannot move

2026-12-23 · Claude Code (subagent: rank growth) · Front 4 · [proof-review]

Square-certificate program, Arena B (`PLAN-wall.md` §4, `Wall-Review-2026-12-22.md` §6). Full $P$. Notation of
`Wall-Odd-Towers-General.md`: $B\subseteq P$ a real shift field, $K=B(s)$, $[K:B]=n$, forms
$Q=(X-p)^2+r$ with $p,r\in B$, $r>0$; *honest* at $s$ if $Q(s)\in K^{\times2}$, *projectively honest* if
$Q(s)\in B^{>0}K^{\times2}$. New proofs are [proof-review]. Check script `scripts/WALL_rankgrowth_checks.py`
(output `.out`), [exact] step checks only, a few seconds. No missing root is acquired; the wall status is unchanged.

**Short answer.**
- **Theorem RS [proof-review].** Take a family whose generator is a fixed function of a point of a Weil restriction
  $R_{K/B}(A_0)$, so the $i$-th conjugate slot depends only on the $i$-th conjugate point ("row-separated"), with $A_0$ an
  abelian variety, a rationally connected variety, or a product of the two. Let its forms be *arbitrary* rational functions
  of the point, with witnesses that are functions on the parameter space ("witnessed"). For $n\ge10$, **every**
  non-degenerate honest or projectively honest form of the family is constant, and at most **two** are pairwise coprime.
  This also holds after any Möbius change of the generator over the function field, and on isogenous covers of the
  trace-zero part ($n\ge11$). Elliptic Shifts attains two, so the bound is sharp.
- **Corollary MW [proof-review].** Let $E/B$ be an elliptic curve over a number field, $n\ge11$, and let the Galois group
  contain $A_n$. Suppose $E(K)$ is not inside the division hull of $E(B)$. If the forms depend algebraically on
  $U\in E(K)$ and are projectively honest at $s=h(U)$ for every $U$ in a finite-index coset of $E(K)$, then at most two
  forms are pairwise distinct. The rank and the root number play no role. The proof uses a published theorem on ramified
  covers of abelian varieties (Corvaja–Demeio–Javanpeykar–Lombardo–Zannier, CDJLZ) to produce witnesses.
- **Prop. P [proof-review].** A rational map $\phi$ of degree $d\ge2$ transports $m$ forms at $s$ to at most
  $2+(m-2)/d$ forms at $\phi(s)$, so never more than $\max(m,1)$. Isogenies, $[m]$, torsion translations and 2-descent either
  stay inside one family (Theorem RS) or act on the $s$-line by such a $\phi$.
- **Pre-registered failure occurred (§0).** No positive mechanism. The exact break point (§6) is the family whose slots
  are coupled through symmetric functions of the point, not by a Möbius map. This is Offset Gonality for **moving**
  configurations, the open question already named in `Wall-Helper-Gonality.md` §6.

---

## 0. Relevance gate

- *Uniform statement.* "Mordell–Weil groups, or more generally families parametrized by $K$-points of a fixed variety,
  produce at one moving generator a number of honest forms that grows with $n$ (ideally $n-3$)." Arena B needs $n-3$
  forms at one generator (`Wall-Nearby-Poles.md` Thm 1). Lemma F (`Wall-Odd-Towers-General.md` §4) prices a **fixed** set of
  $m$ shifts at genus $1+2^{m-1}(m-2)$. It is open whether shifts that **move with the point** can do better: this is lead
  (a) in `ledger/IDEAS.md` (rank growth for $E_t$) and the "families at $r_0\le2$" lead (RU).
- *Mechanisms tested.* (M1) propagation by isogenies, $[m]$, torsion translation and 2-descent; (M2) one abelian variety
  whose $K$-points carry generators together with moving forms, plus parity for the points; (M3) infinite bases.
- *Outcomes.* A family with $\ge3$ forms would reopen the density route with a growth mechanism. A theorem that forms
  cannot move would reduce every such family to fixed forms, which Lemma F and Faltings bound by two, and would decide (M1)
  and (M2) in their natural scope.
- *Pre-registered failure.* "Letting the forms move along an abelian parameter variety does not lower the general-type
  obstruction: the forms are forced constant." This is what happened, with the scope stated in §6.
- *Computation.* Proof-step checks only (AGENTS §5.2). Time box one hour; a few seconds used.

## 1. Setting

Work over an algebraically closed field $k$ of characteristic 0 (in applications $k=\bar B$).

**Class $\mathcal A$.** Smooth projective varieties $A=A'\times R$ with $A'$ abelian and $R$ rationally connected (either may
be a point). For every algebraically closed $\mathbb K\supseteq k$:
- (P1) every rational map $A_{\mathbb K}\dashrightarrow C$ to a curve of genus $\ge2$ is constant;
- (P2) $A_{\mathbb K}$ dominates no surface of general type;
- (P3) connected finite étale covers of $A$ are in $\mathcal A$, and so are products.

*Proof.* For abelian $A'$: if $A'\dashrightarrow Y$ is dominant with $H^0(mK_Y)\ne0$, the pulled-back tensor is translation
invariant. So the kernel of $df$ is a constant subspace, and $f$ factors through a quotient abelian variety of dimension
$\dim Y$, whence $\kappa(Y)\le0$ (Ueno's argument). For $R$: curves of genus $\ge1$ and surfaces of general type are not
uniruled, so the rational curves through general points map to points. For (P3): $R$ is simply connected, and étale covers
of abelian varieties are abelian (Serre–Lang). $\square$

**Families.** A *witnessed row-separated family of length $n$* consists of:
- an irreducible variety $W$ with a dominant map $\pi=(\pi_1,\dots,\pi_n):W\dashrightarrow A_1\times\dots\times A_n$, $A_i\in\mathcal A$;
- slots $s_i=h_i\circ\pi_i$ with $h_i\in k(A_i)$ nonconstant, pairwise distinct in $k(W)$;
- binary quadratic forms $Q_j$ ($1\le j\le m$) with coefficients in $k(W)$ and nonzero discriminant;
- $c_j\in k(W)^\times$ and $w_{j,i}\in k(W)$ with $w_{j,i}^2=c_jQ_j(s_i)$ for all $i$. Honest means $c_j=1$.

Two shapes occur:
- **(S1)** $W=\prod A_i$ and $\pi=\mathrm{id}$.
- **(S2)** All $A_i=A_0$ are abelian, $W$ is an abelian variety, and $\pi$ is an isogeny followed by a translation onto a
  translate of $A_0^n$ or of $R^1=\ker(\Sigma:A_0^n\to A_0)$.

*Where families come from.* Let $A_0$ be over $B$ and $h\in K(A_0)$. Then $V=R_{K/B}(A_0)$ has $V(B)=A_0(K)$ and
$V_{\bar B}=A_0^n$. The generator $s(U)=h(U)$ has conjugates $s_i=h^{\sigma_i}(P_i)$, which is shape (S1). Forms $p_j,r_j\in B(V)$
are arbitrary functions of **all** conjugates of $U$. Elliptic Shifts ($A_0=E$, $h=w_0$, witnesses $w_e$) and Odd Towers
Prop. E (witnesses $\beta,\gamma$ on $E_t$) are witnessed families of this kind.

## 2. Theorem RS: forms cannot ride on a row-separated family [proof-review]

**Theorem RS.** Let $n\ge10$ in shape (S1), or $n\ge9$ if every $A_i$ is rationally connected. Let $n\ge11$ in shape (S2).
- (a) Every form $Q_j$ of a witnessed row-separated family has constant coefficients.
- (b) No three of the $Q_j$ are pairwise coprime.
- (c) Both hold for slots $s_i=\mu(h_i\circ\pi_i)$ with one $\mu\in\mathrm{PGL}_2(k(W))$, applied to the transformed forms
  $Q_j'=(cX+d)^2Q_j(\mu X)$.
- (d) *Relative form.* Let $W=A^\flat\times\prod A_i$ with slots $s_i=\Phi_i(a,P_i)$, $A^\flat$ arbitrary, and $n\ge10$. Then the
  forms depend only on $a\in A^\flat$. If three are pairwise coprime, no slot depends on its row variable.

Sharpness: Elliptic Shifts is shape (S1) with $m=2$. On $y^2=X(X+1)(X+b)$ one has $w_e^2=x([2]U)-e$, so $s=w_0$ carries
$X^2+1$ and $X^2+b$ (check [1]).

*Proof.* **Step 1 (freeze all but one or two conjugates).** In (S1) fix an index $\kappa$ and put
$F=k(\prod_{i\ne\kappa}A_i)$, $I=[n]\setminus\{\kappa\}$, $D=n-1$. In (S2) fix $\kappa\ne\lambda$, let $\psi:W\to A_0^{n-2}$ be $\pi$
followed by the projection to the coordinates $I=[n]\setminus\{\kappa,\lambda\}$, put $D=n-2$, and let $F$ be the function field
of the image ($R^1$ projects onto any $n-1$ coordinates, so $\psi$ is onto). Let $\Phi$ be a component of the generic fibre
over $\mathbb K=\bar F$. In (S1) $\Phi=A_{\kappa,\mathbb K}$. In (S2) $\Phi$ is a translate of $(\ker\psi)^\circ_{\mathbb K}$. Both are in
$\mathcal A$.

On $\Phi$ the slots $s_i$, $i\in I$, are distinct constants in $\mathbb K$. The vector $[w_{j,i}]_{i\in I}$ (not all zero, since
$D\ge3$) is a rational map $\Phi\dashrightarrow X_2(I)\subset\mathbb P^{D-1}$, the form surface on these $D$ slots
(`Wall-Offset-Gonality.md` §1). Let $Z$ be its image.
- $\dim Z=2$ is impossible: $X_2(I)$ has ample canonical class for $D\ge7$ (`Wall-Offset-Certificate.md` Prop. 3.1), against (P2).
- $\dim Z=1$: the normalization of $Z$ has genus $\le1$ by (P1), and genus $0$ if $\Phi$ is rationally connected. Offset
  Gonality (1) with $b=2$ gives $g-1\ge\frac{D-8}4\deg Z$ for every curve meeting $U_2$. That is $g\ge2$ for $D\ge9$, and
  $g\ge1$ for $D=8$ (check [5]). So $Z$ lies in the sign lines, $Q_j|_\Phi$ has a double root, and the discriminant of $Q_j$
  vanishes on $\Phi$. Since $k(W)\hookrightarrow\mathbb K(\Phi)$, it vanishes identically, which is excluded.
- Hence $Z$ is a point, and the projective form $[Q_j]$, which is fixed by $D\ge3$ values, is constant on $\Phi$.

**Step 2 (constancy).**
- (S1): the coefficients of $Q_j$ (normalized) lie in $\mathbb K\cap k(W)=F$, because $F$ is algebraically closed in
  $F(A_\kappa)$. So they lie in $\bigcap_\kappa k(\prod_{i\ne\kappa}A_i)=k$.
- (S2): the coefficients are invariant under translation by $T_{\kappa\lambda}=(\ker\psi_{\kappa\lambda})^\circ$. Its image under
  $\pi$ is the coordinate copy $\{P_\kappa=-P_\lambda,\ P_i=0\ (i\in I)\}$ of $A_0$ for $R^1$, or $A_0e_\kappa+A_0e_\lambda$ for
  $A_0^n$. Over all pairs these generate $R^1$ (resp. $A_0^n$). As $\pi$ is an isogeny onto its image, the $T_{\kappa\lambda}$
  generate $W$, so the coefficients are constant. This proves (a).

**Step 3 (at most two).** Now $Q_j\in k[X]$ is constant. For $i\ne l$ the divisors of $c_j$, $Q_j(s_i)$ and $Q_j(s_l)$ agree
mod 2 on a normal model of $W$. Suppose a prime divisor $\Delta\subset A_i$ has odd multiplicity in $\mathrm{div}(Q_j\circ h_i)$.
The map $(\pi_i,\pi_l):W\to A_i\times A_l$ is surjective and smooth: a projection in (S1), a surjective homomorphism up to
translation in (S2), using $n\ge3$. So a component of $\pi_i^{-1}\Delta$ has odd multiplicity and dominates
$\Delta\times A_l$. Then it is not a component of $\pi_l^*\mathrm{div}(Q_j\circ h_l)$, a contradiction. Hence
$\mathrm{div}(Q_j\circ h_i)$ is even for all $i,j$.

Let $\Gamma_Q:\ w_j^2=Q_j(x)$ be the curve of a set of pairwise coprime $Q_j$. It is a $(\mathbb Z/2)^m$-cover of
$\mathbb P^1$ branched simply at the $2m$ roots, of genus $1+2^{m-1}(m-2)$ (check [2]). By Abhyankar's lemma and purity, the
normalization of $A_i\times_{\mathbb P^1}\Gamma_Q$ is étale over $A_i$. Its components lie in $\mathcal A$ by (P3) and map
nonconstantly to $\Gamma_Q$. For $m=3$ the genus is $5$, contradicting (P1). This proves (b).

**(c).** $Q_j'$ is $((a-p_jc)X+(b-p_jd))^2+r_j(cX+d)^2$. It has discriminant $-4r_j(ad-bc)^2\ne0$, and resultants scale by
$(ad-bc)^4$ (check [3]). The witnesses $w_{j,i}(ct_i+d)$ serve for $Q_j'$ at $t_i=h_i\circ\pi_i$. Offset Gonality is stated
for binary forms, so roots at infinity are allowed.

**(d).** Freeze $a$ together with the other rows, and run Step 3 over $\overline{k(A^\flat)}$. $\square$

*What (a) says.* Even **one** moving form cannot be honest in such a family. Every family of this type is a family of
fixed forms, which is the setting of Lemma F. Part (d) says that adding Mordell–Weil row variables to any family changes
neither its forms nor, once there are three forms, its generator.

*The threshold is real.* For $n\le6$ the form surface is rational, a dP4 or a K3, and moving forms exist. Check [6] gives a
non-constant non-degenerate form over $\mathbb Q(t_1,\dots,t_4)$ honest at all four slots $t_i$, from a secant of the
quadric $X_2$ ($D=4$) through a point of a sign line.

## 3. Corollary MW: Mordell–Weil groups [proof-review]

**Lemma S (abelian subvarieties of a Weil restriction).** Let $A_0/B$ be geometrically simple, with $D_0=\mathrm{End}^0(A_{0,\bar B})$
defined over $B'$. Suppose the image $G_0$ of $\mathrm{Gal}(\bar B/B')$ in $G=\mathrm{Gal}(N_K/B)$ is 2-transitive, for example
$G\supseteq A_n$ with $n\ge5$ and $[B':B]\le2$ for elliptic curves. Then the abelian subvarieties of $R_{K/B}(A_0)$ defined over $B$
are $0$, the diagonal $\Delta$, $R^1$, and $V$.

*Proof.* Abelian subvarieties of $A_0^n$ correspond to $D_0$-subspaces of $D_0^n=D_0\otimes(\mathbf1\oplus\rho)$. Since
$G_0$ is 2-transitive, $\rho$ is absolutely irreducible, so the $G_0$-stable subspaces are $U_1\otimes\mathbf1\oplus U_2\otimes\rho$.
The $D_0$-stable ones have $U_1,U_2\in\{0,D_0\}$. $\square$

**Corollary MW.** Let:
- $B\subset\mathbb R$ be a number field, $[K:B]=n\ge11$, $G\supseteq A_n$;
- $E/B$ an elliptic curve and $h\in K(E)$ nonconstant;
- $p_j,r_j\in B(R_{K/B}E)$ for $j\le m$.

Assume $NU_0\notin E(B)$ for some $U_0\in E(K)$ and all $N\ge1$. Suppose that at every $U$ in a coset of a finite-index
subgroup of $E(K)$ the forms $Q_j(U)$ are defined, positive definite, pairwise distinct, and projectively honest at $h(U)$.
Then $m\le2$, and the forms are constant on that coset.

*Proof.*
1. Let $Y$ be the Zariski closure of $E(K)$ in $V$. By Lemma S, $Y^\circ\in\{R^1,V\}$: otherwise $NU_0\in\Delta(B)=E(B)$. Shrink
   the coset so that it lies in one component $Y_1=y_0+Y^\circ$. It is then a finite-index coset in $Y_1(B)$, and Zariski
   dense.
2. Let $\mathcal W\to Y_1$ be the finite cover of projective witnesses
   $\{[w_{j,\cdot}]\in(\mathbb P^{n-1})^m: w_{j,i}^2\propto Q_j(s_i)\}$. Projective honesty at $U$ is exactly a lift of $U$ to
   $\mathcal W(B)$ (Hilbert 90 for the scalar).
3. **CDJLZ** (Compositio 158 (2022), arXiv:2011.12840; published): over a finitely generated field of characteristic 0, if
   $A(k)$ is dense and $X\to A$ is a ramified cover, some finite-index coset of $A(k)$ misses $\pi(X(k))$.
4. Apply it, after pulling back along the étale map $x\mapsto y+Nx$ so that the coset found lies inside the given one, to
   every geometrically integral ramified component of $\mathcal W$, one after another.
5. Components that are not geometrically integral have their $B$-points over proper closed subsets. By Faltings these are
   finitely many cosets of infinite-index subgroups, which cannot cover a finite-index coset (B. H. Neumann's lemma).
6. So some component $W_e$ is geometrically integral and finite étale over $Y_1$. Over $\bar B$ it is an abelian variety
   isogenous to $Y^\circ$ (Serre–Lang), carrying projective witnesses. That is shape (S2), and Theorem RS applies with
   $D=n-2\ge9$. $\square$

*Remarks.*
- For $n\ge6$ the hypothesis on $U_0$ holds whenever $E(K)\ne E(B)$. Indeed $K/B$ has no intermediate field, and
  $K\subseteq B(E[N],N^{-1}E(B))$ is impossible: that Galois group has composition factors cyclic or $\mathrm{PSL}_2(\mathbb F_p)$,
  and $A_n\cong\mathrm{PSL}_2(q)$ only for $(n,q)\in\{(5,4),(5,5),(6,9)\}$.
- If $E(K)=E(B)$ and $h$ has coefficients in $K$, the generator is a function of one $B$-point. That is a common-parameter
  family, outside RS (§6).
- The witnessed version, honesty as an identity on $V$, needs no CDJLZ and holds over every base.

## 4. Propagation (M1) [proof-review]

**Prop. P.** Let $\phi\in B(x)$ have degree $d\ge2$. Let $Q_1,\dots,Q_m$ be pairwise coprime positive definite forms, and
$Q_1',\dots,Q_{m'}'$ pairwise coprime ones with $Q'_j\circ\phi\in B^\times\cdot\prod_{t\in S_j}Q_t\cdot B(x)^{\times2}$
("transported"). Then the $S_j$ are disjoint, and
$$\textstyle\sum_j(d-|S_j|)\le2d-2,\qquad\text{so}\qquad m'\le2+\frac{m-2}d .$$

*Proof.* Compare odd multiplicities. The fibre of $\phi$ over a root $\alpha'_j$ contains exactly one root of each $Q_t$,
$t\in S_j$, with odd multiplicity ($\phi$ is real, so conjugation swaps the fibres over $\alpha'_j$ and $\bar\alpha'_j$). All
other points of that fibre have even multiplicity. So the ramification over $\alpha'_j$ is $\ge(d-|S_j|)/2$, and the same
holds over $\bar\alpha'_j$. Riemann–Hurwitz gives the inequality. Disjointness: the pair $\{\alpha_t,\bar\alpha_t\}$ is used up
by one $j$. $\square$

The bound is attained by creation of one form at $d=2$ ($\phi=(x^2-c)/2x$ makes $X^2+c$ honest at $\phi(s)$ for every $s$)
and by transport at $d=3$ ($\phi=\tan3\theta$ in $x=\tan\theta$). Both are check [4]. So for $m\ge2$ propagation never
increases the count.
- An isogeny or $[m]$ maps a witnessed family on $A_0$ to a witnessed family on $A_0$ (compose with $U\mapsto\phi(U)$).
  Forms obtained at one generator $s$ from several such families combine into one witnessed row-separated family, when the
  generators agree up to Möbius. Theorem RS then bounds the total by two.
- When the generators are related by a map of the $s$-line, as with Lattès descent of $[m]$, Prop. P applies.
- 2-descent is the doubling identity, already inside the Elliptic Shifts family.

## 5. Infinite bases (M3), elliptic side only

`Wall-Infinite-Bases.md` (same date, separate subagent) does the general scope check. On the side treated here:
- Theorem RS and Prop. P are geometric, so they hold for witnessed families over every $B\subseteq P$, including $L$.
- In shape (S1) with curves $A_i$ of gonality $<B(\lfloor(n-1)/4\rfloor-2)$, $n\ge13$, Step 1 still applies, by Offset
  Gonality Thm 1 and monotonicity of gonality. So (a) holds and forms are constant. Step 3 can fail, since the parameter curve
  may be $\Gamma_Q$ itself. For $n\ge17$ this covers all curves of gonality $\le4$ (check [5]), which are the curves with
  infinitely many points over $\mathbb Q^{\rm solv}$ from their gonal map.
- Over $L$ every solvable cover of $\mathbb P^1$ has infinitely many points. This includes $\Gamma_Q$, of unbounded
  gonality. So over $L$ families reduce to **fixed** forms with projective twists, the object $X_T$ of Infinite Bases §4, whose
  off-diagonal finiteness is open there.
- Corollary MW uses Mordell–Weil and CDJLZ, so it is a number-field statement.

## 6. Exact break point

Theorem RS and Corollary MW decide every family in which the conjugate slots are separated by rows, up to one Möbius map
over the function field, over parameter varieties of class $\mathcal A$, for $n\ge10$ resp. $11$. What remains:
- **(BP1, main) Coupled slots.** Families with $s_i=\Phi(P_i,\tau)$, where $\tau$ is a symmetric function of the point and the
  dependence on $\tau$ is not Möbius. This includes common-parameter families, where all slots are functions of one $B$-point.
  After freezing, the remaining slots still move, so Offset Gonality with fixed slots does not apply. A complete proof of
  Offset Gonality for **moving configurations**, curves in the relative form variety over a non-isotrivial family of
  configurations (`Wall-Helper-Gonality.md` §6), would decide all families over class-$\mathcal A$ parameter spaces. That
  settles the family/density node of Arena B. It is not exception-shaving: it is a statement about all families.
- (BP2) Honesty only on thin, Zariski-dense subsets of $E(K)$ that contain no finite-index coset. This is Lang-type;
  CDJLZ covers cosets.
- (BP3) Parameter varieties outside $\mathcal A$. Over number fields these are conjecturally irrelevant. Over infinite bases
  they reduce to fixed forms (§5).
- (BP4) $n\le9$ resp. $10$, where the form surfaces carry curves of genus $\le1$.
- (BP5) Sporadic generators outside every family.

*Why this is smaller than before.* Before: rank growth of $E_t$ (IDEAS lead (a)) and families at $r_0\le2$ (RU) were open
for all Mordell–Weil mechanisms. Helper Gonality covered Mordell–Weil generators only of low interpolation weight, and
Joint Families excluded covering families only. Now every Weil-restriction family is decided, whatever its weight and
however its forms depend on the point. So is every coset-honest elliptic family. What is left is the coupling (BP1), plus
the scopes listed.

## 7. Checks

`scripts/WALL_rankgrowth_checks.py` → `scripts/WALL_rankgrowth_checks.out`, all PASS [exact] (SymPy):
- [1] the doubling identity $w_e^2=x([2]U)-e$, $e\in\{0,-1,-b\}$ (sharpness);
- [2] the genus of $\Gamma_Q$ for $m\le7$;
- [3] the Möbius transform: sum of squares, discriminant $-4r(ad-bc)^2$, resultant factor $(ad-bc)^4$;
- [4] the creation and transport examples, and the integer form of Prop. P;
- [5] the Offset Gonality thresholds ($D=8$: $g\ge1$; $D=9$: $g\ge2$) and $B(m)$ for the gonality version;
- [6] a moving honest form for $n=4$, showing the threshold is real.

Not checked by computation: the geometric steps (freezing, constancy, parity, étale lift), Lemma S and the CDJLZ step. These
are [proof-review]. The CDJLZ statement was read from its arXiv abstract.

## 8. What this changes on the wall map

- Arena B, family/density route: the Mordell–Weil branch is decided negatively in its natural scope. **Two forms, attained
  by Elliptic Shifts, is the maximum** for row-separated witnessed families and for coset-honest elliptic families, $n\ge11$.
  Rank growth and root numbers cannot add forms: Lemma F's genus price cannot be evaded by moving shifts in these families.
- Lead (a) of `ledger/IDEAS.md` (rank growth for $E_t$, Prop. E) is closed within this scope. The residual is (BP1).
- No closure. The wall status is unchanged.

*Errors or gaps found in existing notes.* None are errors. Two scope notes:
- `Wall-Helper-Gonality.md` §5 counts the $r_0=3$ Mordell–Weil version as excluded only at low weight. For Weil-restriction
  families the weight is irrelevant (Theorem RS).
- `Wall-Joint-Families.md` Thm E excludes covering families only. Corollary MW excludes the non-covering abelian families
  that come from Mordell–Weil groups.
- Also, finiteness of *general* forms ($p\ne0$) at a fixed generator does not follow from Faltings: the surface
  $w_i^2=(s_i-p)^2+r$ has irregularity 0. It is not needed, since the self-limiting bound $n-4$
  (`Wall-Infinite-Bases.md` Cor. I.2) applies when $s\notin P$.

## References

- Repo: `Wall-Offset-Gonality.md` Thm 1 and (1); `Wall-Offset-Certificate.md` Prop. 3.1, Lemma 3.2; `Wall-Helper-Gonality.md` §§5–6;
  `Wall-Odd-Towers-General.md` Lemma F, Prop. E; `Wall-Elliptic-Shifts.md` §2; `Wall-Joint-Families.md` Thms U, E;
  `Wall-Quadratic-Layer.md`; `Audit-Reciprocal-Lift-4.md` Prop. B; `Wall-Infinite-Bases.md`; `Wall-Nearby-Poles.md` Thm 1.
- P. Corvaja, J. L. Demeio, A. Javanpeykar, D. Lombardo, U. Zannier, *On the distribution of rational points on ramified
  covers of abelian varieties*, Compositio Math. 158 (2022); [arXiv:2011.12840](https://arxiv.org/abs/2011.12840).
- G. Faltings, *The general case of S. Lang's conjecture* (1994): rational points on subvarieties of abelian varieties.
- K. Ueno, *Classification theory of algebraic varieties and compact complex spaces*, LNM 439: images of abelian varieties.
- B. H. Neumann, *Groups covered by permutable subsets*, J. London Math. Soc. 29 (1954): finite coverings by cosets.
- J. Kollár, *Rational curves on algebraic varieties*: rationally connected varieties are simply connected.
