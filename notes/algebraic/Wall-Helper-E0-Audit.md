# Audit of Helper E0: Lemma E and Offset Gonality on any slot curve

2026-12-30 · Claude Code (Opus 5.5), independent adversarial audit · Front 4 (offset line), density route.
Audited: [Helper E0](Wall-Helper-E0.md) §1 (Lemma E) and §2 (Theorem OG-Σ, its flagged branch-count point, and the
"Consequence" paragraph). §§3–5 were read for context only; §3.2 was spot-checked. No computation was needed beyond the
hand control in §2.4. No missing root is acquired, and the wall stays open.

**Verdicts.**

| Item | Verdict | Tag after audit |
|---|---|---|
| Lemma E (a), (b) | **verified**; the repo-novelty sentence of Helper E0 §0 needs **correcting** (§1.3) | [proof-audited] |
| Theorem OG-Σ, genus bound (2) and the branch-count point | **verified**, with a simpler justification of the discriminant degree (§2.2) | [proof-audited] for (2); the rest inherits OG §§2–3, still [proof-review] |
| "Consequence" of §2 (Helper Gonality Theorem A on Σ "verbatim") | **broken as stated, fixed** (§2.3): two gaps, a moving bundle class in Steps 1–2 and the unrepaired Step 3 | [proof-review] for the fixed statement |
| New: Proposition T (arithmetic families are translation families) | added here (§3) | [proof-review] |

Relevance gate (AGENTS §5): $U$ of Helper Gonality §0 in the Elliptic Shifts shape (case (R1)). The audit decides whether the
recorded break point (OG-τ)/(T-E$_0$) of Helper E0 rests on correct steps. Proposition T shows the break point is the whole
arithmetic non-CM case, so the residual "mixed families" of Helper E0 §3.3 are empty there.

---

## 1. Lemma E

### 1.1 Steps checked

1. *$E_0$ is a smooth genus-one curve.* In $\mathbb P^3$ with coordinates $(R_A,R_B,S,W)$ the pencil
   $\lambda(R_A^2-S^2-AW^2)+\mu(R_B^2-S^2-BW^2)$ is diagonal with determinant $\lambda\mu(\lambda+\mu)(A\lambda+B\mu)$ up to sign.
   Its roots $[0:1],[1:0],[1:-1],[B:-A]$ are distinct iff $AB(A-B)\ne0$, which is the criterion for a smooth complete
   intersection of two quadrics. Correct.
2. *Slots are morphisms.* $\varphi_i=(s_i,r_{A,i},r_{B,i})$ is a $\overline{\mathbb Q}(\Gamma)$-point of $E_0$, so a rational map
   from a smooth curve to a projective curve, so a morphism. Correct.
3. *(a)* Riemann–Hurwitz (or: an abelian variety contains no rational curve) for rational $\Gamma$. For genus-one $\Gamma$ a
   nonconstant map is surjective, hence an isogeny after translation. Correct.
4. *(b)* With origins $O_\Gamma$ and $O_{E_0}$, $\varphi_i-\varphi_i(O_\Gamma)$ is a homomorphism. If ${\rm End}\,E_0=\mathbb Z$, then
   ${\rm Hom}(\Gamma,E_0)\otimes\mathbb Q\cong{\rm End}(E_0)\otimes\mathbb Q$ has rank one, and a finitely generated torsion-free
   rank-one $\mathbb Z$-module is cyclic. So $\alpha_i=a_i\alpha_0$. Correct.

### 1.2 Hypotheses checked against the source

The hypothesis "constant $A\ne B$, honest squares, witnesses over the base" is exactly the Theorem 1 version of the
preparation space in [Governing Field](Wall-Governing-Field.md) §1: $\mathcal P_K\subset R_{K/\mathbb Q}E_d\times\mathbb A^1_u$, for **one**
input $K$, with $A,B$ chosen once for $K$ ([Elliptic Shifts](Wall-Elliptic-Shifts.md) Theorem 1). A family $Z\subseteq\mathcal P_K$ therefore
has constant $A,B$, and its witnesses are functions on $Z$. So Lemma E applies to every family that $U$ considers in this shape.

Scope remark (not in Helper E0, should be recorded): a preparation space in which $A,B$ vary with the family point is
**not** $\mathcal P_K$, and there Lemma E fails. [Moving Gonality](Wall-Moving-Gonality.md) Theorem N (N2) gives rational families with
one moving form $X^2+\lambda(\mu)$, for every $n$.

### 1.3 Prior art (correction to Helper E0 §0)

Helper E0 §0 says that neither Helper Gonality nor Moving Gonality uses the fact that the two constant forms cut out a
constant curve. This is inaccurate, and the content of Lemma E is already in the repo:
- GF §1 defines the $r_0=3$ preparation space inside $R_{K/\mathbb Q}E_d$. Over $\overline{\mathbb Q}$ that is $E_d^{\,n}$, so a family over $\Gamma$
  is a curve in $E_d^{\,n}$ (times the $u$-line). $E_0$ is $\mathbb Q$-isomorphic to $y^2=X(X+A)(X+B)$: it has the four rational
  points $(\pm1,\pm1,1,0)$ at infinity, and $(s,r_A,r_B)\mapsto(s^2,sr_Ar_B)$ is $[2]$ up to that isomorphism.
- [Joint Families](Wall-Joint-Families.md) §2 identifies the same curve, $E'_\lambda:w_1^2=Y,w_2^2=Y+1,w_3^2=Y+\lambda$ (Lemma E's $E_0$
  with $\lambda=B/A$ after scaling). §1 (S1) states "an abelian variety contains no rational curves". §5 (E2) gives the normal
  form $y+\{(a_1P,\dots,a_nP)\}$ for curves in $E'^{\,n}_\lambda$, i.e. Lemma E (b).
- The proof of Moving Gonality Proposition D (D3), with $J=2$ and $\mu={\rm id}$, maps each slot to the constant curve $\Gamma_0$ of
  genus one and gets ${\rm gon}\,C\ge2$, i.e. Lemma E (a) for rational bases.

What Helper E0 adds is the application to single curves in $U$: the rational-base entries of Helper Gonality Corollary A1
are vacuous in the $r_0=3$ version, and the genus-one entries need $\Gamma$ isogenous to $E_0$. That is correct and worth
keeping. It is a consequence of known structure, not a new mechanism.

## 2. Theorem OG-Σ

### 2.1 Reduction to the genus bound

I checked every use of the projective line in [Offset Gonality](Wall-Offset-Gonality.md) §§2–3.
- Lemma 2 (pencil) and Lemma 3 (isolated points of a quadric-cut scheme) are general.
- Lemma 4 applies (1) to a curve in a linear section of $X$ meeting $U$. OG-Σ (2) is proved for **every** integral curve in
  $X^\Sigma_V$ meeting $U$, so this transfers. It also holds after base change to the algebraically closed field over $H$
  used in §3, since its proof is geometric.
- §3 uses (1) as $g-1\ge md$. Here $\frac{n-4b}{2b}=\frac n{2b}-2\ge m$. The $[E:H]$ conjugate points are generic points of $C$,
  hence in $U$, because $U$ is defined over $k$ (slots and $V$ are fixed).
- $X^\Sigma_V$ is cut out by quadrics, because $(w_i^2)\in{\rm ev}(V)$ is linear in the $w_i^2$. Evaluation is injective because
  a nonzero section has $b<n$ zeros.

So only the genus bound needs a new proof. Confirmed.

### 2.2 The genus bound, line by line

Notation as in Helper E0 §2. The coefficient vector of $\sigma$ is ${\rm ev}^{-1}(w^2)$, so its entries are sections of $L^2$.
They have no common zero, since otherwise all $w_i$ vanish at one point. So $\sigma\in H^0(C\times\Sigma,L^2\boxtimes\mathcal L)$.

- *Constant zeros.* Replace $V$ by the span $W$ of the family. A base point of $W$ is a constant zero. A constant zero of
  multiplicity $\ge2$ contradicts $C\cap U\ne\emptyset$, so the fixed part $P$ is reduced. Dividing by $s_P$ is a linear
  isomorphism, so the new coefficients still have no common zero, and $W'=W/s_P$ is base-point free of degree $c=b-\deg P$.
  Slots in $P$ have $w_i\equiv0$, at most $b-c$ of them. The inequality $n(b-c)\ge bh'$ gives the same final bound. Correct.
- *Z is reduced and has no vertical or constant horizontal component.* As stated in the flagged-point paragraph. Correct.
  $Z$ may be reducible. Then $2g(\widetilde Z)-2$ must be read as $-\chi(\mathcal O_{\widetilde Z})$, summed over components. Both
  Riemann–Hurwitz identities hold componentwise, with degrees adding up to $b$ and $2d$. No change.
- *Slot contacts.* $w_i^2$ is the restriction of $\sigma$ to $C\times\{y_i\}$, so ${\rm ord}_c(w_i^2)=2e_i$ is the local
  intersection number of $Z$ with $C\times\{y_i\}$. It is additive over branches, and branch $\beta$ contributes its
  ramification index $\rho_\beta$ over $\Sigma$. So $2e_i-1=\sum_\beta(\rho_\beta-1)+(r-1)$. Then $r-1\le\delta_p$ (in fact
  $\delta_p\ge r(r-1)/2$), so the note's bound by $2\delta_p$ is weaker than needed but true. Distinct (point, slot) pairs give
  distinct points of $Z$. $\sum e_i=nd$ and $e_i\ge1$ give $nd\le\sum(2e_i-1)$. Correct.
- *Discriminant degree.* Helper E0 argues through reducedness of the universal discriminant. That is not needed. For a finite
  flat family the discriminant is the determinant of the trace form, a Cartier divisor compatible with base change. On
  $\mathbb P(W')$ its class is computed on a general line. For base-point-free $W'$ with $\dim W'\ge3$, a general pencil is
  base-point free: the pencils inside some hyperplane $W'_p$ form a family of codimension one in the Grassmannian. For
  such a pencil the universal divisor is $\Sigma$ itself, so the degree is the ramification $2c+2h-2$ of $\Sigma\to\mathbb P^1$. If
  $\dim W'=2$ the line is $\mathbb P(W')$ itself. Since $C$ meets $U$, the coefficient map does not land in the discriminant, so
  $\deg{\rm disc}(Z/C)=2d(2c+2h-2)$. Locally ${\rm ord}\,{\rm disc}(\mathcal O_Z)={\rm ord}\,{\rm disc}(\mathcal O_{\widetilde Z})+2\,\ell(\mathcal O_{\widetilde Z}/\mathcal O_Z)$,
  so this degree is $R_C+2\delta$. Correct.
- *Algebra.* $R_\Sigma+2\delta=c(2g-2)+R_C+2\delta-2d(2h-2)=c(2g-2)+4cd$. Correct; $h$ cancels.

### 2.3 The "Consequence" paragraph: broken as stated, fixed

Helper E0 claims that Helper Gonality Theorem A holds **verbatim** with slots on $\Sigma$ and $\psi=\mathcal A/\mathcal B$, $\mathcal A,\mathcal B$
coprime sections of a fixed bundle $M$ of degree $a$ over $\overline{\mathbb Q}(\Gamma)$. Two gaps.

**Gap 1 (moving class).** Steps 1–2 split $\mathcal B=B_1B_2^2$ and $R=R_1R_2^2$. On $\mathbb P^1$ every factor is a binary form, so the
bundle stays $\mathcal O(b)$. On $\Sigma$ of genus $h\ge1$, $B_1$ is a section of $\mathcal O(D_1)\cong M(-2D_2)$, where $D_2$ is the
double part of ${\rm div}\,\mathcal B$. Its class moves with $\Gamma$ unless $[D_2]$ is constant. The same holds for $R_2$. Then
$R_1$ is a section of a moving class, OG-Σ does not apply, and this is exactly the obstruction of Helper E0 §3.1.

**Gap 2 (Step 3 unrepaired).** The paragraph copies the pre-repair Step 3. The repair in Moving Gonality §3 excludes the
case $Z_{\rm odd}(\mathcal A+t\mathcal B)=\varnothing$ by counting ramification. On $\Sigma$ the total ramification of $\psi$ is
$2a+2h-2$, and each fully doubled fibre uses at least $a/2$ of it. So the gap case has at most $\lfloor4+4(h-1)/a\rfloor$
values of $t$, not $3$. For $h=1$ this is $4$.

**Fixed statement [proof-review].** Let $\mathcal A,\mathcal B\in H^0(\Sigma,M)\otimes\overline{\mathbb Q}(\Gamma)$ be coprime, $M$ fixed of degree $a$,
$Y_i=\mathcal A(y_i)/\mathcal B(y_i)$ at fixed distinct slots, and suppose (T2) holds for $t$ of degree $k_t$. Assume
- (i) the class of the double part $D_2$ of ${\rm div}\,\mathcal B$ is constant (always if $\mathcal B$ is squarefree, or $h=0$);
- (ii) $k_t>2a+2h-2$, so that $\mathcal A+t\mathcal B$ is squarefree (the repeated case needs $t$ to be a critical value), or else the
  repeated part of $\mathcal A+t\mathcal B$ has constant class;
- (iii) $k_t>\lfloor4+4(h-1)/a\rfloor$, or $\mathcal A+t\mathcal B$ is not a constant times a square.

Then $B(m)\le k_t\,{\rm gon}\,\Gamma$ with $b=a+\deg D_1$, $m=\lfloor n/2b\rfloor-2\ge1$. *Proof.* Under (i)–(ii), $R_1$ is a section
of a fixed bundle of degree $b_1\le b$ with distinct zeros, so the point lies in $U$ of some $X^\Sigma$. Step 3 with (iii) is the
Moving Gonality §3 argument with the genus-$h$ count above. Step 4 is unchanged.

Impact: Helper E0 does not use the Consequence anywhere. §3 treats translation families, where (i) or (ii) fails, and
says so. No downstream claim changes.

### 2.4 Hand control

For a pencil $\sigma_c=\sigma_0+c\,\sigma_1$ in $H^0(\Sigma,\mathcal L)$, the curve $w_i^2=a_iu+b_iv$ ($a_i=\sigma_0(y_i)$, $b_i=\sigma_1(y_i)$,
general) is a smooth complete intersection of $n-2$ quadrics in $\mathbb P^{n-1}$. It has $d=2^{n-2}$ and $g-1=2^{n-3}(n-4)$,
independent of $\Sigma$, as the cancellation of $h$ predicts. (2) reads $b(n-4)\ge n-4b$, true for all $b\ge1$, with equality
only at $b=1$. Consistent, though it does not test the singular-point step.

## 3. Proposition T: in the arithmetic setting every family is a translation family [proof-review]

Helper E0 §3.3 leaves "mixed families" ($\alpha_i=a_i\alpha_0$ with distinct $a_i$) beside translation families. In the setting that
$U$ actually needs they do not occur.

**Proposition T.** Let $Z\subseteq\mathcal P_K$ be a family over $\mathbb Q$ with geometrically irreducible base $\Gamma$ of genus one that has
a rational point, so that rational points can be dense. Suppose ${\rm End}_{\overline{\mathbb Q}}E_0=\mathbb Z$ and the generator moves. Then,
with $O_\infty=(1,1,1,0)$ as origin of $E_0$, there are constants $y'_i\in E_0$ and $u\in{\rm Hom}(\Gamma,E_0)$, $u\ne0$, with
$$
Y_i=g(y'_i+u)\qquad(i=1,\dots,n),\qquad g=s^2 .
$$

*Proof.* Over $\overline{\mathbb Q}$, $R_{K/\mathbb Q}E_0\cong\prod_\iota E_0$ over the embeddings $\iota:K\to\overline{\mathbb Q}$. A $\mathbb Q$-morphism
$\varphi:\Gamma\to R_{K/\mathbb Q}E_0$ satisfies $\varphi_{\tau\iota}={}^\tau\varphi_\iota$ for $\tau\in G_{\mathbb Q}$. Take $O_\Gamma\in\Gamma(\mathbb Q)$ and the
rational origin $O_\infty$. Then $\alpha_\iota=\varphi_\iota-\varphi_\iota(O_\Gamma)$ satisfies $\alpha_{\tau\iota}={}^\tau\alpha_\iota$. By Lemma E (b),
${\rm Hom}(\Gamma,E_0)=\mathbb Z\alpha_0$. Conjugation preserves this group and degrees, so ${}^\tau\alpha_0=\pm\alpha_0$. Hence
$\alpha_{\tau\iota}=\pm a_\iota\alpha_0$, and since $G_{\mathbb Q}$ is transitive on the embeddings, $\alpha_\iota=\varepsilon_\iota a\alpha_0$ with
$\varepsilon_\iota=\pm1$ and one $a\ne0$ (the generator moves). The involution $W\mapsto-W$ fixes the four points at infinity, so it is
$[-1]$ for the origin $O_\infty$, and $g=S^2/W^2$ is invariant under it. If $\varepsilon_\iota=-1$, then
$g(y_\iota-a\alpha_0)=g(-y_\iota+a\alpha_0)$. Put $y'_\iota=\varepsilon_\iota y_\iota$ and $u=a\alpha_0$. $\square$

**Consequences.**
- In the arithmetic non-CM case, (OG-τ) and then (T-E$_0$) of Helper E0 §§3–4 are the **whole** remaining case of $U$ in this
  shape, not one of two cases. The mixed-family residue is empty there. This matches the mechanism of Elliptic Shifts §0:
  the fixed point $y'$ gives the independent motion of the conjugates, and $u$ the diagonal motion.
- Not covered: $E_0$ with CM (finitely many $j$, so finitely many ratios $B/A$ up to the obvious symmetries; Elliptic Shifts
  lets one prescribe $B/A$ in an interval, so this can be avoided by choice), and families defined only over $\overline{\mathbb Q}$.
- This is a reduction of the cases at the break point, not a smaller break point (AGENTS §5.7). It is recorded because it
  corrects the description of the break point.

## 4. Spot check of Helper E0 §3.2

The degree $x\cdot C=2d$ in the moving-class setting needs a word, since there is no fixed $L^2\boxtimes\mathcal L$. It holds: $Z$ is the
zero divisor of a section of ${\rm pr}_C^*N\otimes\mathcal P$, where $\mathcal P$ restricts to $\tau_{u(c)}^*\mathcal O(D)$ on each fibre.
The degree of the restriction to $C\times\{y\}$ does not depend on $y$ (algebraic equivalence), and at a slot it is $\deg L^2$.
The Macdonald diagonal class $2(8x-\theta)$ for $g=1$, $b=8$ is quoted correctly, and the extra term $\theta\cdot C/b$ has the right
sign. No error found. Not a full audit.

## 5. What changes

- Lemma E and the genus bound of OG-Σ move to [proof-audited]. The rest of OG-Σ is as strong as OG §§2–3, still [proof-review].
- The Consequence of Helper E0 §2 is replaced by the fixed statement of §2.3.
- The prior-art sentence of Helper E0 §0 is corrected by §1.3.
- The break point of Helper E0 is unchanged. By Proposition T it is the whole arithmetic non-CM case.
- Wall status unchanged.

## References

[Helper E0](Wall-Helper-E0.md); [Offset Gonality](Wall-Offset-Gonality.md) §§1–3; [Helper Gonality](Wall-Helper-Gonality.md) §§2–3;
[Moving Gonality](Wall-Moving-Gonality.md) §3 (repair), §2 (N2), §4.1 (D3); [Governing Field](Wall-Governing-Field.md) §1;
[Joint Families](Wall-Joint-Families.md) §§1, 2, 5; [Elliptic Shifts](Wall-Elliptic-Shifts.md) §0, Theorem 1.
I. G. Macdonald, *Symmetric products of an algebraic curve*, Topology 1 (1962).
