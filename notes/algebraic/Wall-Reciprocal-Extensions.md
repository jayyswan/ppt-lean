# Extending the reciprocal drawing: more polynomials, iteration, and descent

2026-12-20 · Claude Code · Front 4 (offset line) · Full $P$ only · new proofs **[proof-review]**, one script **[exact]**.
No Lean change and no edit to frozen sources.

Source note: [Reciprocal Sections](Wall-Reciprocal-Sections.md), called **RS** below. Jason asked three questions about it:
can the argument be improved, can it be adapted to solve more polynomials, and can it be used iteratively to enlarge the field
of roots it reaches?

## 0. Gate, results, bottom line

**Relevance gate (AGENTS §5, PLAN-wall §§0–0.3).**
- (i) *Uniform statements.* (U1) Is there a class of constructions of RS type, iterated or not, that reaches the roots of an
  **arbitrary** totally real $S_d$-polynomial over $\mathbb Q$ for every $d\ge m$? By Theorem S′ (`Wall-Sym.md`) that is the wall. (U2)
  Is PLAN's proposed next step for this line smaller than the wall? That step was to "descend the drawing on (6) when the
  forms are conjugate", and the IDEAS lead says the same.
- (ii) *Outcomes.* A positive (U1) would close the wall. A negative answer for a named class is a no-go with scope. For (U2),
  either we get a real intermediate target or the step is reclassified as the wall itself.

**Results.**
1. **Where RS sits (§1).** RS Theorem 1 is Ampleness Lemma 1 after one substitution. The towers and partner crossings are
   already in Y1a/R2. RS adds three things: polynomials designed from their forms, recognition from coefficients (RS §6.1), and
   reality (RS §6.2).
2. **More polynomials (§2, Theorem G).** The design-first construction extends to the whole Ampleness Lemma 1 class: general
   positive definite forms and the cubic Bézier base. Every real root of the norm polynomials $G$ is in $P$. The square witnesses
   come from weight derivatives, and the geometric group is $S_N$ with $N=(k+3)2^k$. The coefficient image has dimension
   $3k+2$, against $2k$ for RS (4). Without the base the dimension is $3k$ in the same degree $k2^k$ as RS (4) in $s$. The
   ranks are **[exact mod p]** for $k=2,3,4$, and three rational instances are **[exact]**.
3. **Iteration (§3).** At the level of fields, iteration is automatic and adds nothing. Recognition chains (Corollary R)
   remove the "$k\le8$" limit of RS Theorem 4 but stay thin. **Prop. I** (decided): a tower whose steps have full group
   $S_N$ or $A_N$ over their own base reaches a totally real $S_d$-field only if $d$ is a step degree. Even then the field
   agrees with a step's splitting field up to a multiquadratic twist over a reached Galois field. So iteration alone never
   produces new symmetric fields; they enter only through **special members**, which means arithmetic points. **Prop. Q**
   (decided): reciprocal varieties of dimension $\ge2$ dominate no curve of positive genus. So the several-variable density in
   RS §1 adds no curves.
4. **Descent is the wall (§4).** **Theorem D:** for totally real $f$, "every real point of the conjugate-slot curve
   $\Gamma_{f,c}\subset S_f$ over a $P$-line in the positive definite region is a $P$-point" holds for one weight
   $c$ $\iff$ it holds for all $c$ $\iff$ all roots of $f$ are in $P$. The PLAN/IDEAS descent step is therefore the wall
   target itself, not a smaller one. **Prop. K** (no-go with scope): the conjugate reciprocal sum along a line lies in no
   iterated quadratic extension of $P(t)$. So no tower of offsets, linear maps and square-root reparametrizations can draw it
   as a function.
5. **The one wall-relevant use left (§5).** Reciprocal curves have unbounded gonality. That is exactly what curves on $S_f$
   need in order to escape the Offset Gonality no-go. The node **(RD$_f$)** asks for a curve on $S_f$, over constants
   retaining $A_D$, that is dominated by a split reciprocal curve. It is stated, with its necessary size $m\gtrsim\log_2D$,
   and not attempted.

**Bottom line, bluntly.** Items 2–3 answer the questions as asked. They give more polynomials and longer chains, but every
class is thin (dimension $O(k)$ in degree $\ge k2^{k-1}$), so they cannot touch the wall by themselves. Prop. I is the reason:
iteration only reaches symmetric targets through special members, and producing those is the arithmetic problem again. Item 4
corrects the plan: the proposed "descent" is equivalent to the wall target. Item 5 is the only place where RS still bears on
the wall.

---

## 1. Where the argument sits

- RS Theorem 1, after $x=(A+Bt^2)/(1+t^2)$, is [Ampleness](Wall-Offset-Ampleness.md) Lemma 1 with all $p_j=0$ and no Bézier
  term: $d_i/\sqrt{L_i(x)}=\lambda_i\sqrt{1+t^2}/\sqrt{t^2+q_i^2}$. The guard, the offsets in a scaled frame and the second
  circle crossing are the same steps.
- The general drawing is a **tower** $\mathrm{Aff}\circ(\mathrm{offset}\circ\mathrm{Aff})^J(\text{base})$. In the normal slope $s$ its
  support function is $h_0+\sum_j d_j\varepsilon_j\sqrt{Q_j(s)}+\langle b,u\rangle$ (Y1a Prop. T; [R2](R2.md) §2). The drawable bases
  with polynomial support are the power laws and the cubic Bézier family (R2 Lemma R2a). Crossings with other drawn curves are R2's
  "partners".
- New in RS: (i) **design first**, choosing the forms and weights and then forming the norm, so the square identities and the
  relation hold by construction (RS §§2–5); (ii) **recognition**, recovering the design from the coefficients (RS §6.1); (iii)
  **reality**, where real roots force real shifts (RS §6.2).

So "improving the argument" means extending (i)–(iii). §2 extends (i) to the full Lemma 1 class. (ii) for that class is open
(§2.4). §3 iterates (ii).

---

## 2. More polynomials: design-first families for the full Lemma 1 class

### 2.1 The family

Fix $k\ge1$ and distinct monic positive definite quadratics $Q_j(s)=(s-p_j)^2+q_j^2$ over $P$ ($q_j>0$). Put
$\ell_j(s)=p_js-p_j^2-q_j^2$ and $Y_j=\ell_j/\sqrt{Q_j}$, as in Ampleness Lemma 1. For $c,a,b,d_j\in P$ and signs
$\varepsilon\in\{\pm1\}^k$ set
$$
F_\varepsilon(s)=c+as^2+bs^3+\sum_j\varepsilon_jd_jY_j(s).
$$
Let $r_j$ be formal square roots, $r_j^2=Q_j$, and put
$$
x=(c+as^2+bs^3)\prod_jr_j+\sum_jd_j\ell_j\prod_{i\ne j}r_i,\qquad
G=N_{P(s)(r_1,\dots,r_k)/P(s)}(x). \tag{1}
$$
Flipping the signs of the $r_i$ by $\varepsilon$ sends $x$ to $F_\varepsilon\prod_i\varepsilon_ir_i$. So
$G=\pm\prod_\varepsilon F_\varepsilon\cdot\prod_jQ_j^{2^{k-1}}$.

The even subfamily ($a=b=0$, all $p_j=0$) is RS (4) after $x=A+s^2$. Indeed $d/\sqrt{x+b_i}=-(d/q_i^2)Y_i$ with
$q_i^2=A+b_i$, as in RS §5.

### 2.2 Theorem G [proof-review]

**(a)** $G\in P[s]$. If $b\ne0$, $\deg G=(k+3)2^k$ with leading coefficient $b^{2^k}$. If $a=b=0\ne c$,
$\deg G=k2^k$.

**(b)** Every real root of $G$ is in $P$, for every $k$ and all such data over $P$.

**(c)** If $G$ is squarefree and no root of $G$ is a root of any $\ell_j$, then in $P[s]/(G)$
$$
w_j:=\ell_j\,\frac{\partial_cG}{\partial_{d_j}G}\quad\text{satisfies}\quad w_j^2=Q_j,\qquad
c+as^2+bs^3+\sum_jd_j\ell_j/w_j=0 .
$$
In particular every simple root $\sigma$ of $G$ has $\sqrt{Q_j(\sigma)}\in P(\sigma)$ for all $j$.

**(d)** For fixed forms and general $(c,a,b,d)$, $G$ has geometric and arithmetic group $S_N$, $N=(k+3)2^k$. Over
$\mathbb Q$, Hilbert irreducibility as in RS Theorem 2 gives infinitely many linearly disjoint $S_N$ fields generated by
members whose real roots are in $P$.

**(e)** The coefficient map has rank $3k+3$, so its monic image has dimension $3k+2$. With $a=b=0$ the rank is $3k+1$ (monic
dimension $3k$), in degree $k2^k$. For the even subfamily, which is RS (4), the rank is $2k+1$ (monic dimension $2k$). These
values are proved for $k=2,3,4$ **[exact mod p]**. For general $k$ they are the expected values, and each is an upper bound
(the parameter count).

*Proof.* (a) The norm is invariant under all sign flips, so it is a polynomial in the $r_j^2=Q_j$. Each $r_j$ behaves like
$s$ at infinity, so $x\sim b\,s^{k+3}$ and $G\sim b^{2^k}s^{(k+3)2^k}$. Without the base, the term $c\prod r_j$ dominates.

(b) Let $\sigma\in\mathbb R$ with $G(\sigma)=0$. Every $Q_j(\sigma)>0$, so some conjugate $F_\varepsilon\prod\varepsilon_ir_i$
vanishes at the real point, and hence $F_\varepsilon(\sigma)=0$. The function $F_\varepsilon$ is not identically zero: the
square classes of distinct $Q_j$ are independent, so flipping each radical forces every $d_j=0$, and then $c=a=b=0$
(Ampleness Lemma 1). Ampleness Lemma 1 over $F=P$ draws $\sigma$; it needs $q_j\in P$, which holds because $P$ is closed
under positive square roots.

(c) As in RS (5): differentiate in the independent coefficients before specializing. At a simple root only the derivative of
the vanishing factor survives. The other factors and $\prod Q_j^{2^{k-1}}$ do not depend on $c$ or the $d_j$. Since
$\partial_cF_\varepsilon=1$ and $\partial_{d_j}F_\varepsilon=\varepsilon_jY_j=\ell_j/w_j$ with
$w_j=\varepsilon_j\sqrt{Q_j(\sigma)}$, the formula holds at every root, complex roots included. The hypotheses make the
denominators units.

(d) Let $X$ be the smooth projective model of $r_j^2=Q_j(s)$ ($1\le j\le k$). It is a geometrically integral
$(\mathbb Z/2)^k$-cover of $\mathbb P^1$ branched at the $2k$ roots of the $Q_j$, unramified over $\infty$. Take the linear
system $V=\langle1,s^2,s^3,Y_1,\dots,Y_k\rangle$. Its polar divisor has degree $3\cdot2^k$ over $\infty$ (from $s^3$) plus
$2\cdot2^{k-1}$ simple poles of $Y_j$ for each $j$, where $\ell_j\ne0$ at the roots of $Q_j$ because $q_j>0$. The total is
$(k+3)2^k=N$. The system is base point free, since $1\in V$ and every polar point carries a function of maximal order. It
is birational onto its image, since $s=s^3/s^2$ and $r_j=\ell_j/Y_j$. So the image is an integral nondegenerate curve of
degree $N$ in $\mathbb P^{k+2}$. The zeros of the general member $c+as^2+bs^3+\sum d_jY_j$ are $N$ points off the poles.
Their $s$-values are the roots of $G$, and they are distinct by the two-point argument of RS §2. By Kadets, Prop. 1.1 (as in
RS §2), the sectional monodromy is $S_N$. Specialization follows RS Theorem 2 verbatim. $\square$

(e) The script computes the Jacobian of $(c,a,b,d,p,q^2)\mapsto$ coefficients of $G$ by dual numbers over $\mathbb F_p$,
$p=1000003$, at random points. A rank over $\mathbb F_p$ bounds the rank in characteristic 0 from below. The parameter count
bounds it from above.

### 2.3 Exact controls [exact] (`scripts/WALL_reciprocal_towers.py`)

| instance | $k$ | degree | group certificate (prime: squarefree factor degrees) | witnesses mod $G$ | real roots |
|---|---|---|---|---|---|
| full, $(c,a,b)=(1,2,1)$, $d=(3,-5)$, $p=(1,-2)$, $q^2=(2,3)$ | 2 | 20 | 13: (20); 269: (1,19); 89: (1,2,3,5,9) | ok | 4 |
| full, $(1,-3,1)$, $d=(2,-7,5)$, $p=(1,-1,3)$, $q^2=(1,2,5)$ | 3 | 48 | 11: (48); 211: (1,47); 31: (2,9,37) | ok | 8 |
| $a=b=0$, $c=1$, $d=(2,-3,5)$, $p=(1,-2,3)$, $q^2=(1,2,3)$ | 3 | 24 | 29: (24); 113: (1,23); 31: (1,2,21) | ok | 8 |

Each polynomial is squarefree and irreducible. An $N$-cycle and an $(N-1)$-cycle give 2-transitivity, and an odd power of the
third element is a transposition, so the group is $S_N$. Jacobian ranks: full $9,12,15$; pure $7,10,13$; even $5,7,9$ for
$k=2,3,4$, exactly as in (e).

### 2.4 Scope

- Total reality is open for this family. RS §4 forced sign changes at real zeros of the radicands, and positive definite
  radicands have none. The controls have few real roots.
- Recognition from coefficients (the analogue of RS §6.1) is not attempted. It would need new versions of the two rank tests
  of RS §6.1 for this tangent space.
- A general line partner (slope $\ne0$) adds the $X_j$-coordinates with one common extra weight, so one more parameter. A conic
  base gives one radicand with real zeros. Neither changes the conclusion that the class is thin: dimension $3k+O(1)$ in
  degree $\ge k2^k$.

---

## 3. Iteration

### 3.1 At the level of fields iteration adds nothing

$P$ is a field closed under the rule of Theorem G (and of RS Theorem 1) with coefficients in $P$. Applying the rule again
to roots already drawn is part of the same closure. So "iterate to enlarge the field" can only mean one of three things:
chains of recognitions (§3.2), the field-theoretic reach of towers (§3.3), or reach on curves (§3.4).

### 3.2 Recognition chains [proof-review]

**Corollary R.** RS Theorem 4 uses the degree-8 rule only for the final step: obtaining the $k$ real roots of the recovered
$B$. So let $f$ lie in the RS §6.1 open set of $Y_k$, and suppose the recovered $B$ has $k$ real roots that are in $P$ by any
certified mechanism. Examples: RS Theorem 4 at a lower level, or an RS §5/§6.4 instance. Then every real root of $f$ is in
$P$. The signs $A_i<0$ are handled as in RS §6.2. This needs no total reality of $f$, only real shifts.

This gives classes $Y^{(0)}\supset$ degree $\le8$, and $Y^{(j+1)}$ = members of $Y_{k}$ whose $B$ lies in $Y^{(j)}$. A level-2
member in degree $k_12^{k_1-1}$, with $k_1=k_02^{k_0-1}$, has $2k_0+k_1$ parameters.

**Gap.** Nonemptiness of level 2 is **not proved**. The RS §6.1 open set is Zariski open in the ordered parameters, but its
induction adds each new shift as a *general* point. At level 2 the shifts are the roots of a member of $Y_{k_0}$, so for
$k_1>2k_0$ they are algebraic over the first $2k_0$ of them, and the induction does not apply. A direct check is out of
reach: the degree is $\ge80\cdot2^{79}$. This is a thin class whatever happens, so it is not worth closing for the wall.

### 3.3 Prop. I: iteration produces no new symmetric fields [proof-review], elementary

Let $\alpha$ be real, $K_\alpha$ the Galois closure of $\mathbb Q(\alpha)$, with $\mathrm{Gal}(K_\alpha/\mathbb Q)\cong S_d$ and
$d\ge9$. Take any tower $\mathbb Q=E_0\subset\dots\subset E_r\ni\alpha$ with $E_{j+1}=E_j(\beta_j)$, where $g_j$ is the minimal
polynomial of $\beta_j$ over $E_j$. This covers every $P$-construction, whatever the engine. Let $\tilde E_j$ be the Galois
closure of $E_j$ over $\mathbb Q$. Call step $j$ **generic** if $\mathrm{Gal}(g_j/E_j)$ is $S_N$ or $A_N$ with $N=\deg g_j$,
or is solvable, or $\deg g_j\le8$.

**Prop. I.** (a) Some step $j$ has $A_d$ among the composition factors of $\mathrm{Gal}(g_j/E_j)$. If every step is
generic, this forces $\deg g_j=d$ for some $j$.
(b) Let $j$ be the step after which $K_\alpha\subseteq\tilde E_{j+1}$ first holds. If that step is generic with
$\deg g_j=d$, there are an embedding $\tau$ and a multiquadratic extension $F/\tilde E_j$ with
$K_\alpha F=\mathrm{Spl}(g_j^\tau)F$.

*Proof.* $\tilde E_{j+1}$ is the compositum of $\tilde E_j$ with the splitting fields of the conjugates $g_j^\tau$. Each
$\mathrm{Gal}(\tilde E_j\mathrm{Spl}(g_j^\tau)/\tilde E_j)$ is isomorphic to a **normal** subgroup of
$\mathrm{Gal}(g_j^\tau/E_j^\tau)$, because $\mathrm{Spl}(g_j^\tau)\cap\tilde E_j$ is Galois over $E_j^\tau$. A subdirect
product has its composition factors among those of the factors (the kernel of one projection embeds as a normal subgroup of
the others). The same holds for extensions. So the composition factors of $\mathrm{Gal}(\tilde E_r/\mathbb Q)$ lie among those
of the step groups. $S_d$ is a quotient of it, so $A_d$ is a composition factor of some step group. For generic steps the
factors are $A_N$, cyclic groups, or factors of groups of degree $\le8$, and $A_N\cong A_d$ forces $N=d$ since $d\ge9$. This
proves (a).

For (b), let $\varphi:\mathrm{Gal}(\tilde E_{j+1}/\mathbb Q)\to S_d$ be the restriction to $K_\alpha$. The image of
$T=\mathrm{Gal}(\tilde E_{j+1}/\tilde E_j)$ is normal and, by the choice of $j$, contains $A_d$. Here $T$ is a subdirect
product of groups $M_\tau\in\{1,A_d,S_d\}$. Its perfect core $T^{(\infty)}$ is a subdirect product of copies of $A_d$, hence
a product of diagonal blocks. $T/T^{(\infty)}$ is an elementary abelian 2-group; let $F$ be the fixed field of $T^{(\infty)}$.
$\varphi(T^{(\infty)})=A_d$ kills all blocks but one, $\mathcal B$. For $\tau$ in $\mathcal B$, the projection to the
$\tau$-coordinate has the same kernel (the other blocks). So $K_\alpha F$ and $\mathrm{Spl}(g_j^\tau)F$ are fixed by the same
subgroup. $\square$

**Reading.** For RS/Theorem G steps the generic degrees are $k2^{k-1}$, $k2^k$, $(k+3)2^k$ and $(m-1)2^{m-2}$. By Cor. S3 the
wall needs targets of every degree $d\ge m$. For $d$ outside these sequences every reaching tower contains a **special** step:
a member whose group over its base has $A_d$ as a composition factor without being $S_d$ or $A_d$ on $d$ points, for example a
member whose norm factors over $E_j$. Even for $d$ in the sequences, (b) says the target *is* a step field up to twist. So a
member over a reached field must have the target's root field. Producing either is a point on a Tschirnhaus-type incidence
variety over a field in $P$. That is the (B-ar) break point. Its certificate form is Ampleness Lemma 2: a relation over $P$
at the target forces the target into $P$. **Iteration supplies no mechanism of its own.** (Compare Wall-Loop3's first-$A_D$-step
lemma, which uses sections. Prop. I uses composition factors because the target is a quotient.)

### 3.4 Prop. Q: higher-dimensional reciprocal varieties dominate no curves of positive genus [proof-review]

Take $r\ge3$ and $m\ge r+1$ linear forms on $\mathbb P^r$, every $r+1$ independent. Let $S_r=\{(w_i^2)\in L(\mathbb P^r)\}\subset\mathbb P^{m-1}$
(a smooth complete intersection of $m-r-1$ quadrics) and $V=S_r\cap\{\sum_ic_i\prod_{j\ne i}w_j=0\}$ with general $c$. This is
the projective form of the several-variable density in RS §1.

**Prop. Q.** $V$ admits no dominant rational map to a curve of positive genus.

*Proof.* A dominant map from $V$ restricts to a dominant map on the section over a general $\mathbb P^3\subset\mathbb P^r$, which is the
same construction with $r=3$. So take $r=3$. By Bertini $V$ is smooth off the base locus, where at least two $w$ vanish. Where
exactly two vanish, the differential $c_jw_i+c_iw_j$ is nonzero on $T S_3$ (RS Theorem 3). At most three vanish at once, and
there the equation is $\mathrm{unit}\cdot(c_1u_2u_3+c_2u_1u_3+c_3u_1u_2)+\dots$ in local coordinates $u_i=w_i$. That is a
nondegenerate quadric (determinant $2c_1c_2c_3$), i.e. an ordinary double point. So $V$ is a nodal, hence normal, complete
intersection surface with $h^1(\mathcal O_V)=0$ (Koszul), and its resolution $\tilde V$ has $q=0$ because nodes are rational. A
dominant map $\tilde V\dashrightarrow C$ with $g(C)\ge1$ is a morphism, and pullback of 1-forms would give $q\ge g$.
$\square$

So, for the (MS-C) side, reciprocal varieties put $P$-points by domination only on the curves (6) of RS §3 and on the curves
those curves dominate.

---

## 4. Descent on $S_f$ is the wall target

### 4.1 Theorem D [proof-review]

Let $f\in\mathbb Q[X]$ be totally real, irreducible, of degree $D\ge9$ with roots $\alpha_j$. Let $S_f$ be the form surface
([Certificate](Wall-Offset-Certificate.md) §3) with slots $\ell_j(Q)=Q(\alpha_j)$. This is RS §3's surface with $m=D$
**conjugate** slots: every three are independent, since no three $\ell_j$ are concurrent. For $c\in P[X]/(f)$ with all
$c(\alpha_j)\ne0$, let
$$
\Gamma_{f,c}=\{[w]\in S_f:\ \textstyle\sum_jc(\alpha_j)\prod_{i\ne j}w_i=0\},
$$
defined over $P$ because the section is $N(w)\operatorname{Tr}(c/w)$. Consider:

> **(D2)$_{f,c}$** Every real point of $\Gamma_{f,c}$ lying over a $P$-line of forms and over the positive definite region is a
> $P$-point of $S_f$.

**Theorem D.** (D2)$_{f,c}$ for one $c$ $\Rightarrow$ all roots of $f$ lie in $P$ $\Rightarrow$ (D2)$_{f,c}$ for every $c$.

*Proof.* Suppose all roots are in $P$. Then the slots are individually defined over $P$, and RS Theorem 3 applies verbatim.

Conversely, suppose (D2)$_{f,c}$. On the open convex positive definite region $U$ of the plane of forms all $Q(\alpha_j)>0$,
so the fibre points are real. For a sign vector $\varepsilon$ put
$\Psi_\varepsilon(Q)=\sum_j\varepsilon_jc(\alpha_j)/\sqrt{Q(\alpha_j)}$, which is real analytic on $U$. Choose $\varepsilon$ with
$\varepsilon_1c(\alpha_1)>0>\varepsilon_2c(\alpha_2)$. Then $\Psi_\varepsilon$ is positive near $(X-\alpha_1)^2+\delta$ and negative
near $(X-\alpha_2)^2+\delta$ for small $\delta$. A sign-changing analytic function on a connected planar domain has a zero set of
dimension one, so it contains an analytic arc $A\subset U$. Each $Q\in A$ carries the real point of $\Gamma_{f,c}$ with signs
$\varepsilon$. Take a $P$-pencil of lines whose centre is off any line containing $A$. Its lines with $P$-slopes meet $A$ in
infinitely many distinct forms. By (D2) the corresponding points are $P$-points of $S_f$ with distinct positive definite forms.
Certificate Theorem P(a) then puts
every real root in $P$, and $f$ is totally real. $\square$

**Consequence.** (D2) for all totally real $S_D$ targets with $D\ge m$ is equivalent to $P=\mathbb R_{\rm alg}$ (Theorem S′,
Cor. S3). The suggestion in PLAN-wall §0.3 ("descending the drawing on (6) when the individual forms are conjugate") and the
IDEAS lead ("draw the real trace-zero point from the unordered data") are **the wall target, not a smaller step**. By the
reformulation gate (PLAN §0.1) they should not be scheduled as intermediate targets.

There is a weaker statement: **(D1)** the line parameter $t^*$ of such a real point lies in $P$. It does not give a certificate,
because $Q_{t^*}(\alpha_j)$ need not be a square in $P(\alpha_j)$. It is not known to imply anything.

### 4.2 Prop. K: the conjugate sum is not a tower function [proof-review]

Let $Q_t=Q_0+tQ_1$ be a $P$-line of forms in general position, so that the zeros $t_j=-Q_0(\alpha_j)/Q_1(\alpha_j)$ are
distinct. Assume some root of $f$ is not in $P$, which is the only open case. Then the splitting field of $f$ over $P$ is
not a 2-extension. Indeed $P(i)$ is quadratically closed (Certificate Lemma 2.1, since $P$ is closed under positive square
roots), so every 2-extension of $P$ lies in $P(i)$, whose real part is $P$. Let
$$
\Phi_\varepsilon(t)=\sum_j\varepsilon_j\frac{c(\alpha_j)}{\sqrt{Q_t(\alpha_j)}} .
$$

**Prop. K.** $\Phi_\varepsilon$ lies in no field obtained from $P(t)$ by successive quadratic extensions. In particular it is
not a $P$-rational function of the coordinates of finitely many towers. Here the bases may be conics, the cubic Bézier family
or power laws $y=x^{(2^e+1)/2^e}$, and the slope parameters may be obtained from $t$ by $P$-rational maps and square roots.
RS's substitution $t=\sqrt{(x-A)/(B-x)}$ is of this kind.

*Proof.* Suppose $\Phi_\varepsilon\in E$, where $E$ is an iterated quadratic extension of $P(t)$, and let $\tilde E$ be the Galois
closure of $E$ over $P(t)$. Then $\mathrm{Gal}(\tilde E/P(t))$ is a 2-group, so the constant field of $\tilde E$ is a
2-extension of $P$.

Over $\bar P(t)$ the classes of the $Q_t(\alpha_j)$ are independent (distinct simple zeros $t_j$). The $1/\sqrt{Q_t(\alpha_j)}$
are linearly independent over $\bar P(t)$. Let $M'$ be the splitting field over $P(t)$ of
$\prod_j(Y^2-Q_t(\alpha_j))\in P(t)[Y]$. It contains $\Phi_\varepsilon$ and its $P(t)$-conjugates, which are all the
$\Phi_{\varepsilon'}$ (with roots permuted). An element of $\mathrm{Gal}(M'/P(t))$ that fixes every $\Phi_{\varepsilon'}$ must, by
the independence, fix every $\alpha_j$ and every radical. So the Galois closure of $P(t)(\Phi_\varepsilon)$ is $M'$, and
$M'\subseteq\tilde E$. Now $M'$ contains the $Q_t(\alpha_j)=Q_0(\alpha_j)+tQ_1(\alpha_j)$. These are distinct linear functions of
$t$ permuted by $\mathrm{Gal}(\bar P/P)$, so $P(t)(Q_t(\alpha_j))=P(\alpha_j)(t)$. The constant field of $\tilde E$ is Galois over
$P$ with group a quotient of a 2-group. It would contain the splitting field of $f$ over $P$, which is not a 2-extension.
Contradiction.

Tower coordinates lie in such fields: support functions are sums of square roots of $P$-forms in the slope, conics add one
square root, and the listed bases are polynomial or radical of 2-power index in the slope. $\square$

**Scope.** This excludes drawing $\Phi_\varepsilon$ as a function, which is how RS Theorem 1 works. It does not exclude
reaching $t^*$ by crossings among curves whose parameters are related algebraically and not by square roots, or by other
primitives. Theorem D says any such success is a full wall success for $f$.

---

## 5. The one wall-relevant use left: reciprocal domination of curves on $S_f$

By Certificate Theorem P(a), $n-2$ distinct positive definite $P$-points of $S_f$ draw the target. Offset Gonality Theorem 1
($D\ge28$) excludes every curve on $S_f$ of gonality $\le D$ except the sign lines. The earlier route needed $P$-points coming
from low $P$-gonality (Certificate §5), and that route is closed by this theorem. RS supplies $P$-points by a different
mechanism, with **no** gonality bound.

> **(RD$_f$)** There are a field $F\subset P$ over which the roots of $f$ keep group $\supseteq A_D$, split forms
> $L_1,\dots,L_m$ and weights over $F$, a component $\Gamma'$ of the curve (6), and a nonconstant $F$-morphism
> $\psi:\Gamma'\to S_f$. Moreover $\psi(\Gamma'(\mathbb R))$ meets the positive definite region in an arc.

Then RS Theorem 3 makes $\Gamma'(P)$ dense, its image gives infinitely many distinct positive definite certificates, and
Theorem P(a) puts the roots of $f$ in $P$. Since $\mathrm{gon}(\psi(\Gamma'))\le\mathrm{gon}(\Gamma')$, Offset Gonality
forces $\mathrm{gon}(\Gamma')>D$. That needs $m\ge\log_2D+O(1)$ slots: the RS §3 projection gives
$\mathrm{gon}\le(m-1)2^{m-2}$, and the lower bound $(m-1)2^{m-4}$ suffices once it exceeds $D$.

- The restriction to $F$ retaining $A_D$ matters. Over $P$, or over $\tilde E$ (which contains the splitting field once
  the roots are in $P$), the statement is trivially equivalent to the target, as in Theorem D.
- By Certificate Lemma 3.3, $\psi(\Gamma')$ is sign-free or sign-stable. In the sign-free case $\Gamma'$ maps to a plane curve
  of even contact with all $D$ conjugate lines $\ell_j$.
- Not attempted. It is a new class of curves on $S_f$ that none of the existing no-go theorems (G0, L, BDELU, Gonality,
  Towers) covers. A first test would be a no-go: show that a split reciprocal curve over $F$ cannot map onto a sign-free curve
  of even contact with conjugate lines. A cue that it may fail: on $\Gamma'$ even contact comes for free only along
  its own $F$-rational slots, and Prop. K blocks building it along conjugate ones by drawing.

---

## 6. Verification

`notes/algebraic/scripts/WALL_reciprocal_towers.py` (Python 3, python-flint, sympy), about 2 s. It checks degree, leading
coefficient, squarefreeness, irreducibility, the $S_N$ Frobenius certificates, the witness identities of Theorem G(c) modulo
$G$ with exact derivatives by dual numbers, real root counts, and the Jacobian ranks of (e). It prints `All checks passed.`

## 7. Changes to the wall map

| Node | Before | After |
|---|---|---|
| RS forward class | RS (4), $2k$ parameters in degree $k2^{k-1}$ | Theorem G: the full Lemma 1 class, $3k+2$ parameters in degree $(k+3)2^k$, $S_N$, witnesses from derivatives. Still thin |
| RS Theorem 4, "$k\le8$" | degree-8 rule for $B$ | Corollary R: any certified mechanism for $B$. Level-2 nonemptiness open (§3.2) |
| "Iterate RS" | untested | Prop. I: generic steps give no new symmetric fields; new ones need special members, i.e. arithmetic points (B-ar). Prop. Q: no curves of positive genus from dimension $\ge2$ |
| PLAN §0.3 / IDEAS: descent on conjugate slots | proposed as the larger positive target | Theorem D: **equivalent to the wall target**. Prop. K: not drawable as a function by towers |
| Curves on $S_f$ of gonality $>D$ | only no-go theorems | new open node (RD$_f$), reciprocal domination over constants retaining $A_D$ |
