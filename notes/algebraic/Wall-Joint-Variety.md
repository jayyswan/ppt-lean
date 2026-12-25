# Wall — the joint generator–helper variety is of general type

Claude Code, 2026-12-21. Front 4 (offset line, PLAN-wall §0.3 and §4). Status: **[proof-review]** for the geometry
(§§2–4); every numerical inequality is **[exact]** in `scripts/WALL_joint_variety.py` (about 6 s, needs scipy for
the search; each certificate it reports is re-checked in rational arithmetic).

## 0. Relevance gate

**Uniform statement.** The open positive step of [Elliptic Shifts](Wall-Elliptic-Shifts.md) asks for a generator $Y$
of the given totally real $S_n$ field $K$ such that $Y+z_j$ is a square for the three rational shifts
$z\in\{0,A,B\}$ and, up to a scalar from $J$, for the $k=n-5$ conjugates $t_j$ of a helper. The helper field
$J$ is chosen along with $Y$ (PLAN-wall §4: "vary the generator together with the helper"). For every input
these solutions are the rational points of one fixed variety, twisted by $K$ (§1). The question decided here is
uniform in $n$: **what is the Kodaira dimension of that variety and of its variants?**

**Outcomes.**
- If it is not of general type (uniruled, or fibred by abelian varieties as Theorem 1 of Elliptic Shifts uses
  for three shifts), a covering family of solutions can exist. Rank growth on such a family is a candidate
  mechanism for the missing forms.
- If it is of general type, no covering family of rational curves, curves of genus $\le1$ or abelian varieties
  exists, over any field. Solutions must then be sporadic or lie in a proper special subvariety. That is a
  no-go for family constructions, with scope (§5).

The descent reading is not new. $\chi_d$ is the $(x-T)$-descent image of the helper point on a hyperelliptic
curve (Certificate Remark 2.4, Kummer "arithmetic reading"). Nothing below uses descent.

## 1. Setup

For $n$ rows and $m$ columns let
$$
X_{n,m}:\quad w_{ij}^2=Y_i+z_j\qquad(1\le i\le n,\ 1\le j\le m),
$$
taken projectively in $(Y,z,w)$ with $(Y,z)$ modulo the common shift $(1,-1)$. So $X_{n,m}\subset\mathbb P^{nm-1}_w$
is a complete intersection of $(n-1)(m-1)$ quadrics, of dimension $n+m-2$. It is the
$(\mathbb Z/2)^{nm}/\langle\mathbf 1\rangle$ Kummer cover of $\mathbb P(V)$, $V=(\mathbb Q^n\oplus\mathbb Q^m)/\langle(1,-1)\rangle$, branched
along the graphic arrangement of $K_{n,m}$ (hyperplanes $H_{ij}=\{Y_i+z_j=0\}$). Degrees are in $w$-units: a
$w$-hyperplane has degree 1 and $H_{ij}$ has degree 2. Then
$$
K_{X_{n,m}}=\mathcal O\big(d\big),\qquad d=(n-2)(m-2)-2. \tag{1.1}
$$

**Twists.** Let the columns split into $r_0$ rational columns and $k$ helper columns, $m=r_0+k$. Fix a degree-$n$
field $K$ and a degree-$k$ field $J$. Rational points of the twist of $X_{n,m}$ by $(K,J)$ are tuples with $Y\in K$,
$z_1,\dots,z_{r_0}\in\mathbb Q$, $t\in J$, and $w\in K$ resp. $K\otimes J$ with all $Y+z_j$ squares. Four variants
are relevant.

| variety | rational points | Elliptic Shifts reading |
| --- | --- | --- |
| $X_{n,m}$ (twisted by $K,J$) | honest squares, $K$ and $J$ fixed | fixed helper field |
| $X_{n,m}/S_k$ (twisted by $K$) | honest squares, $J$ any degree-$k$ field | helper varies |
| $X_{n,m}/N_h$ | helper columns square up to a scalar of $J$ | the projective witness $Y+t\in J^\times F^{\times2}$ |
| $X_{n,m}/(N_h\rtimes S_k)$ | the same, $J$ varying | **the open step itself** |

$N_h\cong(\mathbb Z/2)^k$ changes the signs of the helper columns. A point of $X/N_h$ lifts to the twist of $X$
by the square classes of the scalar, so its rational points are exactly the projective witnesses. Elliptic Shifts
§5 shows that a projective witness suffices in both parities. Kodaira dimension is geometric, so the twist by
$K$ plays no role in §§2–4.

**Fibrations.** Forgetting row $n$ gives $X_{n,m}\dashrightarrow X_{n-1,m}$. Its general fibre is the curve
$C_z:\ w_j^2=Y+z_j$ ($j\le m$), of genus $1+2^{m-2}(m-3)$, which is $\ge2$ iff $m\ge4$. Forgetting a column gives
$X_{n,m}\dashrightarrow X_{n,m-1}$ with fibre $C_Y:\ w_i^2=Y_i+z$, of genus $g(C_Y)=1+2^{n-2}(n-3)$. For a helper
column of $X/N_h$ the fibre is $D_Y=C_Y/\pm$, a complete intersection of $n-2$ quadrics in $\mathbb P^{n-1}$ of
genus $g(D_Y)=1+2^{n-3}(n-4)$. All of these fibres are connected (Kummer covers with independent characters).

## 2. Discrepancies and the bigness test

**2.1 Wonderful model.** The building set consists of the irreducible flats. For the graphic arrangement these are
$L_{A,B}=\{Y_i+z_j=0:\ i\in A,\ j\in B\}$, with $a=|A|\ge1$, $b=|B|\ge1$, $(a,b)\ne(1,1)$, of codimension $a+b-1$.
Let $\beta:\widetilde B\to\mathbb P(V)$ be the De Concini–Procesi model. Then $K_{\widetilde B}=\beta^*K+\sum(a+b-2)E_F$,
and $\beta^*H_{ij}=\widetilde H_{ij}+\sum_{F\subseteq H_{ij}}E_F$; the total transform of the arrangement is snc.

**2.2 The cover.** Let $\widetilde X$ be the normalisation of $\widetilde B$ in the function field of the cover. The local
monodromy around $E_F$ is $\mathbf 1_{A\times B}$. It is nonzero in $(\mathbb Z/2)^{nm}/\langle\mathbf 1\rangle$ for every proper
flat, so $E_F$ is branched. Locally $\widetilde X$ is $\mathbb C^r/G_0$, with $G_0\subset(\mathbb Z/2)^r$ the kernel of the monodromy map
acting by signs. A nonzero element of $G_0$ has support $\ge2$, because no branch component has zero monodromy.
Its age is $|{\rm supp}|/2\ge1$ and it is not a reflection. By Reid–Tai **$\widetilde X$ has canonical singularities**.
Hurwitz gives $K_{\widetilde X}=\pi^*(K_{\widetilde B}+\tfrac12\sum D)$. Over a flat with $\pi^*E_F=2\widetilde E_F$ the coefficient of
$\widetilde E_F$ is $2(a+b-2)-(ab-1)$:
$$
K_{\widetilde X}=\beta^*\mathcal O(d)-\sum_F e_F\,\widetilde E_F,\qquad e_F=(a-2)(b-2)-1. \tag{2.1}
$$
Check: with no flats this is (1.1).

**2.3 Lemma (test divisor).** Let $D$ be an effective $\mathbb Q$-divisor on $X$ with $D\equiv d\,h$. Suppose that
${\rm ord}_{\widetilde E_F}(D)\ge t\,e_F$ for every $F$ with $e_F>0$, for some $t>1$. Then $K_{\widetilde X}$ is big, so $X_{n,m}$ is of
general type.

*Proof.* $K_{\widetilde X}=\tfrac1t\big(\beta^*D-\sum te_F\widetilde E_F\big)+(1-\tfrac1t)\beta^*\mathcal O(d)+\sum_{e_F<0}|e_F|\widetilde E_F$.
The first and last terms are effective and the middle term is big. Canonical singularities let pluricanonical
forms extend to a resolution. $\square$

**Multiplicities used.** For $f$ in the $\nu$-th power of the ideal $I_F=(w_{ij}:i\in A,j\in B)$ we have ${\rm ord}_{\widetilde E_F}f\ge\nu$,
since ${\rm ord}\,w_{ij}=\tfrac12{\rm ord}(Y_i+z_j)\ge1$. Hence:
- $w_{ij}$ has order 1 when $(i,j)\in A\times B$;
- $Y_i-Y_{i'}=w_{ij}^2-w_{i'j}^2$ has order 2 when $i,i'\in A$, using any $j\in B$;
- $z_j-z_l$ has order 2 when $j,l\in B$;
- $w_{ij}-w_{il}$ has order 1 when $i\in A$ and $j,l\in B$.

## 3. Theorem B: fixed fields

**Theorem B [proof-review].** $X_{n,m}$ is of general type **if and only if** $\min(n,m)\ge4$.

*Proof.* *Base case $X_{4,4}$.* Here $d=2$. Take
$D=\tfrac1{12}\sum_{i<i'}(Y_i-Y_{i'})+\tfrac1{12}\sum_{j<l}(z_j-z_l)$, of degree $\tfrac1{12}(12+12)=2$. Its order along $\widetilde E_{A,B}$ is
$\tfrac1{12}\big(a(a-1)+b(b-1)\big)$. The only flats with $e_F>0$ are $(a,b)=(3,4),(4,3)$, where $e=1$ and the order
is $\tfrac{18}{12}$. So $t=\tfrac32$ and Lemma 2.3 applies [exact: `x44_certificate`].

*Induction.* Suppose $X_{n-1,m}$ is of general type and $m\ge4$. The row-forgetting map has connected general
fibre $C_z$ of genus $\ge2$, and its base is of general type. Viehweg's theorem (Iitaka's $C_{n,m}$ over a base of
general type), or Kollár's (fibres of general type), gives $\kappa(X_{n,m})\ge1+\dim X_{n-1,m}=\dim X_{n,m}$. The two
indices play symmetric roles, so all $n,m\ge4$ follow from $X_{4,4}$.

*Converse.* For $m=3$ the curve $C_z$ has genus 1. The map to the $z$-line has fibres isogenous to $E_z^n$, so
$\kappa\le1<\dim$ by easy addition. This is the abelian fibration behind Elliptic Shifts Theorem 1. For $m\le2$ the
variety is rational. $\square$

As a consistency check, a direct certificate (Lemma 2.3, LP over the families of §2) exists for every
$4\le n,m\le16$, and the LP optimum for $m=3$ is exactly 1 [exact / LP]. The earlier uniform-weight criterion
($m-2<2(n-2)$ and $n-2<2(m-2)$) is superseded.

**Theorem B$^{\rm proj}$ [proof-review].** Suppose $r_0+k\ge4$, $k\ge1$ and $n\ge4$. Then $X_{n,m}/N_h$ (helper columns
up to scalar) is of general type iff $n\ge5$.

*Proof.* On $X/N_h$ the monodromy around $E_F$ is trivial iff $\mathbf 1_{A\times B}\in\langle\mathbf 1,c_j\ (j\text{ helper})\rangle$. That
happens iff $A$ is all rows and $B$ either avoids the rational columns or contains all of them. For these flats
$\pi^*E_F=\widetilde E_F$, so the required order in the units of §2 is $(a-2)(b-2)$ instead of $e_F$. Reid–Tai still applies,
since only branched components enter $G_0$.

The base cases are $n=5$ with $(r_0,k)\in\{(0,4),(1,3),(2,2),(3,1)\}$, all certified exactly. The case $(4,0)$ is
Theorem B. For the induction, first forget rows down to $n=5$; this needs $m\ge4$. Then forget helper columns
(fibre $D_Y$, genus 5 at $n=5$) and rational columns (fibre $C_Y$) down to $m=4$.

For $n=4$, $D_Y$ is elliptic. The map forgetting the helper columns then has fibres isogenous to a product of
elliptic curves, so the variety is not of general type. $\square$

## 4. Theorem C: varying helper field

Let $G\subseteq S_k$ (or $N_h\rtimes S_k$) act on the helper columns. In the ordinary case the only divisors fixed
pointwise are $R^+_{jl}=\{w_{\cdot j}=w_{\cdot l}\}$. In the projective case $R^-_{jl}=\{w_{\cdot j}=-w_{\cdot l}\}$ is also fixed,
with the same image. An exceptional divisor is never fixed pointwise by an element of $S_k$, because a
transposition never acts as a scalar on a normal space. The elements $c_jc_l$ that do act as scalars are already
accounted for by "unbranched" in §3.

At a general point of a fixed locus, an element with cycle type $(\ell_c)$ has age $\sum(\ell_c-1)/2$. The age is
$\ge1$ except for transpositions, which are the reflections.

**Lemma 4.1 [proof-review].** $K_{X/G}$ is big as soon as Lemma 2.3 holds with, in addition, order $\ge t$ along every
$R^\pm_{jl}$. The quotient has canonical singularities.

**Audit point.** The age check at points of $\widetilde X$ over the exceptional locus, where the $S_k$- and Kummer
stabilisers mix, is written only at general points of each fixed locus. This step needs an independent check.

Ramification is paid for with $\Delta_h=\prod_{j<l}(z_j-z_l)$ (order 1 on $R^\pm$) and the one-row Vandermonde
$\prod_{j<l}(w_{ij}-w_{il})$ (order 1 on $R^+$; after averaging over $N_h$, order $\tfrac12$ on each of $R^\pm$). Row
induction (§3) works unchanged for $X_{n,m}/G$, because $G$ acts freely on the general point of the base. Hence:

**Theorem C [proof-review; base cases exact].** $X_{n,r_0+k}/S_k$ is of general type for all $n\ge n_0(r_0,k)$.
$X_{n,r_0+k}/(N_h\rtimes S_k)$ is of general type for all $n\ge n_0^{\rm proj}(r_0,k)$. The thresholds are:

| $k$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $n_0(3,k)$ | 5 | 6 | 7 | 8 | 9 | 11 | 13 | 15 | 17 | 18 | 20 |
| $n_0(1,k)$ | – | 6 | 7 | 8 | 10 | 11 | 13 | 15 | 17 | 19 | 21 |
| $n_0(0,k)$ | – | – | 7 | 8 | 10 | 12 | 13 | 15 | 17 | 19 | 21 |
| $n_0^{\rm proj}(r_0,k)$, each $r_0\in\{0,1,3\}$ where $r_0+k\ge4$ | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 |

The projective threshold is $2k+3$ in every listed case; a proof for all $k$ is open (no uniform certificate is written). In particular, for helpers of degree $k\le8$ (the range
drawable without a smaller readout):
- with honest squares, the varying-helper variety is of general type for **every $n\ge13$**;
- with projective witnesses, for **every $n\ge19$**.

**Upper side [proof-review].** Over the $Y$-space, $X/S_k$ has fibres
$C_Y^{r_0}\times{\rm Sym}^kC_Y$. For $k\ge g+1$ the general effective divisor moves in a pencil, so ${\rm Sym}^kC_Y$ is
uniruled. Hence $X/S_k$ is uniruled for $k\ge g(C_Y)+1$, and $X/(N_h\rtimes S_k)$ is uniruled for $k\ge g(D_Y)+1$.
For a fixed generator these are the helpers of huge degree that Frey's bound allows.

**The Elliptic Shifts parameters are not covered.**
- With honest squares and $(r_0,k)=(3,n-5)$, the variety is certified only for $9\le n\le13$. The $n=9$ variant
  $(1,5)$ is also certified.
- In the projective case (the open step itself) the LP optimum is $<1$ for every $9\le n\le20$, and decreasing:
  0.971 at $n=9$, 0.899 at $n=20$.
- $k=n-5$ lies strictly between the certified range $k\le(n-3)/2$ and the uniruled range $k>g(D_Y)$.

## 5. Consequences and scope

**Corollary 5.1 (unconditional).** Let $n,m\ge4$, or let $n\ge5$ in the projective case. Fix the generator field $K$
and the helper field $J$, or let the helper vary with $k$ in the range of Theorem C. Then no family of solutions
parametrised by a rational variety, a curve of genus $\le1$ or an abelian variety is Zariski dense in the solution
variety. A dominant generically finite map from a fibration in such varieties would have a total space of general
type, which easy addition forbids.

In particular, the mechanism of Elliptic Shifts Theorem 1 (rank growth on the abelian fibration of $X_{n,3}$)
**does not extend to a fourth form**: rational or helper, honest or projective, with a fixed helper field. The
same holds with the helper field varying, for $k\le12$ and $n\ge n_0$ of the table: in particular $n\ge2k+3$ projective,
and every $k\le8$ once $n\ge13$ honest.

**Corollary 5.2 [proof-review; input: OpenAI's strong Bombieri–Lang, unrefereed].** In the same ranges, the solutions for a
fixed number field $K$ lie in a proper closed subset of the solution variety, and all but finitely many lie in the union of
its positive-dimensional subvarieties not of general type. This does not exclude a solution for every $K$. It is recorded
as a reduction, not as a negative result about the wall.

*Relabelled 2026-12-25; before that, `[conditional on Bombieri–Lang]`.* The hypothesis is now OpenAI's Theorem C(i)
("Vojta's conjecture and strong Bombieri–Lang", Dec 11 2026; finitely generated base fields). Apply it to a projective
model of $X/S_k$ or $X/(N_h\rtimes S_k)$: general type is a birational property, and the solutions lie in a dense open
subset. Limits: one fixed number field at a time, no uniformity in $K$, nothing over $P$ (not finitely generated), the
special set is not identified and nothing is effective. The OpenAI proof has not been audited here; if it fails, this
corollary reverts to conditional.

**Scope.**
- These are statements about families. Sporadic points and points on a proper special subvariety are untouched.
  So the wall status is unchanged: no root is acquired and no route is closed.
- Not treated: the §6 route of Elliptic Shifts (two orbits whose characters agree). Its variety also quotients by
  row scalars, which makes every flat with $B$ = all columns unbranched. A two-orbit LP is the direct extension.
- The varying-generator-field quotient by $S_n$ is not treated either. The test divisors used here cannot pay for
  row ramification, with LP optima near 0.8. For existence for each $K$ the fixed-$K$ statements are the
  relevant ones.

## 6. Break point and next target

**Break point.** In the window $(n-3)/2<k\le g(D_Y)$, which contains $k=n-5$, the polynomial test divisors cannot
pay for the ramification. Every family used costs at least 1 in $w$-degree per helper pair. The fibrewise budget on
${\rm Sym}^kD_Y$ is about $n$ per column (the degree of $K_{D_Y}$ in $w$-units is $n-4$), and the flats near the vertex take nearly all of it. Numerically, $R^\pm_{jl}$
is one of $2^n$ components of $\{z_j=z_l\}$, so a divisor of degree $\ll1$ per pair could exist. But it would have
to be a relative theta-type divisor on the Jacobian family of $D_Y$ over the $Y$-space, not a polynomial in $w$.

This break is strictly smaller than the starting target. The starting target was a global square for every input.
The new question is purely geometric and unconditional: is $X_{n,n-2}/(N_h\rtimes S_{n-5})$ of general type, and
what is its special locus?

**Next targets, in order.**
1. A relative-theta certificate on ${\rm Sym}^k$ of the family $D_Y\to\mathbb P^{n-2}_Y$ combined with the flat conditions of §2.
   This would decide Theorem C at $k=n-5$.
2. Audit the canonical-singularity step of Lemma 4.1 over the exceptional locus.
3. The companion to Corollary 5.2 (it identifies the special set that the strong form leaves unspecified): classify the curves of genus $\le1$ on $X_{n,4}$ (the fourth rational
   shift) off the degenerate locus $\{Y_i=Y_{i'}\}\cup\{z_j=z_l\}\cup\bigcup H_{ij}$. This is the analogue of G0
   (Certificate) for the joint variety. A curve family found there would be a candidate mechanism. A proof that none
   exists would turn Corollary 5.1 into hyperbolicity modulo degenerations.
