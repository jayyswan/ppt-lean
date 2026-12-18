# Wall-Members: one member per family suffices, and member selection is not a middle ground

2026-12-18, Claude Code (Opus 5.5). This note follows `Wall-Sym.md` §4.2 and IDEAS Lead S ("use the freedom in S′(4)"). It is a
write-first session with paper proofs only. No computation was run: every statement below concerns all families, all
curves, or a whole class of proofs, and no instance could change its status. Two web searches (Taylor's question on
$\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}$; real superposition / real casus irreducibilis for trinomials) found no new source.

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* Theorem S′(4) says that $F$ is real closed iff every $S_d$-family over $\mathbb Q$ with a totally
  real fibre has *infinitely many* rational members with a root in $F$. Lead S asked two things. Is "infinitely many,
  chosen by the proof" a proof shape strictly between L1 (uniform in the member, conditionally excluded by RD) and the
  pointwise wall? And does the generic-point transfer of `Wall-Arith.md` Thm 1 still exclude such proofs?
- (ii) *Outcomes.*
  - If member selection escapes the transfer, it is a new live proof class. It goes on the wall map next to L2-arithmetic.
  - If it does not escape, the "freedom in S′(4)" leaves the map, and Lead S's Next is closed with a scoped negative.
- **Outcome: it does not escape.**
  - Theorem S″: "infinitely many" can be weakened to "**one**". The quantifier was cosmetic.
  - Lemma R: every curve with a real point is the root curve of such a family, with its zero fibre on any chosen real
    oval.
  - Theorem R: a member-selection proof that works over a generic base proves $\mathrm{RD}(n)\le1$.
  - So the freedom in S′(4) is exactly the freedom that (MS-C) already has: choosing *which* $F$-point to produce. It is not
    a new layer between L1 and the pointwise wall.

---

## 0. Notation

- $K\subseteq\mathbb R$ is a field (any; it is dense in $\mathbb R$ because it contains $\mathbb Q$). $F\supseteq K$, $F\subseteq\mathbb R$, is closed under
  real roots of trinomials (for example $F=\mathcal T_M(K)$, `Wall-Arith.md` §0).
- $\mathcal H_K$ is the set of $h\in K[T,Y]$ that are monic in $Y$ of degree $d$, such that:
  - (1a) $h(0,Y)$ has $d$ distinct real roots;
  - (1b) $\mathrm{Gal}(h,K(T))\cong\mathrm{Gal}(h,\overline K(T))\cong S_d$. In particular $h$ is absolutely irreducible.

  For $K=\mathbb Q$ this is the set $\{h:(h,1)\in\mathcal H\}$ of `Wall-Sym.md` §0.
- A **member** of $h$ is $h(a,Y)$ with $a\in K$, $|a|\le1$. It is **hit** by $F$ if it has a root in $F$.
- For $h\in\mathcal H_K$, fix $\delta_h\in(0,1]$ such that $h(t,Y)$ has $d$ distinct real roots for all real $|t|<\delta_h$. It exists
  by continuity of simple real roots.
- $X_h$ is the smooth projective model of $\{h=0\}$. A hit member $h(a,Y)$ with root $b\in F$ gives the point $(a,b)$ of the
  plane model with coordinates in $F$. Off the finitely many singular points of the plane model, this is a point of $X_h(F)$.

---

## 1. Theorem S″: one member per family `[proof-review]`

**Lemma 1.1 (quadratic reparametrisation).** Let $h\in\mathcal H_K$, let $t_0\in K$ with $|t_0|<\delta_h$ and $\mathrm{disc}_Yh(t_0,Y)\ne0$,
and let $\varepsilon\in K$ with $0<\varepsilon$ and $t_0+\varepsilon<\delta_h$. Put $\psi(s)=t_0+\varepsilon s^2$ and $h'(s,Y)=h(\psi(s),Y)$. Then
$h'\in\mathcal H_K$. Every member of $h'$ is a member $h(\psi(a),Y)$ of $h$ with $\psi(a)\in[t_0,t_0+\varepsilon]$.

*Proof.*
- (1a) $h'(0,Y)=h(t_0,Y)$, and $|t_0|<\delta_h$.
- (1b) Let $\Omega$ be the splitting field of $h$ over $\overline K(T)$, with group $S_d$. Its only quadratic subextension is
  $\overline K(T)(\sqrt{\Delta})$, where $\Delta=\mathrm{disc}_Yh$, and that subextension is unramified over $T=t_0$ because
  $\Delta(t_0)\ne0$. The quadratic extension $\overline K(s)/\overline K(T)$ is ramified over $T=t_0$. So $\overline K(s)\not\subseteq\Omega$.
  - $\overline K(s)$ is a quadratic extension, so $\overline K(s)\cap\Omega=\overline K(T)$.
  - Hence $\mathrm{Gal}(\Omega(s)/\overline K(s))\cong S_d$, so the geometric group of $h'$ is $S_d$.
  - The arithmetic group lies between the geometric group and $S_d$, so it is $S_d$ too.
- *Members.* For $a\in K$ with $|a|\le1$: $\psi(a)\in[t_0,t_0+\varepsilon]\subset(-\delta_h,\delta_h)\subset[-1,1]$. $\square$

**Theorem S″.** Let $F\subseteq\mathbb R_{\rm alg}$ be closed under real roots of trinomials. The following are equivalent:
1. $F$ is real closed.
2. (Wall-Sym S′(4)) Every $h\in\mathcal H_\mathbb Q$ has infinitely many members with a **totally real** root in $F$.
3. **Every $h\in\mathcal H_\mathbb Q$ has at least one hit member.**
4. **(Disproof shape.)** The negation of (1): there is $h\in\mathcal H_\mathbb Q$ with **no** hit member at all.

*Proof.*
- (1)$\Rightarrow$(3): a real closed $F$ contains every real root.
- (3)$\Rightarrow$(2): suppose $h\in\mathcal H_\mathbb Q$ has only finitely many members with a totally real root in $F$, namely
  $h(a_1,Y),\dots,h(a_k,Y)$.
  - Choose $t_0\in\mathbb Q$ with $\max\{a_i:|a_i|<\delta_h\}<t_0<\delta_h$ and $\Delta(t_0)\ne0$. Then choose a rational $\varepsilon>0$ with
    $t_0+\varepsilon<\delta_h$. Let $h'$ be as in Lemma 1.1.
  - A member of $h'$ is $h(t,Y)$ with $t\in[t_0,t_0+\varepsilon]$. All its roots are real and it has rational coefficients, so
    all its roots are totally real. Also $t\ne a_i$ for every $i$. So no member of $h'$ is hit, which contradicts (3).
- (2)$\Rightarrow$(1) is Wall-Sym Thm S′, (4)$\Rightarrow$(1).
- (4) is the negation of (3), by (1)$\Leftrightarrow$(3). $\square$

**What this does.** The "infinitely many members" freedom of S′(4) was a quantifier artifact. For each family it is
equivalent to one member, because a family with finitely many hit members can be reparametrised into one with none.
- The disproof shape of `Wall-Sym.md` §3 sharpens from "a family cofinitely missed on an interval" to "a family
  **entirely** missed".
- If $F\ne\mathbb R_{\rm alg}$, there is an $S_d$-family over $\mathbb Q$, with every rational member in $[-1,1]$ having $d$ real roots, such
  that $F$ contains a root of **no** member.

---

## 2. Lemma R: every curve is a family, with its zero fibre on a chosen oval `[proof-review]`

**Lemma R.** Let $K\subseteq\mathbb R$, and let $X$ be a smooth projective geometrically integral curve over $K$. Let $O$ be a connected
component (an oval) of $X(\mathbb R)$. Then there are $T,Y\in K(X)$ with $K(X)=K(T,Y)$ such that the minimal polynomial $h$
of $Y$ over $K(T)$ lies in $\mathcal H_K$, and the fibre $T^{-1}(0)$ consists of $d$ distinct points of $O$.

*Proof.*
1. **A line bundle with an all-real section.** Fix a $K$-embedding $X\subset\mathbb P^N$ with hyperplane class $H$, of degree $e$.
   For even $k$ put $L=\mathcal O(kH)$ and $d=ke$.
   - *Claim:* for $k$ even and large, some real section $s_0\in H^0(X_\mathbb R,L)$ has $d$ simple zeros, all on $O$.
   - *Topology of $\mathrm{Pic}(\mathbb R)$.* $X(\mathbb R)\ne\varnothing$, so each connected component of $\mathrm{Pic}^m(X)(\mathbb R)$ is a real torus of
     dimension $g$. Components are distinguished by the parities (the $w_1$) of the real line bundle on each oval
     [cited from memory: Gross–Harris, *Real algebraic curves*, Ann. Sci. ENS 1981].
     - For even $k$, $L(\mathbb R)=\mathcal O(H)(\mathbb R)^{\otimes k}$ is topologically trivial on every oval.
     - A divisor of $d$ points on $O$ has parity $d\equiv0$ on $O$ and $0$ on the other ovals.
     - So $[L]$ lies in the component $C_O$ that contains the classes of such divisors.
   - *Sumsets.* Let $A_m:O^m\to C_O$ be the Abel–Jacobi sum.
     - The real holomorphic differentials restricted to an arc of $O$ are linearly independent, because a holomorphic
       differential vanishing on an arc vanishes identically. So $A_g$ is a submersion at generic $g$-tuples of distinct
       points, and its image contains an open set $B$.
     - The image of $A_{m+m'}$ is the sum of the images of $A_m$ and $A_{m'}$. So the image of $A_{jg}$ contains
       $B+\dots+B$ ($j$ times).
     - In a compact connected abelian group, the $j$-fold sums of a nonempty open set are the whole group for large $j$.
       They contain $jx+(V+\dots+V)$ for a neighbourhood $V$ of $0$, and the increasing union of the $V+\dots+V$ is the
       subgroup generated by $V$, which is everything. Compactness gives a finite $j$.
     - So for $d\ge d_0$ every class in $C_O$, in particular $[L]$, is the class of $d$ points of $O$. Moving the last $g$ of
       them inside the submersion locus makes all $d$ points distinct. That divisor is the zero set of a real section $s_0$
       of $L$.
2. **$K$-rationality and $S_d$-monodromy.**
   - Let $W=H^0(X,L)$, a $K$-vector space. The set $\mathcal R\subset W_\mathbb R$ of sections with $d$ simple zeros on $O$ is nonempty
     and open in the real topology: simple real zeros persist, and the total is $d$.
   - By the general-pencil lemma (S98.2 fibre lemma, audited S121.5: a general pencil in a very ample complete linear
     system has monodromy $S_d$), the pairs $(s,s')\in W\times W$ whose pencil $T=s/s'$ has geometric monodromy $S_d$ contain
     a nonempty Zariski-open set $U$. "General" here means: in a nonempty Zariski-open subset of the Grassmannian of
     pencils, pulled back to pairs.
   - $\mathcal R\times W_\mathbb R$ is a nonempty open subset of the real points of an irreducible variety, so it is Zariski-dense
     and meets $U$ in a nonempty real-open set.
   - $K$ is dense in $\mathbb R$, so that set contains a $K$-rational pair $(s,s')$.
   - Put $T=s/s'$. Then $T^{-1}(0)$ consists of $d$ distinct points of $O$, and the geometric group is $S_d$. The arithmetic
     group lies between the geometric group and $S_d$, so it is $S_d$. No Hilbert irreducibility is needed.
3. **The primitive element.** Choose $Y\in K(X)$ with poles only over $T=\infty$ (so $Y$ is integral over $K[T]$ and $h$ is monic
   in $Y$), and with distinct values on the $d$ points of $T^{-1}(0)$. A general element of the Riemann–Roch space of a
   large multiple of $T^{-1}(\infty)$ will do, and $K$-points are dense in it. Then $K(T,Y)=K(X)$, because the fibre over
   $0$ is separated, and $h(0,Y)=\prod_{P\in T^{-1}(0)}(Y-Y(P))$ has $d$ distinct real roots. $\square$

*Caveats.* The component classification of $\mathrm{Pic}(X)(\mathbb R)$ by parities and the general-pencil lemma are cited, not
re-derived. The sumset step is written out above.

---

## 3. Theorem R: member selection is RD-excluded when it is base-agnostic `[proof-review]`

For a field $K\subseteq\mathbb R$ and $F=\mathcal T_M(K)$ (resp. $\mathcal T_{M_8}(K)$), let **$(\mathrm B_K)$** be the statement: every
$h\in\mathcal H_K$ has a hit member, that is, some $a\in K$ with $|a|\le1$ such that $h(a,Y)$ has a root in $F$.

For $K=\mathbb Q$, $(\mathrm B_\mathbb Q)$ is the wall (Theorem S″). Its proof uses the GJR17 PSC theorem, which is stated for global fields.

**Theorem R.** Let $n\ge5$ be odd, $c^0\in\mathbb R^n$ generic (`Wall-Arith.md` §0) with $f_{c^0}$ having exactly one real root
$\theta$, and $K=\mathbb Q(c^0)$. If $(\mathrm B_K)$ holds, then $\theta\in\mathcal T_M(K)$, and hence $\mathrm{RD}(n)\le1$. For $\mathcal T_{M_8}$, the conclusion is
$\mathrm{RD}(n)\le4$.

*Proof.*
1. **The twisted trinomial curve.** Let $V=V_{f_{c^0}}$ over $K$ (`Wall-Complex.md` Lemma 1.2). It is geometrically integral,
   being a twist of $\Gamma_n$.
   - *It has smooth real points.* Over $\mathbb R$, $V$ is the twist of $\Gamma_n$ by the permutation $\sigma$ that complex conjugation
     induces on the roots of $f_{c^0}$: one fixed point and $(n-1)/2$ transpositions. Its real points are the orderings of the
     roots of real trinomials with exactly one real root on which conjugation acts as $\sigma$. These exist: $X^n+X+1$ with
     $n$ odd has one real root, since its derivative is positive. All but finitely many points of $\Gamma_n$ are smooth.
   - Let $X$ be the smooth projective model of $V_{\rm red}$, and $O$ an oval of $X(\mathbb R)$ through such a point.
2. **Every $F$-point off a finite set gives $\theta$.** Let $B\subset X$ be the finite set of points that are singular on
   $V$, or have repeated coordinates $y_i=\sum_jc_j\theta_i^j$, or have $e_{n-1}e_n=0$ (Lemma 1.1 of `Wall-Complex.md`).
   Let $c\in X(F)\setminus B$.
   - $\prod_i(X-y_i)=X^n+aX+b$ with $a,b\in F$.
   - $y_1=\sum_jc_j\theta^j$ is real, because $c\in\mathbb R^n$ and $\theta\in\mathbb R$. $F$ is closed under real trinomial roots, so $y_1\in F$.
   - The $y_i$ are distinct. So Lagrange interpolation, $\ell(Y)=\sum_i\theta_i\prod_{k\ne i}(Y-y_k)/(y_i-y_k)$, has coefficients
     symmetric under simultaneous permutation of $(\theta_i,y_i)$. They lie in $K(c)\subseteq F$, and $\theta=\ell(y_1)\in F$.
3. **Encode $X$ as a family and avoid $B$.**
   - Lemma R gives $h\in\mathcal H_K$ with $K(X)=K(T,Y)$ and $T^{-1}(0)\subset O$.
   - The real values $T(B)\cap(-\delta_h,\delta_h)$, together with the $T$-values of the singular points of the plane model
     $h=0$, form a finite set $Z$.
   - Choose $t_0\in K$ with $\max Z<t_0<\delta_h$ and $\Delta(t_0)\ne0$, and $\varepsilon\in K$ with $0<\varepsilon<\delta_h-t_0$. Lemma 1.1 gives
     $h'=h(\psi(s),Y)\in\mathcal H_K$, whose members have $T$-values in $[t_0,t_0+\varepsilon]$, which is disjoint from $Z$.
4. **Apply $(\mathrm B_K)$.** It gives $a\in K$ and a root $b\in F$ of $h(\psi(a),Y)$.
   - $(\psi(a),b)$ is a smooth point of the plane model, hence a point $P\in X(F)$.
   - $T(P)\notin Z$, so $P\notin B$, and step 2 gives $\theta\in F$.
5. **RD.** `Wall-Arith.md` Thm 1 and Cor. 2 apply to any real root at any generic point. $\square$

**Scope and remarks.**
- *What "base-agnostic" means here.* A proof of the wall *by member selection* establishes $(\mathrm B_\mathbb Q)$ (Theorem S″, then GJR).
  If its argument for $(\mathrm B_\mathbb Q)$ uses only properties that $\mathbb Q(c^0)$ shares (ordered, archimedean, Hilbertian, closure
  axioms, Faltings over finitely generated fields, and so on), it proves $(\mathrm B_K)$. Then Theorem R gives $\mathrm{RD}(n)\le1$ for
  all odd $n\ge5$, hence for all $n$, since $\mathrm{RD}$ is monotone. **Conditionally on $\mathrm{RD}$ unbounded, every such proof is
  excluded.** This is the same exclusion as `Wall-Arith.md` Thm 3, now for member-selection proofs.
- *Why the naive transfer fails, and why it does not matter.* The transfer of `Wall-Arith.md` Thm 1 cannot be run through
  a family that is linear in $T$, such as $h=f_{c^0}(Y)+T$. Such families have genus-0 root curves ($T$ is a rational function
  of $Y$). They are hit for free, by pre-solved members $a=-f_{c^0}(\vartheta)$ with $\vartheta\in K$, so they carry no information.
  Theorem R goes through the high-genus curve $V_f$ instead. Lemma R is what makes $V_f$ a family in $\mathcal H_K$: condition
  (1a) needs a totally real fibre, and the oval supplies it. Step 2 needs no sign condition, because $r(E)=1$. So the
  members may depend on $c^0$ arbitrarily, and the exclusion still holds.
- *No GJR is used.* Theorem R does not need a PSC theorem over $\mathbb Q(c^0)$ (none is known). It needs only Lemma R and the
  S91.2 mechanism of step 2.
- *By-product (a GJR-free form of Theorem S″ over number-field bases).* For $F\subseteq\mathbb R_{\rm alg}$: if $(\mathrm B_{K'})$ holds for every
  number field $K'\subseteq F$, with $F$ in place of $\mathcal T(K')$, then $F$ is real closed. Run steps 1–4 for each real $E/K'$ with
  $r(E)\le2$, with the twisted curve of `Wall-Complex.md` Lemma 1.2 and a smooth real point as in S91.2, then apply S91.1.
  Theorem S″ is stronger: it needs only the base $\mathbb Q$.

---

## 4. What changes on the wall map

| Node | Before | After |
| --- | --- | --- |
| Wall-Sym S′(4), "infinitely many members" | untested middle ground between L1 and pointwise (`Wall-Sym.md` §4.2, IDEAS Lead S) | **closed as a route.** "Infinitely many" is equivalent to "one" (Thm S″). The members a proof picks are $F$-points of root curves, and every curve with a real point is a root curve, with its zero fibre on any chosen oval (Lemma R). So choosing members is choosing points, as in (MS-C). There is no layer between L1 and the pointwise wall here |
| RD meta-wall (`Wall-Arith.md` Thm 3) vs member selection | open (Lead S test question) | **extends** `[proof-review]`. A base-agnostic member-selection proof gives $\mathrm{RD}(n)\le1$ (Thm R), even if the members depend on the base. Linear-in-$T$ families do not transfer, but they are irrelevant because they are hit for free |
| Disproof shape (`Wall-Sym.md` §3) | a $\mathbb Q$-family of totally real $S_d$-fields **cofinitely** missed on an interval | a $\mathbb Q$-family **entirely** missed: no rational member in $[-1,1]$ has a root in $F$, although every one of them is a totally real $S_d$-polynomial up to a thin set (Thm S″(4)) |
| Live proof classes | L2-arithmetic only (`Wall-Arith.md`, `Wall-Ladder.md`) | unchanged. Member selection is not a new class. Over $\mathbb Q$ it is L2-arithmetic exactly when the argument for $(\mathrm B_\mathbb Q)$ uses number-field arithmetic |

**What this does not do.**
- It proves no membership and no non-membership.
- Its exclusions are conditional on RD unbounded, like `Wall-Arith.md` Thm 3.
- It does not touch N1-key, which is still the common break point of the totally real quintic and $\mathrm{CRT}_5$
  (`Wall-Isaacs.md`).

**Next (for whoever picks this up).**
1. Lead S is closed except for its outreach question (Taylor's question vs $\mathbb Q^{\rm tr}_{\rm symm}$). Do not look for further
   freedoms in reformulations of the target class. Every equivalent form of the wall quantifies over all families, all
   curves or all targets, and that quantifier absorbs any choice the form appears to offer: compare Lemma 1.1 with
   Lemma R.
2. The remaining unconditional question on the map is N1 (a real casus irreducibilis for trinomials over a function
   field). Its smallest open rung is one variable: is $\mathcal T_M(\mathbb R_{\rm alg}(t))$ real closed at $t_0^+$? (`Wall-Ladder.md`, rung
   $A^{(0)}$.) Over a curve base, a decisive point is a multisection of a fibred surface. Mordell-type finiteness for its
   generic fibre is therefore beside the point. An obstruction must be a property of **tower curves** (iterated fibre
   products with the tree dessins $T_n$) that no sign-admissible multisection has. No candidate property is known.

## Not checked / caveats

- Component structure of $\mathrm{Pic}(X)(\mathbb R)$ by parities on ovals (Gross–Harris 1981): `[cited from memory]`.
- General-pencil $S_d$ monodromy: the S98.2 fibre lemma, audited in S121.5 on a toy case, as recorded in the ledger. It was not
  re-derived.
- `Wall-Arith.md` Thm 1 and Cor. 2 are `[proof-review]`. Theorem R inherits their status, including the Farb–Wolfson input
  used for Cor. 2.
- The "base-agnostic" reading in §3 is a classification of arguments, not a theorem about a formal system. It is the same
  reading as `Wall-Arith.md` §3.1.
