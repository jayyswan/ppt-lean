# Special curves inside the target variety

2027-01-01 UTC · Claude Code (Opus 5.5) · Front 4 · full $P$ · tags as marked.
Direction 3 of [Directions-Unconventional-2026-12-31](Directions-Unconventional-2026-12-31.md) (branch
`claude/project-thread-fppwv5`, PR 34), at Arya's request. Check script:
[`scripts/WALL_special_curves_checks.py`](scripts/WALL_special_curves_checks.py) (output `.out`, under one second).
No root is acquired; **the wall is unchanged**. Nothing here is claimed for $M$ or $M_8$.

## 0. Mechanism, relevance gate, pre-registered outcomes

**Setting.** $F_0\subseteq P$ is a real number field, $K=F_0(s)$ has degree $n\ge5$ over $F_0$ with Galois closure
$N$ and $G={\rm Gal}(N/F_0)\in\{A_n,S_n\}$. $g$ is the helper of [Scalar Norms §1](Wall-Scalar-Norms.md): monic,
separable, even degree $m\ge n-1$, real roots $Z$, solvable splitting field $\mathbb Q(Z)$ (for $g=C_m$ it is
$\mathbb Q(\zeta_{4m})^+$). $H:y^2=g(x)$ has genus $h=m/2-1$, and
$$W_K=R_{K/F_0}(H)/\iota_{\rm diag},\qquad W_K(F_0)\ \leftrightarrow\ \{a\in K:\ g(a)\in F_0^\times K^{\times2}\}$$
([Review 2026-12-31 §2](Wall-Review-2026-12-31.md)). $W_K\otimes\bar F_0=H^n/\iota$.

**A curve in $W_K$.** Concretely: a smooth projective geometrically irreducible curve $D/F_0$ of genus $\gamma$,
an element $a\in K(D)\setminus F_0(D)$ and $c\in F_0(D)^\times$ with $g(a)\in c\,K(D)^{\times2}$. Its conjugates
$a_1,\dots,a_n\in N(D)$ are **distinct** (if two agree, 2-transitivity of $G$ makes all agree and $a\in F_0(D)$).
They have a common degree $d$. "Non-diagonal" means exactly this.

**Mechanism (direction 3).** If for every $K$ some non-diagonal $D\subset W_K$ has Zariski-dense real points over
fields inside $P$ (class $\mathcal D$: e.g. a map of degree $\le10$ to $\mathbb P^1$ over $F_0$ with real fibres,
by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean]), then $W_K$ has points over number fields
$F'\subseteq P$, and [Infinite Bases Cor. I.1](Wall-Infinite-Bases.md) + [Nearby Poles Thm 1](Wall-Nearby-Poles.md)
would feed them to a drawing. *Caveat:* the Scalar Norms/Relative Tests chain is written over $\mathbb Q$; its use over
a base $F'$, and the local conditions at $T$ (poles, or $p$-adic closeness, which a dense set of points on $D$ could
meet), are not checked here.

**Uniform statement (U-$\mathcal D$).** For every $K$, $W_K$ contains a non-diagonal curve of class $\mathcal D$ with a
smooth real point. (Covering families are already excluded by [BP Horizontal](Wall-BP-Horizontal.md) and
[Joint Families](Wall-Joint-Families.md); this asks about single curves, which nothing in the repo excludes.)

**Pre-registered tests** (from the directions note). (a) The note expected, via Pakovich's theorem on rational
functions sharing preimages, **no rational curves beyond the diagonal**. Kill: an explicit non-diagonal rational curve.
(b) If (a) holds, search for hyperelliptic $C/\mathbb Q$ with a non-$\mathbb Q$-rational equivariant map to $H_m$.

**Outcome in one paragraph.** (a) is **refuted as stated** for the INDEX helper $g=C_m$: there are explicit rational
curves on $H_m^{2m}/\iota$ that are not diagonal and not automorphism graphs (§1). But these are not in any $W_K$,
and three uniform statements explain why such curves are rare there. Theorem E (§2): in a curve of small genus
relative to $d$, the odd branch points of $c$ **generate the Galois closure $N$ of the input**. Theorem Q (§3): a curve
of $W_K$ is either determined by its $x$-coordinates (case A) or has gonality $\ge1+\sqrt{2^{n-3}-2}$. Theorem G (§4):
every curve with a faithful $A_n$-action has gonality $\ge1+\sqrt{1+|A_n|/84}$, so curves built from $S_n$-covers
(the only "constant" uniform constructions) never lie in the gonality-$\le10$ part of $\mathcal D$ for $n\ge8$.
Test (b) as posed (one fixed $C$ over $\mathbb Q$) is settled negatively by Theorem E. What is left (§5) is precise:
case-A curves whose branch locus carries the input's roots.

## 1. Explicit rational curves: the Pakovich step fails for Chebyshev helpers [exact]

For $\lambda\in\bar{\mathbb Q}^\times$ put $\varphi_\lambda(z)=\lambda z+(\lambda z)^{-1}$. Since $C_m(w+w^{-1})=w^m+w^{-m}$,
$$C_m(\varphi_\lambda(z))=\lambda^mz^m+\lambda^{-m}z^{-m}\qquad\text{[exact, check (1), }m=8,16].$$
For $\lambda\in\mu_{2m}$ this is $\pm(z^m+z^{-m})$, so **all $2m$ functions $\varphi_\lambda$ have the same square class**
(check (2)). Hence $z\mapsto(\varphi_\lambda(z))_{\lambda\in\mu_{2m}}$ is a rational curve on $H_m^{2m}/\iota$, with common
$c=z^m+z^{-m}$ and double cover $w^2z^m=z^{2m}+1$, the Fermat-type curve of which $H_m$ is a quotient.
- It is not diagonal, and $\varphi_\lambda$ is not a Möbius transform of $\varphi_1$ for $\lambda\ne\pm1$ (check (2)).
  The only Möbius maps preserving $Z$ are $x\mapsto\pm x$ (check (3), $m=8,16$, 50 digits).
- The preimages $\varphi_\lambda^{-1}(Z)=\{z^{2m}=-1\}$ are **equal** for all $\lambda$, with no common right factor.
  This is the Chebyshev exception in Pakovich's theorem, so the directions note's step "$\varphi^\sigma=\mu_\sigma\circ\varphi$"
  is false for $g=C_m$. The maps come from automorphisms $Z\mapsto\lambda Z$ of the Fermat cover that do not descend to
  $H_m$.

**These curves do not lie in any $W_K$** [proof-review]. Intrinsically the coordinates have the form
$\beta_iz+(\beta_iz)^{-1}$ with ratios $r_{ij}=\beta_i/\beta_j\in\mu_{2m}$, defined up to one global inversion. Galois
elements fixing $\mathbb Q(\zeta_{2m})F_0$ act on indices through a group $\supseteq A_n$ (the $A_n$-part of $N$ is not in
an abelian extension), and must satisfy $r_{\pi(i)\pi(j)}=r_{ij}^{\pm1}$ with one sign per element. The sign is a
character, trivial on $A_n$, so $r$ is constant on ordered pairs; $r_{ji}=r_{ij}^{-1}$ and $r_{13}=r_{12}r_{23}$ force
$r=1$: all coordinates equal. The same argument removes every curve whose coordinate data lie in a fixed finite
Galois set; §2 makes this uniform.

*Remark (Bogomolov is unavailable here).* For the pair surface $S_m=(H\times H)/\iota$ with minimal resolution,
$c_1^2=4(h-1)^2$ and $c_2=8h^2+8h+8$, so $c_1^2-c_2=-4(h^2+4h+1)<0$ for every $h$ [exact, check (5); $\chi=h^2+1$].
So, unlike the surface of [Infinite Bases Prop. 4.4](Wall-Infinite-Bases.md), no finiteness theorem for rational or
elliptic curves on $S_m$ is available. $S_m$ is of general type, so its rational curves are rigid and countable. It is
also covered by hyperelliptic curves $w^2=g(x)g(R(x))$ (graphs of any rational $R$), so its covering gonality is $2$.

## 2. Theorem E: the branch points of a special curve generate the input [proof-review]

**Lemma 2.1 (common odd set).** Let $B\subset D(\bar F_0)$ be the set where ${\rm ord}\,c$ is odd. For every $i$,
$B=\{P:\ {\rm ord}_Pg(a_i)\ \text{odd}\}$, every $P\in B$ has $a_i(P)\in Z$ with odd ramification, and
$$|B|\ \ge\ (m-4)d+4-4\gamma .$$
*Proof.* $g(a_i)/c$ is a square in $N(D)$. At a pole of $a_i$, ${\rm ord}\,g(a_i)=m\,{\rm ord}\,a_i$ is even ($m$ even).
Riemann–Hurwitz for $a_i$ gives total ramification $\sum_z R_z\le2d+2\gamma-2$ over the $m$ points of $Z$; a fibre
with ramification $R_z$ has at least $d-2R_z$ points of odd index. Sum over $z$. $\square$

**Theorem E.** Let $D\subset W_K$ be non-diagonal with $(m-6)d+4>4\gamma$ (for instance $\gamma\le1$ and $m\ge8$, or
$\gamma=0$ and $m\ge6$). Then $N\subseteq F_0(B)$, the field generated by the points of $B$.

*Proof.* $F_1=F_0(B)\mathbb Q(Z)$ is Galois over $F_0$. For $\sigma\in G_{F_1}$ and $P\in B$:
$\sigma P=P$ and $\sigma$ fixes $Z$, so $a_{\pi_\sigma(i)}(P)=\sigma(a_i(P))=a_i(P)$. If $\pi(G_{F_1})={\rm Gal}(N/N\cap F_1)$
were transitive, all $a_i$ would agree on $B$, and $a_1-a_2\ne0$, of degree $\le2d$, would have $|B|>2d$ zeros by
Lemma 2.1 and the hypothesis. So ${\rm Gal}(N/N\cap F_1)$ is an intransitive normal subgroup of $G\in\{A_n,S_n\}$,
hence trivial: $N\subseteq F_1$. Then ${\rm Gal}(NF_0(B)/F_0(B))$ is a quotient of the solvable
${\rm Gal}(F_1/F_0(B))$ and is isomorphic to the normal subgroup ${\rm Gal}(N/N\cap F_0(B))$ of $G$; the only solvable one is
trivial. $\square$

**Consequences.**
1. **Test (b) is settled negatively.** A fixed curve over $\mathbb Q$ (or any fixed $D$ with fixed branch field) can
   satisfy Theorem E only for the finitely many $N$ inside its branch field. Any family of special curves that is
   uniform in $K$ must build its branch points from the input.
2. **A rational special curve** needs $c\in F_0(t)$ whose splitting field contains $N$, with at least $(m-4)d+4$ odd
   roots, all mapped into $Z$ by every coordinate. For the INDEX helper ($n=m+1>|Z|$), at each $b\in B$ two coordinates
   take the same root (pigeonhole).
3. The natural shape is $c(t)=f(t)\,h(t)$ with $f$ the input polynomial: double covers $w^2=f(t)h(t)$ branched at the
   input roots. These are the curves $c'y^2=F(x)$ of [Quadratic Completion §2](Wall-Quadratic-Completion.md) and
   [Global Factors (9)](Wall-Global-Factors.md#L852). So direction 3, for curves of small genus, leads back to the
   arithmetic of those curves.

## 3. Theorem Q: either $x$-determined or of large gonality [proof-review]

Let $\bar D\subset R_{K/F_0}(\mathbb P^1)$ be the image of $D$, so $\bar F_0(\bar D)=\bar F_0(a_1,\dots,a_n)$. The functions $y_iy_j$ on $H^n/\iota$ restrict to $D$, with $(y_iy_j)^2=g(a_i)g(a_j)$.

**Theorem Q.** Let $n\ge5$ be odd. Exactly one of the following holds.
- **(A) $x$-determined.** All $g(a_i)/g(a_j)$ are squares in $\bar F_0(\bar D)$; then $D\to\bar D$ is birational.
- **(B)** $[\bar F_0(D):\bar F_0(\bar D)]\ge2^{n-1}$, and the geometric gonality of $D$ is at least
  $1+\sqrt{2^{n-3}-2}$ (so $\ge9$ at $n=9$, $\ge17$ at $n=11$, $\ge129$ at $n=17$; check (6)).

*Proof.* The classes $e_i=[g(a_i)]\in\bar F_0(\bar D)^\times/\square$ are permuted by $G_{F_0}$ through $\pi$. The kernel of
$\mathbb F_2^n\to\bar F_0(\bar D)^\times/\square$, $\epsilon_i\mapsto e_i$, is an $A_n$-submodule. For odd $n\ge5$ the
sum-zero module $\mathbb F_2^n{}_0$ is irreducible under $A_n$ (every nonzero orbit spans it: $A_n$ is transitive on
$k$-subsets for $0<k<n$, and two $k$-subsets differing in one element sum to a pair; checked for $n=5,\dots,11$ in check (4)).
So either $e_i+e_j=0$ for all $i,j$ (case A; then the preimage of $\bar D$ splits into components birational to
$\bar D$), or the $e_i+e_j$ span a space of rank $n-1$. Then $\bar F_0(D)$ contains the Kummer field $L$ generated by all
$y_iy_j$, Galois over $\bar F_0(\bar D)$ with group $V=(\mathbb Z/2)^{n-1}$, so the curve $D_L$ carries a faithful
$V$-action. Gonality does not increase under dominant maps (Poonen 2007, Prop. A.1),
so ${\rm gon}(D)\ge{\rm gon}(D_L)$. Apply Lemma 4.1 below to a function $u$ of minimal degree $\gamma_u$ on $D_L$:
the compositum $C$ of the $u\circ v$ ($v\in V$) is $V$-stable; if $V''\subseteq V$ acts trivially on $C$, then
$[\bar F_0(D_L):C]\ge|V''|$; the curve $Y$ of $C$ has a faithful $V/V''$-action and is generated by functions of degree
$\gamma_Y\le\gamma_u/|V''|$, so $g(Y)\le(\gamma_Y-1)^2$. An abelian group acting on a curve of genus $\ge2$ has order
$\le4g+4$ (Maclachlan; Nakajima), and elementary abelian 2-groups on genus $\le1$ have order $\le8$. Hence
$2^{n-1}/|V''|\le4(\gamma_u/|V''|-1)^2+8$, minimised at $|V''|=1$. $\square$

So for $n\ge11$, **every curve of $W_K$ of gonality $\le10$ is $x$-determined**. (At $n=9$ case B still allows
gonality 9 or 10.)

## 4. Theorem G: curves with an $A_n$-action have huge gonality [proof-review]

**Lemma 4.1 (pencil generation).** If $\bar k(Y)$ is generated by functions $u_0,\dots,u_r$ that all have degree
$\delta$ on $Y$, then $g(Y)\le(\delta-1)^2$.

*Proof.* Induction on $\delta$; $\delta=1$ gives $Y\cong\mathbb P^1$. Let $C_k=\bar k(u_0,\dots,u_k)$ and let $k$ be
least with $C_k=\bar k(Y)$. Then $\bar k(Y)=C_{k-1}\cdot\bar k(u_k)$ with $e=[\bar k(Y):C_{k-1}]\ge2$, and
Castelnuovo–Severi (Stichtenoth, Thm 3.11.3) gives $g(Y)\le e\,g(Y_{k-1})+(e-1)(\delta-1)$. The curve $Y_{k-1}$ of
$C_{k-1}$ is generated by $u_0,\dots,u_{k-1}$, each of degree $\delta/e$ there, so $g(Y_{k-1})\le(\delta/e-1)^2$ by
induction. The function $e\mapsto e(\delta/e-1)^2+(e-1)(\delta-1)$ is convex with value $(\delta-1)^2$ at $e=1$ and
$e=\delta$. $\square$ (Check (6) confirms the recursion numerically up to $\delta=40$.)

**Theorem G.** Let $X$ be a curve over an algebraically closed field of characteristic $0$ with a faithful action of
$A_n$, $n\ge6$. Then
$${\rm gon}(X)\ \ge\ \min\Big(\tfrac{n!}{2},\ 1+\sqrt{1+n!/168}\Big),$$
i.e. ${\rm gon}(X)\ge17$ for $n=8$, $\ge48$ for $n=9$, $\ge489$ for $n=11$ (check (6)).

*Proof.* Let $u$ have degree $\gamma={\rm gon}(X)$. The compositum $C$ of the $u\circ\pi$, $\pi\in A_n$, is $A_n$-stable.
The kernel of the action on $C$ is normal in the simple group $A_n$. If it is $A_n$, then $u$ is $A_n$-invariant and
$\gamma\ge n!/2$. Otherwise the curve $Y$ of $C$ has a faithful $A_n$-action and is generated by conjugates of $u$ of
degree $\le\gamma$, so $g(Y)\le(\gamma-1)^2$ by Lemma 4.1. For $n\ge6$, $A_n$ embeds neither in ${\rm PGL}_2$ nor in the
automorphism group of a genus-one curve, so $g(Y)\ge2$, and Hurwitz gives $g(Y)\ge1+|A_n|/84$. $\square$
Sanity: the Klein quartic (${\rm PSL}_2(\mathbb F_7)$, gonality 3) and Bring's curve ($A_5$, gonality 3) meet the
analogous bound $2.73$, $2.31$ (check (6)).

**Corollary G.1 (curves built from $S_n$-covers).** Let $X/F_0$ be a curve with a faithful $S_n$-action and an
$S_{n-1}$-invariant, $\iota$-compatible map to $H$ (for example the Galois closure of a degree-$n$ cover $Y_0\to Z$
with $Y_0\to H$). Its twist $X^N$ by the $S_n$-torsor $N$ is a non-diagonal curve of $W_K$, and these are plentiful.
But ${\rm gon}_{F_0}(X^N)\ge{\rm gon}(X_{\bar F_0})$, so for $n\ge8$ **none of them is in the gonality-$\le10$ part of
$\mathcal D$**. Moreover an $F'$-point of $X^N$ is a point of $Z(F')$ whose fibre in $Y_0$ is ${\rm Spec}(KF')$, i.e. a
$KF'$-point of $H$ not over $F'$: these curves restate the original problem.

**Remark G.2 (uniform constructions).** Take the input generic: $F_0\supseteq\mathbb Q(c_1,\dots,c_n)$, coefficients
independent. A non-diagonal curve of $W_K$ over $\bar{\mathbb Q}(s_1,\dots,s_n)$ is either defined over $\bar{\mathbb Q}$
(then it is stable under coordinate permutations, $S_n$ acts on it faithfully, and Corollary G.1 applies) or it moves
with $s$. Moving families of rational or elliptic curves are impossible ($S_m$ is of general type). So a uniform
construction of a class-$\mathcal D$ curve of bounded gonality must be a moving, $S_n$-equivariant family of case-A
curves of genus $\ge2$ [proof-review, sketch].

## 5. Status and break point

| Part of (U-$\mathcal D$) | Status |
| --- | --- |
| Rational curves "beyond the diagonal" on $H_m^n/\iota$ | **exist** (§1) for $g=C_m$; the Pakovich expectation is false |
| Curves with rigid or finite coordinate data (§1), fixed curves over $\mathbb Q$ (test (b)) | excluded (Theorem E, §1) |
| Curves with $\gamma\le1$, or $(m-6)d+4>4\gamma$, whose branch field misses $N$ | excluded (Theorem E) |
| Curves of gonality $\le10$ that are not $x$-determined, $n\ge11$ | excluded (Theorem Q) |
| Twists of curves with $S_n$-action, gonality $\le10$, $n\ge8$ | excluded (Theorem G) |
| Curves dominated by unbounded-degree engine covers (trinomials, Engine S, shears) | **not treated**: those need no bounded gonality |

**Break point (SC-A).** A case-A curve $\bar D\subset R_{K/F_0}(\mathbb P^1)$ of gonality $\le10$, on which all
$g(a_i)$ share one square class, of genus $\gamma\ge((m-6)d+4)/4$ or with branch field containing $N$. The
smallest instance: a rational curve $t\mapsto a(t)\in K(t)$ with $c(t)$ whose roots generate $N$; Theorem E says its
odd branch set must contain $S_n$-orbits, and on an orbit $\{t_1,\dots,t_n\}$ the values $a_j(t_i)\in Z$ depend only
on whether $i=j$ (so $d\ge n-1$).

**Next test (falsifiable, one session).** Write the rational ansatz with $B\supseteq\{$roots of $f\}$ and the
diagonal pattern above, and either prove it empty for all $n$ (a counting argument on the forced coincidences of
§2, consequence 2) or find one instance for an $S_7$ or $S_9$ field. An instance would be a curve of class $\mathcal D$
and would go straight into the chain of §0.

**Wall impact.** None; no node of the wall map closes. Direction 3 is narrowed: of the classes it proposed, only
$x$-determined curves whose branch points carry the input (and engine-dominated curves) remain, and the former
lead back to the curves $c'y^2=F(x)$ already on the map.

## References
- F. Pakovich, *On rational functions sharing the preimage of a finite set*, (2019) (Chebyshev/power exceptions).
- H. Stichtenoth, *Algebraic Function Fields and Codes*, Thm 3.11.3 (Castelnuovo–Severi).
- B. Poonen, *Gonality of modular curves in characteristic p*, Math. Res. Lett. 14 (2007), Appendix A.
- C. Maclachlan, *Abelian groups of automorphisms of compact Riemann surfaces*, Proc. LMS 15 (1965); S. Nakajima (1987).
- A. Hurwitz (1893): $|{\rm Aut}(X)|\le84(g-1)$.
