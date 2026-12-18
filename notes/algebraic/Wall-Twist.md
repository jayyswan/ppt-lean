# Wall-Twist: decisive steps are specialisations of fixed dessin covers (N1-key restated without the target)

2026-12-18, Claude Code (Opus 5.5). This session follows `Wall-Members.md` Next 2 and IDEAS Lead I ("N1-key: find a
base-specific property of reachable real fields that forbids sign-admissible points on labelled-block curves"). It is a
write-first session with paper proofs only. No computation was run: every statement concerns all targets, all towers or
all fields of a class, and no single instance could change its status.

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* N1-key (`Wall-Arith.md` §5): "for a **non-isotrivial** family $\mathcal C\to B$ of decisive curves
  over a real base, no point over a reachable field is sign-admissible". The break point there says the tools that
  bound points of such families (gonality, Mordell over function fields) only work in bounded degree or over a fixed field.
  The questions here: is the family non-isotrivial, which tools actually apply, and what is the right scope of the
  property Lead I asks for?
- (ii) *Outcomes.*
  - If the family is non-isotrivial, the Mordell framing stands and nothing changes.
  - If it is isotrivial, decisive points are specialisations of a *fixed* cover. Then the property Lead I asks for can be
    stated without the target, and its scope can be tested on the function field of the fixed curve itself.
- **Outcome: isotrivial.** The decisive curve is the twist of one fixed curve $W_\Pi$ over $\mathbb Q$ by the target's
  Galois set (Theorem T). This is already implicit in digest 07 §2.1 ("over $\bar F$ it is $X_{10}/(S_2)^5$"), but
  `Wall-Arith.md` §5 lost it. Consequences:
  - Theorem Y: "no 4-real nonsolvable element is reachable" is *equivalent* to "no reachable field has a decisive point on
    any of countably many fixed dessin curves $Y_\Pi$ over $\mathbb Q$". The target no longer appears.
  - Cor. Y2, unconditional: that property **fails** over the function field of $Y_\Pi$ itself. There, a totally real
    $S_5$-quintic is reached in one real trinomial step.
  - So N1 is false over some function fields of real curves. A proof must use the fact that the base is reached from a
    rational function field. That is the restated break point (Y-av).

---

## 0. Notation

- $\mathcal T_n$ is the normalised trinomial family $Z^n-uZ+u$ over $\mathbb P^1_u$. Its branch values are $0$,
  $\kappa_n=n^n/(n-1)^{n-1}$ and $\infty$. Any $x^n+ax+b$ with $ab\ne0$ over a field $E$ is taken to a member by the
  $E$-rational scaling $x=(b/a)Z$, with $u=-a^n/b^{n-1}$ (`PLAN-wall.md` §1.2).
- For $n$ even and $u\in\mathbb R\setminus\{0,\kappa_n\}$, the member has 2 real roots if $u<0$ or $u>\kappa_n$, and none if
  $0<u<\kappa_n$ (digest 07 §2.1).
- $X_n$ is the smooth projective model of the Galois closure of $\mathbb Q(u)(Z)/\mathbb Q(u)$. The arithmetic and the
  geometric monodromy are both $S_n$, so $X_n$ is a geometrically irreducible curve over $\mathbb Q$ with an $S_n$-action.
  Its points over a non-branch $u$ are the orderings of the roots.
- A **block shape** $\Pi=(n;q,r,s)$ has $n=qr+s$, $q\ge2$, $r\ge2$, $s\ge0$. Fix a partition of $\{1,\dots,n\}$ into $q$ labelled
  blocks of size $r$ and a padding set of size $s$. Let $B_\Pi=S_r^{\,q}\times S_s$ be the subgroup that preserves each block and
  the padding, and $N_\Pi=(S_r\wr S_q)\times S_s$ the subgroup that preserves the partition up to relabelling the blocks. Then
  $N_\Pi/B_\Pi\cong S_q$ acts on the labels.
- $W_\Pi=X_n/B_\Pi$ and $Y_\Pi=X_n/N_\Pi$. Both are curves over $\mathbb Q$, and $W_\Pi\to Y_\Pi$ is geometrically Galois with group
  $S_q$. A point of $Y_\Pi$ over a non-branch $u$ is an unlabelled block partition of the roots.
- For a field $E'$ and a non-branch point $y\in Y_\Pi(E')$, the fibre $\Omega_y$ of $W_\Pi\to Y_\Pi$ (the $q$ labels) is a finite
  $\mathrm{Gal}(\bar E'/E')$-set. Its image group is $G_y\le S_q$. If $E'$ is ordered, $c_y$ is the action of the conjugation of the
  real closure.
- $\mathcal T_M(E)$, real towers, $m(\theta/E)$, $G^\infty$, "4-real" and "sign-admissible" are as in `Wall-Isaacs.md` §0.

---

## 1. Theorem T: the decisive curve is a constant twist `[proof-review]`

**Theorem T.** Let $E_j$ be a field of characteristic 0 and $E'/E_j$ a separable extension of degree $q$. Let $\Omega=\mathrm{Hom}_{E_j}(E',\bar E_j)$
be its Galois set. Fix an embedding $\omega_0\in\Omega$. Let $C_{E'}$ be the twist of $W_\Pi$ by $\Omega$:
$$C_{E'}=\bigl(W_\Pi\times\mathrm{Isom}(\Omega,\{1,\dots,q\})\bigr)/S_q.$$
Then the $E_j$-points of $C_{E'}$ over non-branch $u$ correspond bijectively to the factorisations
$$Z^n-uZ+u=h(Z)\,N_{E'/E_j}\bigl(g_0(Z)\bigr),\qquad u\in E_j,\ h\in E_j[Z]\ \text{monic of degree }s,\ g_0\in E'[Z]\ \text{monic of degree }r.$$
These are exactly the points of the decisive curve (2.1) of `decisive-curves.md` (digest 07 §2.1), and of Theorem I's conclusion
with $E'=E_{j+1}\cap NE_j$.

*Proof.*
- An $E_j$-point of the twist is a non-branch $u\in E_j$ together with a $\mathrm{Gal}(\bar E_j/E_j)$-equivariant bijection
  $\beta:\Omega\to\{\text{blocks of a block partition of the roots of }Z^n-uZ+u\}$, plus the padding set.
- Given $\beta$, put $g_\omega=\prod_{\rho\in\beta(\omega)}(Z-\rho)$ and $h=\prod_{\rho\ \text{padding}}(Z-\rho)$.
  - Equivariance gives $\sigma(g_\omega)=g_{\sigma\omega}$ for every $\sigma$.
  - So $g_{\omega_0}$ is fixed by the stabiliser of $\omega_0$. Its coefficients therefore lie in $\omega_0(E')$; call the
    resulting polynomial $g_0\in E'[Z]$.
  - Then $\prod_\omega g_\omega=N_{E'/E_j}(g_0)$, and $h$ is Galois-stable, so $h\in E_j[Z]$.
- Conversely, a factorisation determines $\beta$: $\omega\mapsto$ the roots of $\omega(g_0)$. These root sets are disjoint because
  the trinomial is separable away from branch values. $\beta$ is equivariant by construction. $\square$

**Corollary T1 (isotriviality).**
- Over $\bar E_j$ the twist is the constant curve $W_\Pi$. So the decisive curves of all targets, over all bases, are twists of
  the countably many fixed curves $W_\Pi$ over $\mathbb Q$, one for each block shape. The family over the quintic moduli in
  `Wall-Arith.md` §5 is **isotrivial**: it becomes constant after the base change that splits the target.
- For $\Pi=(10;5,2,0)$: genus 13 225 for $W_\Pi$, 106 for $Y_\Pi$ (digest 07 table).
- Gonality $\ge6$ for every unlabelled $Y_\Pi$ with $q\ge5$ (digest 07 (2.4)).

**Corollary T2 (specialisation form of Theorem I).** Let $\theta$ and $E$ be as in `Wall-Isaacs.md` Theorem I, with $(G,c)$ 4-real and
$G^\infty$ not fixing $\theta$. If $\theta\in\mathcal T_M(E)$, then for some field $E_k$ with $E\subseteq E_k\subseteq\mathcal T_M(E)$ and $G_k\supseteq G^\infty$:
- there is a block shape $\Pi$ and a point $y\in Y_\Pi(E_k)$;
- the label set $\Omega_y$ is isomorphic to $G_k/K_k$, the Galois set of $E'=E_{k+1}\cap NE_k$;
- at the ordering, $\ge m(\theta/E)$ labels are $c$-fixed, and the real root of the step lies in a block whose label $G^\infty$ moves.

In words: over a reachable field that does not yet contain $\theta$, the block algebra of the target is a sign-admissible
**specialisation of the fixed $S_q$-cover $W_\Pi\to Y_\Pi$**.

*Proof.* Apply Theorem I, then Theorem T at the decisive step, with $y$ the image of the twist point in $Y_\Pi$. $\square$

**What this corrects.**
- `Wall-Arith.md` §5 (N1-key) calls the family non-isotrivial. Its break point says that Mordell over function fields
  (Manin–Grauert) applies only to a fixed field. For an isotrivial family that theorem is the wrong tool.
- Over a function field $K=k(C)$, the $K$-points of the twist are the $G$-equivariant maps $\tilde N_C\to W_\Pi$. Here $\tilde N_C\to C$
  is the target's Galois cover. Constant maps would land on a $G$-fixed point of $W_\Pi$. None exists when the label image of $G$ is not cyclic
  (for example nonsolvable): the stabiliser in $S_q$ of a point of $W_\Pi$ is the image of $I_x\cap N_\Pi$ for a point $x\in X_n$ above it, where $I_x$ is
  the cyclic inertia group. So every decisive point is a non-constant map.
- By de Franchis–Severi there are finitely many such maps for each tower curve $C$. Since $C\to Y_\Pi$ is non-constant,
  $\mathrm{gon}(C)\ge\mathrm{gon}(Y_\Pi)\ge6$. This is digest 07 Obstruction 1, now read as a statement about the tower curve at the decisive level.
- Neither bound constrains towers, whose curves have unbounded genus and gonality. So the correct statement of the break point is
  about **which curves towers reach**, not about points of a moving family.

---

## 2. Theorem Y: the order-sensitive part of the wall, without the target `[proof-review]`

**Definition (decisive point).** Let $E'$ be an ordered field and $\Pi$ a block shape with $q\ge4$. A non-branch point $y\in Y_\Pi(E')$ is
**decisive** if:
- (D1) the pair $(G_y,c_y)$ (the image group of the label action, with the conjugation) is 4-real in the sense of `Wall-Isaacs.md` §0;
- (D2) the member $Z^n-u(y)Z+u(y)$ has a real root (for the ordering), and the block containing it has a label moved by
  $G_y^\infty$.

For an ordered field $E$, let **(Y-av)$_E$** be the statement: no field $E'$ with $E\subseteq E'\subseteq\mathcal T_M(E)$ has a decisive point on
any $Y_\Pi$.

**Theorem Y.** For every ordered field $E$ the following are equivalent:
- (a) Some field $E_j$ with $E\subseteq E_j\subseteq\mathcal T_M(E)$ and some $\theta\in\mathcal T_M(E)$ satisfy: $(\mathrm{Gal},c)$ of $\theta$ over $E_j$ is 4-real,
  and its $G^\infty$ does not fix $\theta$.
- (b) (Y-av)$_E$ fails.

So (Y-av)$_E$ holds iff $\mathcal T_M(E)$ is **4-real-free**: nothing in it is 4-real and nonsolvable over any intermediate field.

*Proof.*
- **(a)⇒(b).** $E\subseteq E_j\subseteq\mathcal T_M(E)$ gives $\mathcal T_M(E_j)=\mathcal T_M(E)$. Apply Cor. T2 over the base $E_j$. It gives $E_k$ and $y\in Y_\Pi(E_k)$
  with $\Omega_y\cong G_k/K_k$.
  - (D1): $G_k\supseteq G^\infty$, and $G^\infty$ is perfect, so $G_k^\infty=G^\infty$ and $G_k^*=G^*$. So $(G_k,c)$ is 4-real. Its
    quotient acting on $G_k/K_k$ is 4-real too: subgroups of the quotient pull back to subgroups containing the core, with the
    same fixed-coset counts.
  - (D2) is Theorem I (3) together with $K_k\not\supseteq G^\infty$.
- **(b)⇒(a).** Let $y\in Y_\Pi(E')$ be decisive, and $z$ the real root of (D2). Put $E_j=E'$, and let $\theta''$ be the sum of the roots in
  the block of $z$.
  - $\mathrm{Gal}(\bar E'/E'(z))$ preserves the block partition and fixes $z$, so it fixes the block of $z$. Hence $\theta''\in E'(z)\subseteq\mathcal T_M(E)$.
  - Generically the $q$ block sums are distinct, so $E'(\theta'')$ is the label field. If they are not distinct, replace the sum
    by a Galois-equivariant symmetric function of the block that separates the blocks; one exists because the blocks are
    disjoint.
  - So the Galois data of $\theta''$ over $E'$ is $(G_y,c_y)$: it is 4-real, and $G_y^\infty$ moves $\theta''$. $\square$

**Corollary Y1.**
1. *(Y-av) proves N1 for every target at once.* If (Y-av)$_{R(t)}$ holds for a real closed $R$ and an ordering of $R(t)$, then no
   4-real nonsolvable algebraic function over $R(t)$ lies in $\mathcal T_M(R(t))$. Examples are every totally real $S_5$ pencil and
   every $\mathrm{CRT}_5$ datum. This gives the one-variable rungs of N1 (`Wall-Ladder.md` Cor. 3.3(2)) for all families together.
   - Over real closed constants, constant points of $Y_\Pi$ have $G_y\le C_2$, so they are never decisive. So (Y-av)$_{R(t)}$ says:
     **no real $\mathcal T_M$-tower curve over $\mathbb P^1_R$ maps to any $Y_\Pi$ with nonsolvable label monodromy and a sign-admissible
     real point at the tower's ordering.**
2. *(Y-av) over $\mathbb Q$ is a disproof shape.* (Y-av)$_\mathbb Q$ says that $M$ contains no number that is 4-real and nonsolvable over a
   subfield of $M$. It implies that the wall is false: $M$ would contain no root of a totally real $S_5$ quintic. Conversely, a
   single decisive point on some $Y_\Pi$ over a number field inside $M$ refutes this disproof shape. This is a remark only: no such
   search is proposed (memory note; `Wall-Isaacs.md` §4.3).
3. *Constants matter.* Over $\mathbb Q(t)$ with an archimedean ordering, (Y-av) fails if $M$ is not 4-real-free. A decisive point over a
   number field $E\subset M$ stays decisive over $E(t)$, because $\bar E\cap E(t)=E$. So the one-variable statement is meaningful only
   over real closed constants. This agrees with the ladder, whose rungs are over $R_j$.

**Corollary Y2 (tautological failure; unconditional).** Let $q\ge5$, $\Pi=(2q;q,2,0)$, $k\in\{\mathbb Q,\mathbb R_{\rm alg},\mathbb R\}$, and $K=k(Y_\Pi)$. Order $K$ at a
smooth real point $y_0$ of the arc
$$\Lambda=\{y\in Y_\Pi(\mathbb R):\ u(y)<0\ \text{or}\ u(y)>\kappa_{2q},\ \text{and the pairs of }y\text{ are the orbits of complex conjugation on the roots}\}.$$
Then the generic point of $Y_\Pi$ is a decisive point over $K$. Explicitly: $K(z)$, with $z$ a real root of $Z^{2q}-uZ+u$, contains a
**totally real element of degree $q$ over $K$ with Galois group $S_q$**, namely the sum of the two real roots. Hence (Y-av)$_K$
fails, and N1-type non-membership fails over $K$ for this target.

*Proof.*
- $\Lambda\ne\varnothing$. Take any real $u$ with 2 real roots. Conjugation fixes the two real roots and pairs up the $2q-2$ nonreal ones.
  A pair partition with every pair conjugation-stable must pair the two fixed points together and every nonreal root with
  its conjugate. So it is unique, and it is a real point of $Y_\Pi$.
- At $y_0$ every label is $c$-fixed, so $c_y=1$.
- $X_{2q}\to Y_\Pi$ is geometrically Galois with group $N_\Pi$, and $N_\Pi\to S_q$ is onto. So $G_y=S_q$ for the generic point, over each
  $k$. With $c=1$ the pair is $q$-real ($q\ge5$), so (D1) holds.
- (D2): the real root $z$ lies in the real pair, whose label $A_q$ moves.
- The element is $\theta''=z+z'$, where $z'$ is the other real root. It lies in $K(z)$ by the proof of Theorem Y. Its conjugates are $z+z'$
  and the four (in general $q-1$) values $2\operatorname{Re}z_k$. All are real at $y_0$. $\square$

**What Cor. Y2 excludes (scoped no-go, unconditional).** No argument that applies to all function fields of real curves can
prove (Y-av), N1, or the non-membership of 4-real nonsolvable targets. This holds even with constants $\mathbb Q$, $\mathbb R_{\rm alg}$ or $\mathbb R$, even
for curves of fixed genus 106, and even with a free choice of ordering. Every reachable field over $R(t)$ is such a function field,
so the property Lead I asks for must be **reachability from a rational function field** itself. It cannot be any intrinsic
property of the reachable field (genus, gonality, Jacobian, real topology, cohomological dimension), unless that property is
absent from $k(Y_\Pi)$.
- This parallels `Wall-Arith.md` Thm 3, which excludes base-agnostic proofs of the wall conditionally on RD. Here base-agnostic
  proofs of N1 are excluded **unconditionally**, by a single explicit field.

---

## 3. What over function fields is necessary but not sufficient `[proof-review]`

These hold at any decisive level $C$ (a real tower curve with $t:C\to\mathbb P^1_t$ and $y:C\to Y_\Pi$ satisfying $t^*\tilde N\cong y^*W_\Pi$ as $G$-covers).
Each was checked against the ways towers have to escape it. None of them obstructs.

1. **Label unramifiedness over $\kappa_n$.** For $r\ge2$, a transposition that preserves a block partition fixes every block: a
   transposition moving a point between two blocks would map the first block onto a set that meets it without being equal to
   it. Inertia over $u=\kappa_n$ is a transposition. So $W_\Pi\to Y_\Pi$ is unramified over $\kappa_n$, and the target cover over $C$ can ramify
   only at points that $y$ sends over $u\in\{0,\infty\}$. It must also absorb, by divisible ramification of $y$, every inertia type
   of $W_\Pi$ that the target lacks.
   - Escape: $y$ is free to have such zeros and poles; Riemann–Hurwitz only bounds the genus of $C$ from below.
2. **Real-locus matching.** A $G$-torsor has a real point over a real point $p$ iff conjugation acts trivially on its Galois set.
   So, off finitely many points of $C(\mathbb R)$: $t(p)$ lies in the target's totally real set $\iff$ $y(p)$ has all labels $c$-fixed.
   - Along an oval of $C$ that maps into the totally real interval, the target torsor is trivial. So $y$ restricted to that oval
     has trivial label monodromy.
   - Escape: the oval may fold back inside the interval, which towers arrange with one real square root.
3. **Local data do not survive.**
   - (i) If $E$ is henselian for a convex valuation with real closed residue field, then $\mathcal T_M(E)$ is the real closure of $E$. Adjoining
     positive real roots gives a henselian field with divisible value group and real closed residue field, which is real closed.
   - (ii) For any reachable $E_j$ and finitely many valuations of residue characteristic 0, a real radical tower (roots of $\pm\pi$,
     with the sign chosen positive at the ordering) makes the target unramified at all of them (Abhyankar's lemma) and keeps
     $G^\infty$. A solvable extension meets $N$ only inside the fixed field of $G^\infty$.
   - So the only local datum of the target that every real tower preserves is the class of $c$, which is Theorem I's input. A
     Reichstein–Youssin type fixed-point argument at a real point is defeated, because real radicals kill inertia.

---

## 4. The restated break point

> **(Y-av)$_{R(t)}$, $R$ real closed.** No real $\mathcal T_M$-tower curve over $\mathbb P^1_R$ maps to a dessin curve $Y_\Pi=X_n/N_\Pi$ (over $\mathbb Q$) with
> nonsolvable, 4-real label monodromy and a sign-admissible real point at the tower's ordering.

- (Y-av)$_{R(t)}$ $\Rightarrow$ N1 for every 4-real target over $R(t)$ at once (Cor. Y1.1).
- It fails if $R(t)$ is replaced by $R(Y_\Pi)$ (Cor. Y2). Its content is therefore exactly that the fixed curves $Y_\Pi$ are **not
  reachable from genus 0** in the sign-admissible, nondegenerate way.
- *First instance (depth 1, $u=t$, $\Pi=(10;5,2,0)$).* Let $\lambda(u)$ be the real quadratic factorisation of $Z^{10}-uZ+u$ (the point of
  $\Lambda$ over $u$). Then
  $$\lambda\in\mathcal T_M(R(u))\iff\operatorname{Re}z\in\mathcal T_M(R(u))\ \text{for every nonreal root }z.$$
  - ($\Leftarrow$) $\lambda$ is fixed by the stabiliser of the five block sums $z+z'$, $2\operatorname{Re}z_k$.
  - ($\Rightarrow$) Over $R(u,\lambda)$ the block sums are a totally real $S_5$ quintic with one root $z+z'$ in $\mathcal T_M$. The other
    four are roots of a totally real quartic over $R(u,\lambda,z+z')$, reached by real radicals and a cubic trinomial.
  - Either side refutes (Y-av)$_{R(u)}$. So real-data $\mathrm{CRT}_{10}$ for this one trinomial over $\mathcal T_M(R(u))$ would already make
    $\mathcal T_M(R(u))$ not 4-real-free. Each $\operatorname{Re}z$ is a *silent* target over $R(u)$: $m(S_{10},c)=2$, attained by a point
    stabiliser. So Theorem I says nothing about it, and (Y-av) depends on silent targets, whose difficulty is of RD type
    (`Wall-Ladder.md`).
- **Net.** The order-sensitive part of N1 is carried by Theorem I and is already sharp. What remains is whether genus-0 towers
  reach the silent fields $k(Y_\Pi)$ (fields of unordered block partitions of trinomial roots) at a sign-admissible point. That is
  W3 again, but now for a **fixed, explicit, target-independent** family of curves over $\mathbb Q$.

## 5. What changes on the wall map

| Node | Before | After |
| --- | --- | --- |
| N1-key (`Wall-Arith.md` §5) | "non-isotrivial family of decisive curves"; tools blocked by unbounded degree | **corrected**: the family is isotrivial, the twist of a fixed $W_\Pi$ over $\mathbb Q$ (Thm T). Points are equivariant maps or specialisations of a fixed cover (Cor. T2). Mordell over function fields is the wrong tool; de Franchis gives finiteness per tower curve only |
| Lead I "base-specific property" | to be found | **made target-free** (Thm Y): it is (Y-av)$_E$, avoidance of decisive points on the countably many fixed curves $Y_\Pi$. **Unconditional scope**: it fails over $k(Y_\Pi)$ (Cor. Y2), so the property must be reachability from $R(t)$, not an intrinsic property of function fields of curves |
| N1, one-variable rungs | per family (totally real pencils, $\mathrm{CRT}_5$) | all 4-real targets over $R(t)$ at once, via (Y-av)$_{R(t)}$ (Cor. Y1.1) |
| Local / fixed-point obstructions | untried | **excluded** (§3.3): over henselian bases $\mathcal T_M$ is real closed, and real radicals kill inertia. Only $c$ survives, and Theorem I already uses it |
| Disproof side | target-specific: a family entirely missed (`Wall-Members.md`) | adds the target-free extreme (Y-av)$_\mathbb Q$: $M$ is 4-real-free. It implies the wall is false, and one decisive point over a number field in $M$ refutes it |
| Real-data CRT vs N1 | separate nodes (`Wall-Complex.md`) | linked: real-data $\mathrm{CRT}_{10}$ for $Z^{10}-uZ+u$ over $\mathcal T_M(R(u))$ $\Rightarrow\neg$(Y-av)$_{R(u)}$ (§4) |

**What this does not do.** It proves no membership and no non-membership in $M$. It does not decide (Y-av) over any rational
base. Cor. Y2 is an existence statement over $k(Y_\Pi)$, not over $\mathbb Q$ or $\mathbb Q(t)$.

## 6. Next

1. **(Y-av)$_{R(t)}$ at depth 1:** can a real $\mathcal T_M$-tower over $R(u)$ reach $\lambda(u)$, the real quadratic factorisation of
   $Z^{2q}-uZ+u$? Equivalently, can it reach the real parts of all its nonreal roots (§4, $q=5$)? This is a silent-target question
   about one explicit algebraic function per $q$. A proof that it fails for every tower would be the first unconditional real
   casus irreducibilis for trinomials.
   - The tools must distinguish $R(u)$ from $R(Y_\Pi)$ (Cor. Y2).
   - A computation is admissible only as a test of a written mechanism for this question, not as a search for towers.
2. Do **not** look for intrinsic invariants of reachable function fields (genus, gonality, Jacobians, real topology, local
   inertia). Cor. Y2 and §3.3 exclude them.
3. Do not enumerate rational points on $Y_\Pi$ (Cor. Y1.2 is a remark, not a work item).

## Not checked / caveats

- Theorem T is the standard description of the points of a twist. Its identification with digest 07's $C_K$ uses only the
  definition (2.1). The genus and gonality values are quoted from digest 07 and were not recomputed.
- De Franchis–Severi, Abhyankar's lemma, and "henselian + real closed residue field + divisible value group $\Rightarrow$ real closed"
  are standard and cited, not re-derived.
- Theorem Y (b)⇒(a) uses a separating block function when the block sums collide. Its existence is elementary, but it is not
  written out.
- In Cor. Y2 the label group is computed geometrically. Over $k=\mathbb Q$ the arithmetic group can only be larger, so it is $S_q$ too.
- §4's equivalence for $\lambda$ uses "one root of a totally real $S_5$ quintic gives all", via the quartic. For $q>5$ only the
  ($\Leftarrow$) direction is claimed.
