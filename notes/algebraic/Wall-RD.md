# Wall-RD: what an "RD is unbounded" hypothesis can and cannot prove

2026-12-19, Claude Code (Opus 5.5), answering Jason's question: *"Is there anything we can prove that's conditional on RD
(as in Hilbert's question) being unbounded, or would this only give negative results?"* Write-first. No computation.
This note collects the RD-conditional results scattered over `Wall-Arith.md`, `Wall-Ladder.md` and `Wall-Members.md`, states
the scope of each, and adds one consequence (Theorem W, §3).

**Relevance gate (AGENTS §5).**
- (i) Uniform statement: "a hypothesis on $\mathrm{RD}$ decides, or constrains, the wall for $M$, $M_8$ or $P$".
- (ii) Outcomes:
  - if some RD hypothesis implies a positive or negative answer, that is a conditional settlement of the wall;
  - if not, the exact list of what it does imply fixes the place of RD on the wall map.
- **Outcome: the second.** RD hypotheses do not decide the wall. They give three kinds of results:
  - positive theorems about *other* fields (transcendental bases);
  - exclusions of proof methods for the wall;
  - one dichotomy and one structural constraint (Theorem W) on what the wall would have to look like if true.

---

## 0. Short answer

| Kind | Statement (conditional on $\mathrm{RD}(n)>\rho$ for some $n$) | Type | Source |
| --- | --- | --- | --- |
| Positive, but about other fields | $\mathcal T(F_0(c^0))$ is **not** real closed for generic $c^0$, even for $F_0=\mathbb R_{\rm alg}$. So countable archimedean fields containing $L$ that are closed under all real trinomial roots and are not real closed **exist** | non-closure theorem | `Wall-Arith.md` Thm 3(2) |
| Positive, one variable | $T_{0^+}(\mathbb R(t))$ is not real closed, and $T_\mathbb C(\mathbb C(t))$ is not algebraically closed: a real (resp. complex) casus irreducibilis for trinomials over a one-variable function field, with transcendental constants | non-closure theorem | `Wall-Ladder.md` Thm E, Cor. 2.2 |
| Positive, model theory | the axiom scheme "ordered field + intermediate value property for every trinomial $x^d+ax+b$ (+ solvable steps)" does **not** imply real closedness | independence | §1 below |
| Positive, separation | with $\mathrm{RD}(6)=2$ (Hilbert's sextic conjecture): over generic bases $\mathcal T_M\subsetneq\mathcal T_{M_8}$ | separation off $\mathbb Q$ | §1 below |
| Negative (methods) | every **base-agnostic** proof of the wall is excluded: first-order arguments, density/PRC arguments without number-field input, the whole L1 apparatus, base-agnostic member selection | no-go for proof classes | `Wall-Arith.md` §3.1, `Wall-Members.md` Thm R |
| Dichotomy | **either** the wall fails, **or** a one-variable rung $A^{(j)}$ fails for some $j<n_0$ (a real casus irreducibilis for trinomials over $R_j(t)$, $R_j$ archimedean real closed of transcendence degree $j$) | disjunction | `Wall-Ladder.md` Cor. 3.3(1) |
| Structural constraint on $M$ | if the wall holds, no **finite** library of constructions handles a Zariski-dense set of integer degree-$n$ polynomials. Template complexity is unbounded, and grows at least linearly in the height | constraint on any proof | **Theorem W**, §3 (new) |
| Cannot do | disprove the wall; prove it; separate $M$, $M_8$, $P$ | — | §4 |

So the answer to "only negative results?" is: **over $\mathbb Q$, yes.** RD gives method exclusions and a constraint on the
shape of a proof (Theorem W). It gives no statement about membership in $M$, $M_8$ or $P$. The positive results it gives are
about fields of positive transcendence degree. The reason is structural (§4): RD is a geometric invariant that vanishes on
every finite extension of a number field, and specialisation carries constructions downward but never carries
non-constructibility.

Here $\rho(\mathcal T_M)=1$, $\rho(\mathcal T_{M_8})=4$, and $\rho(\mathcal T_{P,\rm alg})=\max(4,m)$ with $m$ the largest
number of essential parameters of an algebraic toolkit engine (`Wall-Arith.md` §0). $n_0$ is the least $n$ with
$\mathrm{RD}(n)>\rho$. **No $n$ with $\mathrm{RD}(n)>1$ is known.** Every row above is `[conditional]` on the Hilbert–Segre
expectation, except where §3 states an unconditional form.

---

## 1. The positive statements, with scope

**1.1 Non-closure over transcendental bases** (`Wall-Arith.md` Thm 3(2), `[proof-review]`, conditional). For every
$F_0\subseteq\mathbb R_{\rm alg}$ and every generic $c^0\in\mathbb R^{n_0}$ at which $f_{c^0}$ has a real root, $\mathcal T(F_0(c^0))$
is not real closed.
- *Scope.* The base has transcendence degree $\ge1$. With $F_0=\mathbb R_{\rm alg}$ the field contains every real algebraic number
  and still fails, at the root of the generic polynomial.
- This is a genuine existence theorem. Fields closed under every step of the toolkit's algebraic part, and not real closed,
  exist.

**1.2 One variable** (`Wall-Ladder.md` Thm E(1), Cor. 2.2, `[proof-review]`, conditional). $A_\mathcal S(\mathbb C)$,
$\mathbf H(\mathbb R)$ and $A_\omega(\mathbb R)$ each imply $\mathrm{RD}\equiv\rho$. So, conditionally:
- some algebraic function of one complex variable is not an iterated composition of trinomial roots and rational
  operations with complex constants;
- some real algebraic germ at $0^+$ over $\mathbb R(t)$ is not reachable by real trinomial roots.
- *Scope.* The constants are transcendental: the Steinitz step-up needs $\overline{K(c_{\le j})}\cong K$. With algebraic constants
  (rungs $A(\overline{\mathbb Q})$, $\mathbf H(\mathbb R_{\rm alg})$) RD says nothing.

**1.3 Model theory** (`[proof-review]`, from 1.1). Let $\Sigma$ be the first-order scheme of ordered fields with, for each
$d$, the axiom "if $x^d+ax+b$ changes sign on $[p,q]$, it has a root in $[p,q]$", plus witnessed solvable steps as in
`Wall-Ladder.md` Remark 1.3. The field $\mathcal T_M(F_0(c^0))$ of 1.1 is a model of $\Sigma$: a sign change between elements of
the field gives a real root in $\mathbb R$, and that root lies in the field. So, conditionally, $\Sigma\nvdash\mathrm{RCF}$.
- Unconditionally: $\Sigma\vdash\mathrm{RCF}$ implies the wall for $M$ (take the model $M$) **and** $\mathrm{RD}\equiv1$
  (`Wall-Arith.md` Thm 3(1)). So the first-order form of MO 518307 is at least as hard as "$\mathrm{RD}\equiv1$", and a "no" to it
  would follow from either $\mathrm{RD}(n)>1$ for some $n$ or the failure of the wall.

**1.4 Separation off $\mathbb Q$** (conditional on $\mathrm{RD}(6)=2$). For generic $c^0\in\mathbb R^6$ with a real root,
$\mathcal T_M(\mathbb Q(c^0))\not\ni$ that root (1.1 with $n_0=6$), while $\mathcal T_{M_8}(\mathbb Q(c^0))$ contains it (one
degree-6 step). Over $\mathbb Q$ the corresponding question, $M\ne M_8$, is untouched (§4).

---

## 2. The negative statements, with scope

These are recorded in `Wall-Arith.md` §3.1, `Wall-Ladder.md` §§2–3 and `Wall-Members.md` Thm R. In one line each:
- **Base-agnostic proofs** are excluded: any argument that would also prove "$\mathcal T(k)$ is real closed" for some purely
  transcendental $k$ of transcendence degree $\ge n_0$. This covers first-order proofs from the closure axioms (1.3), PRC-type
  density arguments without number-field input, Mordell/Faltings-type finiteness, and all of L1 (`Wall-L1.md`, `Wall-A5.md`).
- **Geometric one-variable nodes** with transcendental constants are false (1.2). What survives are the bottom rungs, with
  algebraic constants.
- **Member selection** that does not use the base's arithmetic is excluded (`Wall-Members.md` Thm R).
- **What survives:** L2-arithmetic proofs, which use isolated real places, Belyi, or global-field existence theorems
  (`Wall-Arith.md` §3.1 "Not excluded"). Pop's "$\mathbb Q^{\rm tr}$ is PRC" is the model.

---

## 3. Theorem W: a proof of the wall cannot be uniform on any Zariski-dense set `[proof-review]`

This is the one new consequence. It is a statement about **rational and integer** coefficient vectors, which is where the
wall lives, and not only about generic points.

**Templates.** Fix a finitely generated field $K\subset\mathbb R_{\rm alg}$, the constants. A **template** $\tau$ for the class
$\mathcal T$ is a finite tower of *generic* steps over $K(c)=K(c_1,\dots,c_n)$:
$$K(c)=\mathcal E_0\subset\mathcal E_1\subset\dots\subset\mathcal E_m,\qquad \mathcal E_j=\mathcal E_{j-1}(Y_j).$$
Here $Y_j$ is a root of a step polynomial $p_j\in K[c,Y_{<j}][x]$. Each step is one of:
- (T) a trinomial;
- (S) a polynomial whose Galois group over $\mathcal E_{j-1}$ is solvable;
- (O) for $M_8$, a polynomial of degree $\le8$;
- for $P_{\rm alg}$, an engine family.

Each step also carries a selection rule, "the $i_j$-th real root". For $c\in\mathbb R^n$, $\tau$ is **valid at $c$** if every
denominator is nonzero and each specialised step polynomial has at least $i_j$ real roots. The value $\theta_\tau(c)$ is then
defined. If $c\in K^n$ and $K\subseteq\mathcal T(\mathbb Q)$, then $\theta_\tau(c)\in\mathcal T(\mathbb Q)$. For (S), the specialised
polynomial's roots generate a residue extension whose group is a subquotient of a solvable group, so it is solvable. Put
$$S_\tau=\{c\in\mathbb R^n:\ \tau\text{ valid at }c,\ f_c(\theta_\tau(c))=0\}.$$
This set is semialgebraic, defined over $K$, since "the $i$-th real root" is first-order.

A finite set of templates is a finite **library**. Templates are what a "fixed construction with the coefficients as
sliders" is, restricted to the algebraic toolkit.

**Theorem W.** Let $n\ge1$ and $\tau$ a template.
1. *(unconditional)* If $S_\tau\cap\mathbb Q^n$ is Zariski-dense in $\mathbb A^n$, then $\mathrm{RD}(n)\le\rho(\mathcal T)$.
2. *(conditional on $\mathrm{RD}(n)>\rho$)* $S_\tau$ lies in a proper real algebraic subset $Z_\tau\subsetneq\mathbb A^n$. Hence,
   **if the wall for $\mathcal T$ holds**, then for every finite library $\tau_1,\dots,\tau_N$, with any constants from
   $\mathcal T(\mathbb Q)$, the integer vectors $c\in\mathbb Z^n$ at which $f_c$ has a real root that no $\tau_i$ produces form a
   Zariski-dense set.
3. *(quantitative, conditional)* Let $D_i$ be the degree of a nonzero polynomial vanishing on $S_{\tau_i}$. If the library
   produces a real root of $f_c$ for every $c\in\mathbb Z^n\cap[-B,B]^n$ at which $f_c$ has one, then $\sum_iD_i\ge(2B+1)/2$.
   For $n$ even, the factor $\tfrac12$ comes from the vectors with $c_n<0$, which always have a real root.

*Proof.*
1. A semialgebraic subset of $\mathbb R^n$ with empty interior has dimension $<n$. Its Zariski closure then has dimension
   $<n$, so it contains no Zariski-dense set. Hence $S_\tau$ has nonempty interior $U$. Generic points are dense, so pick
   $c^0\in U$ generic. On a neighbourhood of $c^0$ the template is a real $\mathcal T$-tower over $K(c)$ whose last entry
   is a root of $f_c$. That is an L0 construction on an open set, and `Wall-Arith.md` Cor. 2 gives $\mathrm{RD}(n)\le\rho$.
   - Validity at the generic point is automatic. Evaluation at $c^0$ is an isomorphism, so the (S) steps stay solvable.
2. This is the contrapositive of 1, applied to $S_\tau$ itself: it is not Zariski-dense, so its Zariski closure is proper.
   - A finite union of proper subvarieties is proper. The set of $c\in\mathbb Z^n$ at which $f_c$ has a real root is Zariski-dense.
     It contains all of $\mathbb Z^n$ for $n$ odd, and all $c$ with $c_n<0$ for $n$ even. Removing a proper subvariety leaves
     a Zariski-dense set.
   - The wall is used only to say that each such $c$ is covered by *some* template, which then has to lie outside the finite
     library.
3. By Schwartz–Zippel, a nonzero polynomial of degree $D$ vanishes at no more than $D(2B+1)^{n-1}$ points of the box. The
   box contains at least $(2B+1)^n/2$ vectors $c$ at which $f_c$ has a real root. $\square$

**What Theorem W says about the wall.**
- *If the wall holds and $\mathrm{RD}(n)>1$*, the constructions that put real roots of integer degree-$n$ polynomials into $M$
  are **Zariski-wild**. Any fixed construction works only on a proper subvariety, and the number or degree of
  constructions needed up to height $B$ grows at least linearly in $B$. A proof of the wall must produce towers whose shape
  or constants vary with $c$ in a way that no algebraic family captures. This is the content of "L2-arithmetic" made
  quantitative at rational points. Pop-type proofs are like this: the totally real points come from Moret-Bailly and are not
  algebraic in the data.
- *Unconditional reading of W(1):* a single construction that works for a Zariski-dense set of rational degree-$n$
  polynomials, even a sparse one, would prove $\mathrm{RD}(n)\le1$. That would be a major result on Hilbert's 13th problem.
  So the project should not expect one, and should treat any apparent one as an error to locate, in every degree $n\ge6$.
- *Quintics are exempt.* $\mathrm{RD}(5)=1$, so Theorem W says nothing about the first open case, totally real quintics.
  This agrees with `Wall-Arith.md` §5: N1 is about reality, not RD.
- For $M_8$ the threshold is $\mathrm{RD}(n)>4$. Hilbert's conjectured values ($\mathrm{RD}(6)=2$, $\mathrm{RD}(7)=3$,
  $\mathrm{RD}(8)=\mathrm{RD}(9)=4$; `[cited from memory]`) all lie at or below that threshold, so no classical conjecture
  makes Theorem W bite for $M_8$. For $P_{\rm alg}$ the threshold is $\mathrm{RD}(n)>\max(4,m)$.
- *Scope.* Theorem W is about the algebraic toolkit. Constructions through the transcendental primitives of $P_{\rm all}$
  ($\exp$, $\log$, arc length) are not templates in this sense, and Theorem W says nothing about them.

---

## 4. Why no RD hypothesis reaches $M$, $M_8$ or $P$ themselves

1. **RD vanishes on number fields.** Over $\mathbb C$ a finite extension of number fields splits, so its RD is $0$
   (`Wall-Arith.md` §3.3). No RD bound, upper or lower, says anything about one number field. RD is the first invariant on
   the S98 list of "void on fields containing $L$" that is non-void in positive transcendence degree.
2. **Specialisation is one-way.** A tower over $K(c)$ specialises to towers at almost all points (`Wall-L1.md` Thm A). The
   failure of every tower at the generic point does **not** specialise. $\mathbb Q^n$ is countable, and each rational point
   can use its own tower. Theorem W shows exactly what a transfer would need: some algebraic uniformity of the towers on a
   Zariski-dense set of rational points. Wall-true plus RD-unbounded forbids that uniformity. So an argument of the form
   "RD unbounded $\Rightarrow$ wall false" would have to supply uniformity from elsewhere, and none is in sight.
3. **RD upper bounds do not prove the wall either.** The known upper bounds (Hamilton, Sylvester, Hilbert, Wolfson,
   Sutherland: $\mathrm{RD}(n)\le n-\alpha(n)$) are complex Tschirnhaus constructions. Their real versions fail on signature
   conditions: $\operatorname{Tr}y^2>0$ blocks Bring–Jerrard on totally real quintics (`PLAN-wall.md` A3). And they would
   need $\mathrm{RD}\le1$ to feed $\mathcal T_M$.
4. **The dichotomy is the strongest bridge.** By `Wall-Ladder.md` Thm L, $\mathrm{RD}(n_0)>1$ gives
   $\neg W^{(0)}\vee\exists j<n_0\ \neg A^{(j)}$. Deriving "wall false" would require proving every rung $A^{(j)}$, $j<n_0$, under
   the RD hypothesis. Theorem E(3) suggests some rung fails anyway, so the dichotomy does not single out the wall.

**Net.** The only things RD can do for the project are the ones it already does: exclude proof classes, and say where a
proof of the wall would have to get its non-uniformity (number-field arithmetic, Theorem W). The one-variable rungs and
N1 remain the places where an *unconditional* version of these exclusions could be proved (`Wall-Ladder.md` §5,
`Wall-BaseChange.md`).

## Not checked / caveats

- Farb–Wolfson's tower bound and the list of known RD upper bounds are used as in `C1.md` §5 and `G1.md`. They were not
  re-derived here.
- Theorem W(1) uses "semialgebraic of full dimension $\Leftrightarrow$ nonempty interior" and "dimension of a semialgebraic set
  equals the dimension of its Zariski closure" (Bochnak–Coste–Roy, Ch. 2). Both are standard.
- 1.3 assumes `Wall-Ladder.md` Remark 1.3's witnessed form of solvable steps, which is first-order. For the pure trinomial
  scheme (no solvable steps) the same argument applies to the trinomial-only closure.
- Theorem W(3)'s degrees $D_i$ are not bounded here in terms of the template. Effective real algebraic geometry bounds them,
  but no explicit bound is claimed.
