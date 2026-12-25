# Can solvable-point theorems supply honest forms at one generator? Only through curves of genus at most 4, and below high weight those carry no certificate

2026-12-23 · Claude Code (subagent: solvable points) · Front 4 · `[proof-review]`

Track T3: solvable and totally real points via local–global theorems. Notation as in AGENTS §2.1 (new names): $P$ is the
field of all PowerPoint-constructible reals, $P_{\rm Alg}=P\cap\overline{\mathbb Q}$, and $L=\mathbb R\cap\mathbb Q^{\rm solv}\subseteq P$
`[Lean]` (`Pptc/Solvable/Main.lean`). **No missing root is acquired.** The real closedness of $P_{\rm Alg}$, $M_8$ and $M$
stays open.

## Short answer

1. **Literature (§1).** The unconditional solvable-point theorems are:
   - Pál: every curve of genus 0, 2, 3 or 4 over any field;
   - Çiperiani–Wiles: genus one over $\mathbb Q$ with analytic rank $\le1$ or semistable Jacobian, locally soluble at all
     primes;
   - Wooley and successors: complete intersections whose dimension is enormous compared with the degree.

   None controls real places outside circle-method ranges (`Q1.md` (H*)). Open: whether $\mathbb Q^{\rm solv}$ is PAC or
   even ample, Taylor's question, and Pál's genus-one question over number fields. Totally real points *without* solvable
   control are plentiful: $\mathbb Q^{\rm tr}$ is PRC (Moret-Bailly; Green–Pop–Roquette), and so is $\mathbb Q^{\rm tr}_{\rm symm}$
   (`Wall-Sym.md`).
2. **The curves named in the task give nothing (Prop 3.1, Lemma 3.2).** These curves all have rational points and dense
   $L$-points by elementary means:
   - the twists $E_d$ of Elliptic Shifts Thm 1;
   - $E_t$ of Odd Towers Prop. E;
   - the quartic $E_{p,\Delta}$ of the Quadratic Layer;
   - Lemma F's $\Gamma_T$ with $m\le2$;
   - the curve $C^+_{s^2}$ of (HJ).

   The certificate needs points over $K$ with a prescribed coordinate, or over a prescribed thin class of abelian fields.
   No theorem in §1 produces those.
3. **Reality is not the obstruction (Prop 3.3).** On a curve of genus $\le4$ with a real point, one solvable point gives
   dense $L$-points. So the first clause of the pre-registered failure does not occur.
4. **The second clause does (Theorem 3.7).** Solvable-point theorems on curves act only through curves of genus $\le4$,
   which have geometric gonality $\le3$. On the certificate varieties:
   - fixed shifts force genus $\ge1+2^{m-1}(m-2)$ (Lemma 3.4), so at most two shifts can be fixed;
   - a fixed generator admits no such curve off the sign lines for $n\ge12$ (Offset Gonality Thm 1);
   - a moving generator of substitution degree $a\le n/12$ gives only one constant configuration (Offset Gonality
     Thm 5).
5. **Break point (§4).** Curves of genus $\le4$ carrying a moving generator of substitution degree $a>n/12$ together with
   $n-3$ honest forms, at most two of them constant. This is the genus-$\le4$ part of the high-weight stratum that Helper
   Gonality A leaves open. Generic generators have $a=\lceil(n-1)/2\rceil$, so this is the generic case.
6. **Missing theorem (§5).** Every statement that would let solvable-point theory close the wall implies the wall and is
   not known to follow from it:
   - Taylor's question for $S=\{\infty\}$;
   - $L$-points on the certificate varieties $V_K$;
   - high-weight genus-$\le4$ curves on them, for every $K$.

   The only target weaker than the wall in this direction is the *non-existence* of the break-point curves. It would close
   this lead.

## 0. Relevance gate

**Uniform statement.** Nearby Poles Thm 1 (`Wall-Nearby-Poles.md`; CLAIMS "Nearby Poles 1–2", audited in "Reciprocal
Lift, second audit", `[proof-audited]`): for $F\subseteq P$ and real algebraic $s$ with $[F(s):F]=n\ge5$, $n-3$ distinct
monic positive definite quadratics over $F$ that are squares at $s$ in $F(s)$ give $s\in P$. So the following statement
implies that $P_{\rm Alg}$ is real closed (PLAN-wall §0.3): "every real algebraic $s$ of degree $\ge9$ has $n-3$ honest
forms over some field inside $P$".

**Mechanism (named before any work).** Local–global theorems would give points over real fields inside $P$ on the curves
that the certificate problem produces. The candidates are Çiperiani–Wiles and its extensions, Pál, and Moret-Bailly with
real descent. The points would have to come in enough quantity, with the right local and positivity conditions, to give
$n-3$ honest forms at one generator.

**Pre-registered failure.** "The available theorems give points over solvable fields that are not real (or with
uncontrolled real places), or only on curves where Lemma F and quadratic-layer finiteness cap the count."

**Outcomes.**
- Success closes the wall for $P_{\rm Alg}$ through Nearby Poles.
- Failure must end in a scoped no-go, the precise missing theorem, and a comparison of that theorem with the wall.

The lead is on the wall map. PLAN-wall §4 lists "solvable points in genus one" among the ledger candidates, and
`Wall-Review-2026-12-22.md` lists "solvable-point mechanisms in genus one" as a live lead.

**Computation.** None was needed. The decided statements below are proofs from cited theorems, and no script was
written.

## 1. Literature: what is proved and what is open

### 1.1 Solvable points on curves

| Result | Statement and hypotheses | Real places | Status |
|---|---|---|---|
| Pál 2004, Thm 1.6 | Every smooth projective geometrically irreducible curve of genus 0, 2, 3 or 4 over any field $F$ has a point over a solvable extension of $F$ (via maps of degree $\le4$ to lines or conics). The same paper constructs curves without solvable points in every genus $g\ge40$, and in some smaller genera, over suitable fields. | not controlled | published |
| Pál 2013 | Genus one over a complete discretely valued field whose residue field is perfect of characteristic $p>0$, with a nonzero divisor of $p$-power degree: there is a solvable point. Pál conjectures that every genus-one curve over every field has one. | local only | published |
| Çiperiani–Wiles 2008, Thm 0.0.1 | $C$ of genus one over $\mathbb Q$, $E=\mathrm{Jac}\,C$, ${\rm ord}_{s=1}L(E,s)\le1$, and $C(\mathbb Q_p)\ne\varnothing$ for all primes $p$: there is a solvable point. | neither assumed nor controlled | published |
| — Thm 0.0.2 | The same with $E$ semistable in place of the rank condition. | same | published |
| — Thm 2.8.1 | $E$ semistable: every element of Ш$(E/\mathbb Q)$ splits over a solvable extension of $\mathbb Q$. | same | published |
| — method | Heegner points over ring class fields of imaginary quadratic fields. One can impose unramifiedness at finitely many primes not dividing $N$, but the method "does not allow us to pick an extension that is totally real" (introduction). Remark 2.8.2 proposes base change to a solvable totally real field for additive reduction; this was not carried out. | the fields contain an imaginary quadratic field | — |
| Kim 2026, Thm 1.7, Cor. 1.8 | $C$ of genus one over $\mathbb Q$, locally soluble at all places, $J$ semistable of squarefree conductor $N$, Ш$(J/\mathbb Q)[N]=0$: solvable point (through results on Kolyvagin's conjecture). | not controlled | preprint, `[conditional]` by the repo rule |
| Clark | Genus-one curves over $\mathbb Q$ with no $k^{\rm ab}$-point for a given number field $k$. For every $g\ge4$, a curve over $\mathbb Q$ with no $\mathbb Q^{\rm ab}$-point. | — | preprint (context only) |
| Khawaja–Siksek 2024 | Hyperelliptic $C/\mathbb Q$ with simple Jacobian and $3\le d\le g-1$: finitely many primitive degree-$d$ points (these include the points with group $S_d$ or $A_d$). | — | published |
| Khawaja–Siksek 2025 | If $g>(n-1)^2$ and there are infinitely many degree-$n$ points with group $S_n$ or $A_n$, then only finitely many degree-$n$ points have another primitive group. | — | published |
| Dolorfino 2026 | Curves of genus $\ge12$ over number fields: infinitely many degree-5 solvable points iff a degree-5 solvable morphism parametrizes them. All but finitely many arise in this way, and the genus bound is sharp. | — | preprint, `[conditional]` |
| Rawson 2024 | On curves of genus $\ge5$, the varieties $C^n/G$ parametrizing points with a fixed solvable Galois group are of general type (Thm 1, Cor. 1, unconditional). Under Bombieri–Lang their $K$-points are not Zariski dense (Thm 2); a fibre-type curve with dense points forces a map $C\to\mathbb P^1$ with group $G$ (Thm 3). **2026-12-25:** OpenAI's Dec 11 preprint (Thm C(i): strong Bombieri–Lang over every finitely generated field of characteristic 0) would remove the hypothesis. Then for every number field $K$, genus-$\ge5$ curve $C/K$ and solvable transitive $G\subseteq S_n$, the $K$-points of $C^n/G$ are not Zariski dense, and all but finitely many lie in the union $E$ of its positive-dimensional subvarieties not of general type. This is an upper bound only: no solvable point is produced, $\mathbb Q^{\rm solv}$ PAC and Taylor's question are untouched, $E$ is not classified or effective, and nothing is proved over $P$ (not finitely generated). | — | Rawson published. Non-density is now `[proof-review]` (inputs: the OpenAI preprint, unrefereed; statements and the number-field reduction read, proof not audited; Rawson Thms 1–3 read, proofs not checked); before this it was `[conditional]`. Log 2026-12-25 |

**Reading.** Points of bounded degree with solvable group come from maps of low degree (Khawaja–Siksek, Dolorfino).
Points of unbounded solvable degree are known to exist only in genus $\le4$ (Pál) and in genus one over $\mathbb Q$ under
the Çiperiani–Wiles hypotheses.

### 1.2 Higher dimension

- Wooley 2016, Thm 1.1: a smooth geometrically integral $X\subset\mathbb P^N$ over an algebraic extension of $\mathbb Q$
  with $\dim X\ge2^{2^{\deg X}}$ has a solvable point. The points are in general not real. Totally real versions exist only
  in circle-method ranges (Wooley Cors 4.5–4.6; `Q1.md` §(3a) and (H*)).
- Gómez-Gonzáles 2025/26: dense points of bounded resolvent-degree level on intersections of hypersurfaces, once the
  ambient dimension exceeds a polynomial in the numbers of hypersurfaces of each degree. Nothing is said about real
  points. Preprint.
- The certificate varieties are far outside these ranges. The twisted joint variety $X^K_{n,m}$ is a complete
  intersection of $nm$ quadrics in $\mathbb P^{nm+n+m}$, of dimension $n+m$ (`Wall-Joint-Variety.md`). The form surface
  $S_f$ is a surface of degree $2^{D-3}$ (`Wall-Offset-Certificate.md` Prop 3.1).

### 1.3 Prescribed real places

- Moret-Bailly 1989 and Green–Pop–Roquette 1995: $\mathbb Q^{{\rm tot},S}$ is PSC. For $S=\{\infty\}$, $\mathbb Q^{\rm tr}$ is
  PRC.
- Taylor 2004, Prop. 5.4: a smooth geometrically irreducible $X/\mathbb Q$ with points at the places of a finite set $S$
  has a $\mathbb Q_S$-point, where $\mathbb Q_S$ is the maximal extension in which $S$ splits completely. The Galois closure
  is free, but its group is not controlled.
- GJR17 and JR18 (read for `Wall-Sym.md` §5): $\mathbb Q^{\rm tr}_{\rm symm}$ is PRC. By Wall-Sym Thm S′, the wall is
  equivalent to $\mathbb Q^{\rm tr}_{\rm symm}\subseteq P$.

### 1.4 Open questions

No progress on any of these was found in searches covering 2018–2026. This is a search result, not a proof of absence.

- **$\mathbb Q^{\rm solv}$ PAC.** Equivalently, every absolutely irreducible $\mathbb Q$-variety has a solvable point.
  BSF13 §3.2 calls this "a long-standing open question", and even ampleness is unknown; Walsberg–Ye call it "a well-known
  open conjecture". Frey showed that $\mathbb Q^{\rm ab}$ is not PAC (FJ08 Cor. 11.5.7).
- **Taylor 2004, Question 5.5.** Under the hypotheses of Prop. 5.4, does $X$ have a $\mathbb Q^{\rm sol}_S$-point, where
  $\mathbb Q^{\rm sol}_S$ is the maximal solvable extension in which $S$ splits completely? Taylor: a positive answer
  "would have extremely important consequences ... I do not know if it is reasonable to expect one." BSF13 states it as:
  is $\mathbb Q^{{\rm tot},S}\cap\mathbb Q^{\rm solv}$ PSC?
- **Pál's question** for genus one over number fields, beyond Çiperiani–Wiles.
- **(CW$_{\rm TR}$)**, Çiperiani–Wiles over totally real solvable fields (digest S115.3), has not been carried out.

## 2. Where honest certificates live

**Setting.** $K=\mathbb Q(s)$ with $s$ real, $[K:\mathbb Q]=n\ge5$, and the Galois closure $N$ has group $G\supseteq A_n$
in its natural action. $f$ is the minimal polynomial of $s$, and $D=n$. By Wall-Sym Thm S′ these fields suffice for the
wall. The wall for $P_{\rm Alg}$ needs only $n\ge9$, since degrees $\le8$ over $P$ are done `[Lean]`
(`Pptc/Octic/Main.lean`).

**Definition 2.1.** $V_K$ is the variety over $\mathbb Q$ whose $B$-points, for a field $B$ of characteristic 0, are the
tuples $(p_j,r_j,\rho_j)_{j=1}^{n-3}$ with:
- $p_j,r_j\in B$ and $\rho_j\in(K\otimes_{\mathbb Q}B)^\times$;
- $\rho_j^2=(s\otimes1-p_j)^2+r_j^2$ and $r_j\ne0$;
- the pairs $(p_j,r_j^2)$ pairwise distinct.

The map $r_j\mapsto r_j^2$ sends $V_K$, $2^{n-3}$ to 1, onto an open subset of the $(n-3)$-fold product of the monic part
of the form surface $S_f$ of `Wall-Offset-Certificate.md`.

- $V_K$ is smooth and geometrically irreducible of dimension $2(n-3)$. Over $\overline{\mathbb Q}$ each factor is the
  $(\mathbb Z/2)^n$-cover $\rho_i^2=(s_i-p)^2+r^2$ of the $(p,r)$-plane, étale where all $\rho_i\ne0$. The $n$ branch
  polynomials are pairwise coprime and squarefree, hence independent modulo squares.
- $V_K(\mathbb R)\ne\varnothing$.
- $V_K$ is of general type for $n\ge7$: $S_f$ has canonical class $\mathcal O(D-6)$ (Certificate Prop 3.1), and finite
  covers do not lower the Kodaira dimension.

**Proposition 2.2 (points of $V_K$ over fields in $P$ are certificates).** If $V_K(B)\ne\varnothing$ for a real field
$B\subseteq P$, then $s\in P$. `[proof-review]`, from Nearby Poles Thm 1.

*Proof.* $G$ is primitive, so $K$ has no intermediate fields. If $K\subseteq B$, then $s\in P$. Otherwise
$K\cap B=\mathbb Q$, so $[B(s):B]=n$ and $K\otimes B=B(s)$. The forms $(T-p_j)^2+r_j^2$ are $n-3$ distinct monic
positive definite quadratics over $B$ that are squares at $s$ in $B(s)$. Nearby Poles Thm 1 gives $s\in P$. $\square$

**Remark (S115.7 does not apply here).** S115.7 (digest `ledger/digests/02_claude_core_status.md`) observed that solvable
points on genus-one curves over $P$ lie in $L$, so they add no number to $P$. That concerns curves whose points are the
numbers sought. On $V_K$ an $L$-point is a certificate, and it puts $s\notin L$ into $P$. Here the only question is
existence.

**Remark 2.3 (Taylor's question).** $V_K$ satisfies the hypotheses of Taylor's Question 5.5 for $S=\{\infty\}$. A
positive answer gives a point over $\mathbb Q^{\rm sol}_{\{\infty\}}=\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}\subseteq L$, so
$s\in P$ by Prop 2.2, for every $K$. Hence the wall for $P_{\rm Alg}$ holds, `[conditional]` on Taylor's Question 5.5.
This is a second proof of a known implication: `X1.md` Theorem X is conditional on (SR), which follows from Taylor's
question, and its Lean version is in `Pptc/Taylor/`; Wall-Sym Lemma P with S98.3 gives a third proof. What this proof
adds is that a partial positive answer would only be needed for the explicit varieties $V_K$.

## 3. Decided statements

### 3.1 The curves named in the task carry no information

**Proposition 3.1 (vacuity).** Each curve below has a rational point and a morphism to $\mathbb P^1$ over $\mathbb Q$ (or
over its field of definition $F\subseteq L$) of degree $\le4$. Hence its $L$-points are dense in its real locus.
`[proof-review]`
- (a) Lemma F's $\Gamma_T$: $w_j^2=(X-p_j)^2+q_j^2$ with $|T|=m\le2$ and positive definite forms
  (`Wall-Odd-Towers-General.md` Prop. F). The rational point lies over $X=\infty$, and the map is the $X$-coordinate, of
  degree $2^m$.
- (b) $E_d$: $y^2=X(X+d)(X+bd)$ (`Wall-Elliptic-Shifts.md` Thm 1). The rational points are the 2-torsion, and the map is
  the $X$-coordinate.
- (c) $E_t$ (Odd Towers Prop. E). The rational points are $(1:0:\pm1:0)$, and the map is given by twice one of them.
- (d) $E_{p,\Delta}$: $\sigma^2=\Delta w^4+2pw^2+1$ (`Wall-Quadratic-Layer.md` Lemma Q1). The rational points are
  $(0,\pm1)$, and the map is the $w$-coordinate.
- (e) $C^+_{s^2}$: $v^2=\prod_j(x+s_j^2)$ (Odd Towers (HJ)). The rational points are at infinity, and the map is the
  $x$-coordinate.

*Proof.* Take a rational parameter in the interior of the image of the real locus, away from branch values. The real
points of its fibre have residue fields of degree $\le4$, so they lie in $L$. Density follows as in the proof of
Prop 3.3. In (a) every fibre over a real $X$ is real, since the forms are positive. $\square$

So a theorem asserting (real) solvable points on these curves says nothing about the certificate problem. What the
certificate needs from them is this:
- (a) points of $\Gamma_T(K)$ with $X$ a generator (Prop. F);
- (b) a point $Q\in2E_{A,B}(K)$ with $x(Q)=s^2$ (the 2-descent of Elliptic Shifts);
- (c) a point $(\beta,\gamma,s)\in E_t(K)$ (Prop. E(ii));
- (d) some $w\in K^\times$ with $\sigma=2ws$ (Lemma Q1).

These are $K$-points with a prescribed coordinate, and $K$ is not solvable over $\mathbb Q$.

For (e), Odd Towers C′ needs points over one-step odd-tower fields $J$ whose $x$-coordinate generates $J$, together with
local conditions. Such a $J$ is real cyclic of degree $2^r$ and ramified only at one prime inert in $K$. The dense
quadratic points of (e) have rational $x$-coordinate and are useless. No theorem of §1 prescribes the Galois group of the
point field in this way:
- the Çiperiani–Wiles fields contain an imaginary quadratic field;
- Moret-Bailly and Taylor Prop. 5.4 control only local behaviour;
- Pál and Wooley control neither.

Clark's examples show that abelian points can fail to exist on curves over $\mathbb Q$, though not on $C^+$ itself.

**Lemma 3.2 (solvable over $K$ versus induced from $\mathbb Q$).** Let $K'/K$ be finite. Then
$K'\subseteq K\mathbb Q^{\rm solv}$ iff $K'=KE'$ for a number field $E'\subseteq\mathbb Q^{\rm solv}$, and then
$K'\cong K\otimes_{\mathbb Q}E'$. In particular, for $\delta\in K^\times$, $K(\sqrt\delta)\subseteq K\mathbb Q^{\rm solv}$ iff
$\delta\in\mathbb Q^\times K^{\times2}$. `[proof-review]`

*Proof.*
- Let $K'\subseteq KE$ with $E/\mathbb Q$ finite, Galois and solvable. $K\cap E$ is $\mathbb Q$ or $K$, since $G$ is
  primitive. It is not $K$, since $N$ is not solvable.
- So restriction ${\rm Gal}(KE/K)\to{\rm Gal}(E/\mathbb Q)$ is an isomorphism. The fixed field of a subgroup $H$ is
  $KE^H$.
- Take $E'=E^H$. The degree count gives $K\otimes E'\cong KE'$.
- In the quadratic case $E'=\mathbb Q(\sqrt d)$, so $K(\sqrt\delta)=K(\sqrt d)$ and $\delta\in dK^{\times2}$. $\square$

So a point over a solvable extension $K'$ of $K$ is a certificate only if $K'=KE'$ with $E'\subseteq L$. That is, it must
already be an $L$-point of the Weil restriction. Theorems over $K$ have no reason to produce induced extensions: Pál
applies over any field, and Çiperiani–Wiles has no analogue over general number fields. For example, $K(\sqrt s)$ is not
induced for generic $s$.

### 3.2 Reality is not the obstruction

**Proposition 3.3 (real points on curves of genus $\le4$).** Let $C$ be a smooth projective geometrically integral curve
of genus $g\le4$ over a field $F\subseteq\mathbb R$, with $C(\mathbb R)\ne\varnothing$. `[proof-review]`
- (i) Let $F$ be a number field with $F\subseteq L$. If $g=1$, assume in addition that $C$ has a point over a solvable
  extension of $F$; for $F=\mathbb Q$ this holds under the hypotheses of Çiperiani–Wiles Thm 0.0.1 or 0.0.2. Then $C(L)$
  is dense in $C(\mathbb R)$.
- (ii) Let $F\subseteq P$ and $g\ne1$. Then $C(P)$ is dense in $C(\mathbb R)$. This uses only real roots of polynomials of
  degree $\le8$ over $P$ (`Pptc/Octic/Main.lean`, `root_Pconstructible_deg8_coeffs`), not Pál's theorem.

*Proof.* It suffices to find a real field $F'$, inside $L$ for (i) and inside $P$ for (ii), and a nonconstant
$F'$-morphism $\pi:C\to\mathbb P^1$ of degree $\le4$. Take $t\in\mathbb P^1(F')$ in the interior of $\pi(C(\mathbb R))$. The
real points of the fibre over $t$ have residue fields of degree $\le4$ over $F'$, so they are solvable and real over $F'$
and lie in $L$, resp. $P$. Since $F'$ is dense in $\mathbb R$ and $\pi$ is a local homeomorphism on $C(\mathbb R)$ off
finitely many points, these points are dense. The map $\pi$ is found case by case.
- *$g=0$.* A line over $F$ through two real points of the conic gives a point over a real quadratic field $F'$, and
  $C\cong\mathbb P^1$ over $F'$.
- *$g=2$, or $g\in\{3,4\}$ hyperelliptic.* The canonical map has degree 2 onto a rational curve over $F$ with real
  points. For $g=2$ this curve is $\mathbb P^1$. For $g=3$ it is a conic, isomorphic to $\mathbb P^1$ over a real
  quadratic $F'$. For $g=4$ it is a twisted cubic, which has divisors of odd degree and so is $\mathbb P^1$ over $F$.
- *$g=3$, not hyperelliptic.* Project the canonical plane quartic from a point of $\mathbb P^2(F)$ off $C$. The degree is
  4.
- *$g=4$, not hyperelliptic.* The canonical model $C\subset\mathbb P^3$ has degree 6. First find a real point.
  - For (i): Pál gives $P_0\in C(E)$ with $E/F$ finite, Galois and solvable. The Galois closure of $E$ over $\mathbb Q$
    is solvable, since $F\subseteq L$. Embed $E\subseteq\mathbb C$ over $F\subseteq\mathbb R$, let $c$ be complex
    conjugation on $E$, and put $E^+=E^c\subseteq L$. Take the line through $P_0$ and $c(P_0)$, or the tangent line at
    $P_0$ if $c(P_0)=P_0$. It is defined over $E^+$.
  - For (ii): an $F$-plane through a general point of $C(\mathbb R)$ meets $C$ in a scheme of degree 6. A real point
    $P_0$ of it has residue field of degree $\le6$ over $F$, hence inside $P$. Take the tangent line at $P_0$.
  - In both cases the line meets $C$ in length $\ge2$. Projection from it is nonconstant, since $C$ spans
    $\mathbb P^3$, and has degree $\le4$.
- *$g=1$ in (i).* With $E,c,E^+$ as above, $P_0+c(P_0)$ (or $2P_0$) is a divisor of degree 2 over $E^+$. Riemann–Roch
  gives $\pi$ of degree 2. This is S115.1. $\square$

The digest entries S115.1 and S116.3 (old status "unchecked") give the $P$-versions in genus 1 (from a solvable point)
and in genus $\le7$ (from a $P$-rational divisor of degree 8). Prop 3.3 adds the $L$-version in genus $\le4$. The point
for this note is that real places cost nothing once a curve of genus $\le4$ sits on a certificate variety. In genus one
over $P$, the only open case is a curve without a low-degree divisor, which is (G1).

### 3.3 Fixed shifts

**Lemma 3.4 (W).** Let $F\subseteq\mathbb R$ and $K_F=F(s)$ with $[K_F:F]=n$. Let $T$ be a Galois-stable set of $m$ shifts
over $F$, and $\Gamma_T$ the curve of Lemma F. Let $Z/F$ be an integral curve with a rational map to
$R_{K_F/F}\Gamma_T$, that is, a point $(X,w)\in\Gamma_T(K_F\otimes_FF(Z))$, with $X\notin K_F$. Then the normalization of
$Z$ has geometric genus $\ge1+2^{m-1}(m-2)$ and geometric gonality $\ge{\rm gon}(\Gamma_T)$. For $m\ge3$ the genus is
$\ge5$, so neither Pál nor Çiperiani–Wiles applies to any curve of fixed-shift certificates. `[proof-review]`

*Proof.*
- Over $\overline F$, $K_F\otimes\overline F(Z)\cong\overline F(Z)^n$ through the $n$ embeddings. This gives $n$ points
  $(X_i,w_i)\in\Gamma_T(\overline F(Z))$, that is, rational maps $\psi_i$ from a component of $Z_{\overline F}$ to
  $\Gamma_T$.
- Since $X\notin K_F$, some $X_i$ is nonconstant, so $\psi_i$ is nonconstant.
- Genus cannot rise along a nonconstant map (Riemann–Hurwitz), and neither can gonality (`Wall-Offset-Gonality.md` §4).
- The genus of $\Gamma_T$ is Lemma F (`[proof-audited]`, CLAIMS "Odd Towers C′, E, F"). $\square$

For $m\le2$ this is the setting of Elliptic Shifts, Prop. E and the quadratic layer: at most two forms, and the quadratic
layer is finite for each generator (`Wall-Quadratic-Layer.md`, R-c). Applying the lemma to the constant shifts among
moving ones shows that a curve of genus $\le4$ with a moving generator carries at most two constant shifts.

### 3.4 Fixed generator

**Corollary 3.5.** Let $f$ be separable of degree $D\ge12$. Then every integral curve of geometric genus $\le4$ on $S_f$
lies in the sign lines, that is, the forms with a double root. Hence at a fixed generator $V_K$ contains no curve of genus
$\le4$, and solvable-point theorems on curves give no certificate there. For genus $\le1$ and $G\supseteq A_D$ this holds
already for $D\ge9$ (Certificate (G0)). `[proof-review]`, resting on Offset Gonality Thm 1 `[proof-review]`.

*Proof.* Genus $\le4$ implies geometric gonality $\le\lfloor(g+3)/2\rfloor\le3$. Apply Offset Gonality Thm 1 with
$b=2$: for $D\ge12$, $m=\lfloor D/4\rfloor-2\ge1$ and $B(1)=4>3$, so the curve misses $U_2$. The complement of $U_2$ in
$S_f$ is the sign lines. On $V_K$, each projection to a factor is either constant or a curve of genus $\le4$ in $S_f$.
The second is impossible because $r_j\ne0$. $\square$

### 3.5 Moving generator of low substitution degree

Write a moving generator as $Y=\varphi(x)$ in $K\otimes k_0(T)=k_0(T)[X]/(f)$, with $\varphi=A/B$ of degree $a$ and $B(x)$
a unit, as in Offset Gonality §5. Call the least such $a$ the **substitution degree** of $Y$.
- Always $a\le\lceil(n-1)/2\rceil$. Indeed $A(x)=Y\,B(x)$ is $n$ linear conditions on the $2a+2$ coefficients of $A,B$,
  and any nonzero $B$ of degree $<n$ gives a unit $B(x)$, since $f$ stays irreducible over $k_0(T)$.
- A generic element attains this bound: elements with smaller $a$ form a family of dimension $\le2a+1<n$.
- The weight $b\le2a$ of Helper Gonality A is comparable.

**Corollary 3.6.** Let $k_0\subseteq P$ be a real number field, and $T/k_0$ a geometrically integral curve of geometric
genus $\le4$ with a real arc. Let $Y=\varphi(x)$ have substitution degree $a$, with $J\ge a$ forms over $k_0(T)$ that are
positive definite on the arc and honest (or projectively honest) at $Y$. If $n\ge12a$, then after a varying real change
of slope, $\varphi$ and all the forms are constant (Offset Gonality Thm 5). So the curve carries only the certificates of
one configuration over $k_0$. `[proof-review]`, resting on Offset Gonality Thm 5 `[proof-review]`.

*Proof.* Thm 5 needs $m=\lfloor n/(4a)\rfloor-2\ge1$ and ${\rm gon}\,T<B(m)$. Genus $\le4$ gives
${\rm gon}\,T\le3<4\le B(m)$. The constant configuration is defined over $k_0$ by the descent step in the proof of
Thm 5. $\square$

### 3.6 The combined scoped no-go

**Theorem 3.7.** Let $n\ge12$. Let $Z$ be a geometrically integral curve of geometric genus $\le4$ over a real number field
$k_0\subseteq P$, mapping to the joint certificate variety of $K$. That is, $Z$ carries a generator $Y\in K\otimes k_0(Z)$
and $n-3$ distinct monic forms over $k_0(Z)$, positive definite on a real arc and honest at $Y$. Suppose $Z$ yields
certificates not already given by a single configuration over $k_0$. Then:
1. $Y$ is nonconstant, with substitution degree $a>n/12$ (Cors 3.5, 3.6; note $J=n-3\ge a$ when $a\le n/12$);
2. at most two of the forms are constant along $Z$ (Lemma 3.4);
3. the remaining forms move.

Hence Pál's theorem, Çiperiani–Wiles, Kim's preprint and Prop 3.3 give no certificate outside this stratum.
`[proof-review]`

Together with §1.2, this covers every published theorem that produces solvable points. Each one either acts on curves of
genus $\le4$ or needs a dimension far beyond that of the certificate varieties. The pre-registered failure holds in its
second clause and fails in its first.

## 4. The exact break point

**(GC$^{\rm hw}_n$).** For a field $K$ as in §2, is there a curve $Z$ as in Theorem 3.7 with substitution degree
$a>n/12$, at most two constant forms, and a real arc on which the forms are positive definite?

- **If yes for every $K$ with $n\ge9$:** Prop 3.3(ii) gives dense $P$-points on $Z$ if $g(Z)\ne1$, and Prop 3.3(i) gives
  dense $L$-points if $g(Z)=1$, $k_0\subseteq L$ and $Z$ has a solvable point. (For $g(Z)=1$ and $k_0\not\subseteq L$ one
  would need S115.1, old status "unchecked".) Prop 2.2 then gives $s\in P$, so $P_{\rm Alg}$ is real closed.
- **If no for all $n\ge n_0$:** solvable-point theorems on curves cannot produce certificates in degrees $\ge n_0$, and
  the lead is closed. By Wall-Sym Cor. S3 the wall has no first open degree, so the degrees below $n_0$ would be a finite
  list of tests, not a route.

**Where it sits.**
- Helper Gonality A leaves open "weight $\ge b_{\min}$ (everything with $9\le n\le27$); rigidly split helpers $k_t=1$;
  non-uniruled bases" (CLAIMS). (GC$^{\rm hw}$) is the part of the high-weight stratum with base gonality $\le3$.
- `Wall-Governing-Field.md` §4.4 asks for families over bases of genus $\le1$, "so that it can have dense rational
  points". For certificates, base points over fields inside $P$ are enough, and Prop 3.3 makes every base of genus
  $\le4$ with real points eligible; in genus 1 the base needs a solvable point. At low weight Helper Gonality A already
  treats bases of any genus through their gonality, so this widening matters only at high weight. I did not check
  whether the density machinery of GF works with base points over varying fields in $L$.
- `Wall-Helper-Gonality.md` §0 records that HN §5 counts the many-node stratum as having negative expected dimension,
  and that this count is heuristic. It was not tested here.

**Why it is smaller.** The high-weight stratum of Helper Gonality A allows any base whose points over $P$ are dense. Two
examples are any real map of degree $\le8$ to $\mathbb P^1$ (`Pptc/Octic/Main.lean`), and degree $<n$ under IH($<n$)
(`Wall-Ampleness-Ladder.md`). (GC$^{\rm hw}$) fixes the base genus at $\le4$. A complete negative answer would settle a
route on the wall map, namely the live lead of the 2026-12-22 review; it would not settle a wall node. It is not
exception-shaving: it is a statement about all degrees $n\ge n_0$, not a repair of a one-step no-go.

**For $9\le n\le11$.** Cor 3.5 needs $n\ge12$ in genus 2–4, and Cor 3.6 needs $n\ge12a\ge12$. In these degrees the only
exclusion is Certificate (G0), for genus $\le1$ at a fixed generator. These degrees are tests, not necessary cases (Wall-Sym
Cor. S3).

**What a non-existence proof could use.**
- *Per slot.* The values $Y_1,\dots,Y_n$ are $n$ distinct $k(Z)$-points of the curve $\Gamma_Q$: $w_j^2=Q_j(x)$ over
  $k(Z)$, which has genus $1+2^{J-1}(J-2)$ with $J=n-3$.
- *Isotrivial case.* Suppose $\Gamma_Q$ is isotrivial through an affine change of $x$. A curve of genus $\le4$ cannot
  map onto the constant model, so the $Y_i$ are an affine image of constants. That is a substitution of degree 1,
  excluded by Cor 3.6. This sketch assumes that the isomorphism to the constant model respects the $x$-coordinate; that
  is not proved here.
- *Non-isotrivial case.* The $k(Z)$-points are finite (Manin–Grauert). I know of no bound on their number below $n$.
- *Diagonal quadrics.* For shifts of the form $X^2+z_j$ (the Joint Variety case), eliminating $Y$ and $z$ leaves the
  intersection of the diagonal quadrics $w_{ij}^2+w_{kl}^2=w_{il}^2+w_{kj}^2$ in $\mathbb P^{nm-1}$, of dimension $n+m-2$.
  Varieties of this shape occur in Vojta's function-field solution of Büchi's problem (Vojta 2000). I did not examine
  whether his method bounds low-genus curves here: the source could not be reached from this session.

## 5. Missing theorems compared with the wall

| Statement | Implies the wall for $P_{\rm Alg}$? | Follows from the wall? |
|---|---|---|
| Taylor Q5.5 for $S=\{\infty\}$ (equivalently, in BSF13's form, $\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}$ PRC) | yes (Remark 2.3; `X1.md` Thm X; Wall-Sym Lemma P with S98.3) | not known; it concerns solvable fields, which the wall does not touch |
| $\mathbb Q^{\rm solv}$ PAC | not by any argument known here: its points on $V_K$ need not be real, and real descent (Prop 3.3) works only on curves of genus $\le4$ | no |
| $V_K(L)\ne\varnothing$ for all $K$ | yes (Prop 2.2) | no: the wall gives points over $P$, not over $L$ |
| (CW$_{\rm TR}$) or (Sol$_\mathbb R$): genus one over real number fields | not by itself: it acts only through genus-one curves on certificate varieties, which by Thm 3.7 can exist only in the high-weight stratum | no |
| (GC$^{\rm hw}_n$) for every $K$, $n\ge9$ | yes (§4) | no |
| non-existence of (GC$^{\rm hw}_n$) curves for $n\ge n_0$ | no | no (independent); it would close this lead |

**Answer to "is the missing theorem weaker than the wall?"** No. Every statement that would let solvable points close the
gap implies the wall and is not known to follow from it. The only decidable target weaker than the wall is the no-go in
the last row.

## 6. Checks

- No computation was run and no script was written.
- Sources read in full text:
  - Çiperiani–Wiles: statements, introduction, §2.8;
  - Taylor 2004 §5: Prop. 5.4 and Question 5.5;
  - Harris's notes on Moret-Bailly's theorem;
  - Rawson 2024;
  - BSF13 §3;
  - Walsberg–Ye, introduction.
- Abstracts read: Kim; Dolorfino; Gómez-Gonzáles; both Khawaja–Siksek papers; Pál 2013; Clark.
- Pál 2004: abstract, and Thm 1.6 as quoted by Wooley 2016 and Rawson 2024.
- Vojta 2000: not accessed. The author's file server could not be reached from this session.

## 7. What this changes on the wall map

| Node | Before | After |
|---|---|---|
| "Solvable points in genus one" (PLAN-wall §4 ledger candidate; 2026-12-22 review, live lead) | live; Çiperiani–Wiles is the only unconditional mechanism | **Subsumed by the gonality route.** Published solvable-point theorems on curves act only through curves of genus $\le4$. Theorem 3.7 confines those to moving generators of substitution degree $>n/12$ with moving forms. Recommendation: merge into the high-weight break point of Helper Gonality instead of keeping a separate front |
| Odd Towers (HJ) | open | unchanged; no solvable-point theorem prescribes the needed abelian fields (Prop 3.1(e)) |
| Elliptic Shifts Thm 1, Prop. E, quadratic layer | open beyond 2 forms | unchanged; their genus-one curves already have dense $L$-points (Prop 3.1) |
| Bases in GF §4.4 | genus $\le1$ | for certificates, bases of genus $\le4$ with real points are admissible (Prop 3.3); at low weight Helper Gonality A already covers them |
| Taylor $\Rightarrow$ wall | known (`X1.md`, Lean-conditional in `Pptc/Taylor/`) | a second proof through the explicit varieties $V_K$ (Remark 2.3) |
| Literature inventory | Çiperiani–Wiles, Pál, Wooley, GJR | adds Kim 2026 (preprint), Dolorfino 2026 (preprint), Khawaja–Siksek, Rawson and Clark; none applies |

## 8. Remarks on existing notes

- **`Wall-Ampleness-Ladder.md`, references.** The note cites Pál's J. Inst. Math. Jussieu paper (genus one over local
  fields) "for the low-genus status, from its introduction". The primary source for genus 0, 2, 3, 4 is Pál, Canad. J.
  Math. 56 (2004), Thm 1.6. This is a minor point.
- **Digest S115.2.** It states the Çiperiani–Wiles input as "E semistable or of analytic rank $\le1$, whose big-image
  $\ell$-components ($\ell\ge11$) lie in Ш". Thms 0.0.1–0.0.2 contain no big-image condition. They need genus one over
  $\mathbb Q$, rank $\le1$ or a semistable Jacobian, and $C(\mathbb Q_p)\ne\varnothing$ for all primes $p$. The extra
  condition is harmless, but the two statements should be reconciled. Neither theorem assumes or controls real points;
  S115 correctly adds $C(\mathbb R)\ne\varnothing$ separately.
- **`Wall-Review-2026-12-22.md`.** It calls Çiperiani–Wiles "the only unconditional" solvable-point mechanism in genus
  one. That is correct for genus one over $\mathbb Q$, since Kim's extension is a preprint. Pál's theorem is unconditional
  in genus 0, 2, 3, 4.

## References

**External.**
- M. Çiperiani, A. Wiles, *Solvable points on genus one curves*, Duke Math. J. 142 (2008), 381–464.
- A. Pál, *Solvable points on projective algebraic curves*, Canad. J. Math. 56 (2004), 612–637.
- A. Pál, *Solvable points on genus one curves over local fields*, J. Inst. Math. Jussieu 12 (2013), 31–42
  (arXiv:1202.2548).
- C.-H. Kim, *On the arithmetic of Tate–Shafarevich groups via Kolyvagin's conjecture*, arXiv:2609.15328 (2026).
- P. L. Clark, *Abelian points on algebraic curves*, arXiv:math/0604263.
- M. Khawaja, S. Siksek, *Primitive algebraic points on curves*, Res. Number Theory 10 (2024), art. 57
  (arXiv:2306.17772).
- M. Khawaja, S. Siksek, *A single source theorem for primitive points on curves*, Forum Math. Sigma (2025)
  (arXiv:2401.03091).
- M. Dolorfino, *The infinitude of degree five solvable points on curves*, arXiv:2611.40434 (2026).
- J. Rawson, *Some obstructions to solvable points on higher genus curves*, J. Théor. Nombres Bordeaux 36 (2024),
  1009–1019.
- T. D. Wooley, *Solvable points on smooth projective varieties*, Monatsh. Math. 180 (2016), 391–403 (arXiv:1501.01789).
- C. Gómez-Gonzáles, *Special points on intersections of hypersurfaces*, arXiv:2510.10272 (v3, 2026).
- L. Moret-Bailly, *Groupes de Picard et problèmes de Skolem II*, Ann. Sci. École Norm. Sup. (4) 22 (1989), 181–194.
- B. Green, F. Pop, P. Roquette, *On Rumely's local-global principle*, Jahresber. Deutsch. Math.-Verein. 97 (1995),
  43–74.
- R. Taylor, *Galois representations*, Ann. Fac. Sci. Toulouse Math. (6) 13 (2004), 73–119.
- L. Bary-Soroker, A. Fehm, *Open problems in the theory of ample fields*, in: Geometric and differential Galois
  theories, Sémin. Congr. 27, Soc. Math. France, Paris, 2013, 1–11 [BSF13].
- E. Walsberg, J. Ye, *Éz fields*, arXiv:2103.06919.
- M. D. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., Springer, 2008 [FJ08].
- W.-D. Geyer, M. Jarden, A. Razon, New York J. Math. 23 (2017), 1447–1529 [GJR17], and M. Jarden, A. Razon, Glasgow
  Math. J. 61 (2019), 373–380 [JR18]: full titles in `Wall-Sym.md` §5.
- P. Vojta, *Diagonal quadratic forms and Hilbert's tenth problem*, in: Hilbert's tenth problem: relations with arithmetic
  and algebraic geometry (Ghent, 1999), Contemp. Math. 270, Amer. Math. Soc., 2000, 261–274.

**Repository.**
- `notes/algebraic/Wall-Nearby-Poles.md` (Thm 1).
- `notes/algebraic/Wall-Offset-Certificate.md` (Thm P, Prop 3.1, (G0)).
- `notes/algebraic/Wall-Offset-Gonality.md` (Thm 1, §4, Thm 5).
- `notes/algebraic/Wall-Helper-Gonality.md` (Thm A).
- `notes/algebraic/Wall-Governing-Field.md` (§4.4).
- `notes/algebraic/Wall-Joint-Variety.md`.
- `notes/algebraic/Wall-Odd-Towers-General.md` (C′, (HJ), Props E, F).
- `notes/algebraic/Wall-Quadratic-Layer.md` (Q1, R-c).
- `notes/algebraic/Wall-Elliptic-Shifts.md` (Thm 1).
- `notes/algebraic/Wall-Sym.md` (Thm S′, Lemma P, Cor. S3).
- `notes/algebraic/Wall-Ampleness-Ladder.md`.
- `notes/algebraic/Q1.md` (§(3a), (H*)).
- `notes/algebraic/X1.md` (Theorem X).
- `notes/algebraic/ledger/digests/02_claude_core_status.md` (S115.1, S115.7, S116.3).
- `notes/algebraic/Wall-Review-2026-12-22.md`.
- `notes/algebraic/PLAN-wall.md` (§0.3, §4).
- `Pptc/Solvable/Main.lean`, `Pptc/Octic/Main.lean`, `Pptc/Taylor/`.
