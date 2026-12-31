# Audit of Cyclic Torsion and Prescribed Frobenius

2026-12-30 UTC · Claude Code (Opus) · Front 4 · full $P$ · independent audit of two Codex drafts

Sources: [Cyclic Torsion](Wall-Cyclic-Torsion.md) and
[Prescribed Frobenius](Wall-Prescribed-Frobenius.md), both added in
commit `2d3bc95` without ledger entries or the computations their §0/§1
test plans announce. This note supplies the audit and the controls
([script](scripts/WALL_cyclic_torsion_controls.gp),
[output](scripts/WALL_cyclic_torsion_controls_out.txt)).

## 0. Relevance gate

The active assignment ([INDEX](ledger/INDEX.md)) is the point test of
[Global Factors §8.3](Wall-Global-Factors.md#L852): a totally positive
primitive $u$ in a real cyclic 2-power helper $H$ with $1+ut^2=w^2$ in
$KH$. Cyclic Torsion claims a uniform no-go for one class of
constructions of such points (torsion and division from lower layers).
Prescribed Frobenius claims that the sufficient target for the full wall
may carry arbitrary unramified local types, which Cyclic Torsion §5 uses
(3 inert). If either fails, the exclusion or the target restriction is
withdrawn. Every check below is a check of a step in a written proof
(AGENTS §5.2, first bullet).

## 1. Cyclic Torsion: verdict **sound in its stated scopes** [proof-audited]

Checked line by line.

* **§1.** With $a=-1/t^2$, $N(1+Ut^2)=N(t)^2f(U)$. For an odd-order
  class $b[P-O]=0$ the function $A+yB$ has norm $A^2-fB^2=-\mathrm{lc}(B)^2
  (X-u)^b$, so $u-a$, hence $1+ut^2$, is a square in $KH$. Correct.
* **§2 lemma.** Formal torsion over $E$ with $e\mid2(p-1)$: valuations
  are multiples of $1/e\ge1/(2(p-1))$; order $p^2$ is impossible, and at
  $r=1/(2(p-1))$ the output of $[p]$ has valuation $pr<1+r$ (no
  cancellation) or exactly $1+r$ (cancellation), in both cases above
  $1/(p-1)$, hence non-torsion. The bound $v(U^{[p]}-U_0^{[p]})\ge\min(1+r,pr)$
  and $2pr=1+2r$ are right. The $\chi$-action follows from
  $(\zeta^c-1)/(\zeta-1)\equiv c$. Control **CT1**: on 11a1 at 5 the two
  roots of $\psi_5$ with $v(x)=-1/2$ form $5x^2+5x-29$ over
  $\mathbb Q(\sqrt5)$, no root has $v(x)=-1/4$, and $x(2T)$ is the
  conjugate of $x(T)$, as $\chi(\zeta\mapsto\zeta^2)=2$ predicts [exact].
* **§3.** All $E$-points of $C'$ meet the smooth locus because the
  reduced branch points have odd degree $>1$ and $E$ has 2-power
  residue degree. Control **CT2**: a degree-9 field with 3 inert and a
  primitive $a$ with $F\equiv(\text{cubic})^3\pmod 3$; $\bar F$ has no
  root in $\mathbb F_{3^{2^k}}$, $k\le4$ [exact]. The Abel map should be
  read as $C'^{\rm sm}_{\mathbb Z_p}\to\mathcal N$, with $\mathcal N$ the
  Néron model over $\mathbb Z_p$ of $\operatorname{Jac}(C'_{\mathbb Q_p})$,
  then base-changed to $\mathcal O_E$. That is what the text means by
  "the base change of the model over $\mathbb Z_p$", and it is enough for
  the formal-kernel statement. The two short-relation tests are correct.
  A function in $L(\ell O)$, $\ell<n$, is a polynomial in $z$, so its zero
  divisor is $\iota$-stable. Also $\tau B=2B$ contradicts preservation of
  the $\ell^1$ norm.
* **§4.** The ramification index divides $4m_p\mid2(p-1)$. Control
  **CT4**: for $q=17,41,73$ and the real cyclic quartic $J$, adjoining
  square roots of uniformizers layer by layer gives $e=4,8,16$, so the
  worst case $4m$ is attained and still divides $2(q-1)$ [exact]. Part 1
  (both ranges), the cocycle identity, the Euclidean-equality step and
  part 2 with $\sigma=\tau^{m/2}$ fixing $\sqrt p$ are correct. One
  remark: in part 1 an inertia element may move $\sqrt p$. This is
  harmless because the argument applies $\sigma$ to the divisor on $C'$
  directly, where torsion and same-reduction are both preserved.
* **§5.** Control **CT3** recounts $3$ and $3+6+6+3=18$ by enumerating
  signed reduced divisors over $\mathbb P^1(\mathbb F_3)$ up to the
  global sign [exact]. The pigeonhole uses lengths $2$ and $4$ against
  $n\ge7$ and $n\ge13$. At $p=3$, $\chi(\tau)=2=-1$ is available, and
  multiquadratic layers keep $e\mid4$.

**Scope, unchanged.** Torsion points and classes divisible from proper
subfields cannot give a primitive $u$ when the helper's ramified primes
are inert in $K$ ($n\ge5$ for torsion, $n\ge7$ for division). Pooled
quadratic torsion settings with coefficients in $\mathbb Q_3$ number at
most 18 when 3 is inert and $n\ge13$. Nothing is said about
non-torsion points, about helpers ramified at primes that split in $K$,
or about the offset route as a whole.

## 2. The exact condition left by Cyclic Torsion

Cyclic Torsion §6 says that the condition needed is "divisibility by two".
It can be stated exactly. For the odd-degree model $C:y^2=f(x)$ with
$f=N_{K/\mathbb Q}(x-a)$ and a field $F$ of characteristic zero, the
$x-T$ map
$$
\delta:\operatorname{Jac}(C)(F)/2\to(K\otimes F)^\times/(K\otimes F)^{\times2},
\qquad [P-O]\mapsto x(P)-a ,
$$
is **injective**. This is Cassels for genus two and
Schaefer, *2-descent on the Jacobians of hyperelliptic curves*,
J. Number Theory 51 (1995), in general (citation from memory, not re-checked
against the paper; see also [this thesis exposition](https://fse.studenttheses.ub.rug.nl/21636/1/mMATH_2020EvinkT.pdf)). Injectivity uses the rational Weierstrass point at infinity.
With $a=-1/t^2$ we have $u-a=t^{-2}(1+ut^2)$, so for $P=(u,v)\in C(H)$,
$$
1+ut^2\in(KH)^{\times2}\iff[P-O]\in2\operatorname{Jac}(C)(H).          \tag{$\ast$}
$$
[proof-review, standard descent]. So the direct test of the assignment asks
for a point of $C$ over an admissible helper, with primitive totally
positive $u$, whose class is twice an $H$-rational class. By
Cyclic Torsion §4 this class has infinite order and is new modulo
division from proper subfields. Global Factors §8.3 replaces the
global condition $(\ast)$ by local tests and §8.2. In the language of
$(\ast)$, the local tests put $\delta([P-O])$ in a Selmer-type subgroup,
and §8.2 shows that subgroup is trivial. This is a restatement, not
progress. It tells a future session that 2-descent tools on
$\operatorname{Jac}(C)$ over $H$ apply directly to the point problem.
No such tool yet produces the required point.

## 3. Prescribed Frobenius: verdict **no error found; partly audited**

* **§2.1** [proof-audited]. The greedy subspace bound
  $lp^{l/2+i}<p^l$ holds for $i\le R<l/4$, $l\ge16$. Chevalley–Warning
  applies to forms of degrees $1,\dots,r$ in $R+1$ variables. A nonzero
  vector of $W$ generates the field, and lifting with
  $e_1=\dots=e_r=0$ gives $p_1=\dots=p_r=0$ exactly. Control **PF1**:
  for genus two ($r=3$, $R=6$, $l=44$) and $p=2,3$ the zero count in
  $W$ is $\equiv0\pmod p$, a nonzero zero generates
  $\mathbb F_{p^{44}}$, and the lifted polynomial is irreducible mod $p$
  with $p_1=p_2=p_3=0$ [exact].
* **§4** [proof-audited]. The frame identities
  $h_j'=3j^2(1,Y)/s^3$, $M^{-1}(1,Y)\parallel(1,(Y-j)/(\sqrt3j))$ and
  $M\,n=-h_j$, and disjoint simple nonzero branch values for $j\le40$,
  are confirmed. Control **PF2** [exact]. The readout matches
  [Defs](../../Pptc/Defs.lean#L438) as the note states.
* **§§2.2–2.3, 3** [proof-audited, second pass below]. First-pass read,
  no error found. The two steps left open in the first pass are re-derived
  in §3.1.

### 3.1. The two remaining steps (second pass, same day)

**§2.2, uniform list length.** *Large $p>r+2$.* The power sums
$\sum_kx_k^a$, $a\le r$, in $R+1$ variables have degree sum $R$, so
Chevalley–Warning gives a nonzero solution mod $p$. Scaling by $r+2$
distinct units ($p-1\ge r+2$) and concatenating gives length
$(r+2)(R+1)$, with power sums $\equiv0$ and $r+2$ distinct nonzero
residues at a marked entry. The Jacobian at $r$ of these entries is
$\operatorname{diag}(1,\dots,r)$ times a Vandermonde matrix. This is a unit
because $r<p$ and the residues are distinct. Hensel then fixes the sums
exactly and keeps the residues. Deleting two slots leaves $r$ distinct
marked residues, so the deletion rank holds. *Small $p\le r+2$.* Take
$N=p^{2v_p(\Delta)+2}$ copies of $(1,\dots,r)$, where $\Delta=r!\prod_{i<j}(j-i)$.
The sums are $N s_a$ with $v_p(Ns_a)>2v_p(\Delta)$. Multivariate Hensel
applied to the first block moves it by valuation at least $v_p(\Delta)+2$.
Since $N\ge p^2\ge4$, at least three unchanged blocks remain. Deleting
two slots removes at most two blocks, so one full block keeps rank $r$.
On the smooth solution manifold each coincidence $x_k=x_l$ is then a
proper analytic subset, and a small perturbation separates all
$Nr\ge r+2$ entries. Both lengths depend only on $r$ and on the finitely
many $p\le r+2$, so $b(r)$ is uniform. In §2.3 the pigeonhole
$d-2\le(b(r)-1)\sum_{l<L}l$ is right. Placing scalar entries in
$b(r)$ unramified factors of a common degree $l$ multiplies every
trace by $l$, so (1) holds even when $p\mid l$. Correct.

**§3 step 2, codimension of the bad locus.** Let $N=d-g=\dim|dO|$ and
$d\ge2g+3$. Divisors with a point of multiplicity at least three form a
locus of dimension at most $1+\dim|dO-3P|=1+(d-3-g)=N-2$, since
$d-3\ge2g-1$ makes $dO-3P$ nonspecial. Divisors with two double points
give $2+(d-4-g)=N-2$, using $d-4\ge2g-1$. Their closure contains the
quadruple-point divisors. So the bad locus has codimension at least two.
For simple $s_0$, the cone over it from $s_0$ has dimension at most
$N-1$. A general line through $s_0$ therefore misses it. The admissible
$s_1$ form a nonempty Zariski open subset, and weak approximation on
$\mathbb P^N(\mathbb Q)$ meets it together with the local open conditions.
Spreading out the empty incidence gives the same bound at almost all
primes, as step 3 uses. Correct, with exactly the hypothesis
$d\ge2g+3$ that the note states.

**Verdict.** Prescribed Frobenius §§1–4 are [proof-audited] (Claude,
two passes). The equivalence in §1 depends on
[Global Factors §3](Wall-Global-Factors.md#L206) only through the
readout re-verified in §4.

## 4. What this changes

Cyclic Torsion becomes [proof-audited] in its scopes. The torsion and
lower-layer-division strategies for (9) are **closed** in those scopes,
but this is not a proof that the strategies are impossible in general.
Prescribed Frobenius is audited in full (§3.1). The offset point problem is unchanged: one needs a
non-torsion class as in $(\ast)$. Fronts, CLAIMS and INDEX are updated
accordingly.

## 5. Global Factors §§8.2–8.3: verdict **sound** [proof-audited]

Audited the same day because these two steps are the rest of the
chain from the point test to the wall.

* **§8.2.** At the bottom there are finitely many quadratic extensions
  of $K$ unramified at all finite primes, and one inert prime kills
  each. In the induction step the square classes form a nonzero
  $\mathbb F_2[\operatorname{Gal}(E/F)]$-module with a fixed vector, so
  $M/F$ is Galois of order four. Inertia at the ramified prime has order
  two and differs from $\operatorname{Gal}(M/E)$, which excludes the
  cyclic group. All inertia groups over that prime coincide. Then
  $M^I/F$ is quadratic, unramified at every finite prime and split above
  $T$, because those primes split in $E$ and then in $M$. Correct. Over
  $\mathbb Q$ the list may be empty
  ([Offset Families, Lemma R](Wall-Offset-Families.md)).
* **§8.3.** $K$ has odd degree with an $n$-cycle, so $K\cap J=\mathbb Q$
  and $[KJ:K]=m$. With $q$ inert in $K$ and $J$ totally ramified at $q$,
  each step of the tower $KJ_i$ over $K$ is quadratic and ramified only
  at the unique prime over $q$. It is split above $T$ because $T_0$
  splits completely in $J$. Away from $S$, at integral $u$, at most one
  slot factor of $1+ut^2$ has positive valuation, because the reduced
  roots $-1/t_i^2$ are distinct and $S$ contains the discriminant. That
  factor carries $v(D(u))$. At a pole every slot factor has valuation
  $v(u)$, which is even because $n$ is odd. Near $0$ at $S\cup T_0$ the
  element is a local square. Hence §8.2 gives (10). The $m$ conjugates
  give $m\ge n+1$ distinct positive definite metrics. The weights
  $c_\sigma/\sqrt{u^\sigma}$ and the readout follow §7.2, with the
  frame identities of the same type as those re-verified in
  [Prescribed Frobenius §4](Wall-Prescribed-Frobenius.md). Correct.

**Chain status.** For $P_{\rm Alg}$ the following implication is now
audited at every step: Prescribed Frobenius §§1–4, Global Factors
§§8.2–8.3 and Cyclic Torsion. *If, in an unbounded set of odd degrees,
every eligible totally real $S_n$ input $K$ of odd squarefree
discriminant admits one admissible pair $(t,u)$ passing the point test
of §8.3, then $P_{\rm Alg}=\mathbb R_{\rm alg}$.* The point test is
the only missing step.

## 6. Global Factors §§3–6: verdict **sound** [proof-audited] (2026-12-31)

**Why this was needed.** §5 above stated the chain for "eligible
totally real $S_n$ inputs of odd squarefree discriminant in an
unbounded set of odd degrees". The passage from an arbitrary input to
that class is [Global Factors §6](Wall-Global-Factors.md#L506), which
rests on §§3–5 and was still [proof-review]. Without it, §8.3 (which
needs odd $n$ for the pole parity and for $K\cap J=\mathbb Q$) covers
only odd-degree inputs, and "audited at every step" in the ledger
overstated the chain. [CLAIMS line 36](ledger/CLAIMS.md) already notes
that Wall-Sym Cor. S3 cannot restrict the wall to odd degrees, so the
reduction really does come from §6 (or from Squarefree Trinomials,
still unaudited).

* **§3, the curve (2).** With $Q_j(Y)=(Y-j)^2+3j^2$ the four roots of
  $Q_j(V+V^2)$ are distinct, nonzero and differ between metrics, since
  $V+V^2=j(1\pm i\sqrt3)$ takes distinct nonreal values. For $u$ the
  roots are $\xi/(x_i+c)$, and $\xi/(x_i+c)=\xi'/(x_l+c)$ is a
  nontrivial linear condition on $c$ for $(i,\xi)\ne(l,\xi')$. So all
  $n(n+1)$ radicands have private simple zeros, the square roots are
  independent and the cover is geometrically integral. $Q_j(0)=4j^2$,
  so $O=(0,(2j)_j)$ is rational and étale over the $u$-line. The
  weight system (3): a maximal minor of $\big((y_i-p_j)/w_{ij}\big)$
  is a sum over bijections whose monomials $\prod_i w_{i\pi(i)}^{-1}$
  have distinct characters for the independent signs. So it is
  nonzero, the kernel is a line and every weight is nonzero. Correct.
  The readout uses the guarded offsets of Projective Offsets §2. That
  is the same machinery accepted for §8.3 in §5 above, and it was not
  re-audited here.
* **§4, uniform split divisors.** Real place: the compact-torus
  argument of the audited Sparse Degrees §2.3. Finite places: for
  $p>r+2$, $r=2g-1$, there are $b=r(r+1)/2+1$ variables against a
  total degree of $r(r+1)/2$, so Chevalley–Warning gives a nonzero
  solution of (4) mod $p$. Then $r+2\le p-1$ scaled copies give
  $r+2$ distinct nonzero values of one coordinate. With $p>r$ the
  Vandermonde times $r!$ is a unit after any two deletions, and Hensel
  applies. For $p\le r+2$, the block $1,\dots,r$ repeated
  $p^{2v_p(\Delta)+2}$ times has all power sums of valuation above
  $2v_p(\Delta)$, and Newton–Hensel in one block applies. Each
  untouched block still has full rank over $\mathbb Q_p$. On the curve,
  the logarithm coordinates have leading exponents
  $e_i\le2g-1$ (gap sequence), so at $\epsilon=0$ the equations are a
  subset of (4) with full row rank. The $p$-adic implicit function
  theorem and injectivity of the logarithm on a small subgroup give
  $\sum[P_j-O]=0$. Diagonals are proper analytic subsets and are
  avoided. The threshold depends only on $g$. Correct.
* **§5, specialization lemma.** Take $d\ge2g+3$. Subschemes of length
  $\le4$ impose independent conditions on $|dO|$, because
  $d-4\ge2g-1$. So triple points and pairs of double points have
  codimension $\ge2$. Repeated $u$-values and single double points
  have codimension 1, and a pencil meets them only at finitely many
  parameters, which Hilbert irreducibility avoids. A general line
  through $s_0$ misses a codimension-2 set, by projection from $s_0$.
  At every prime, either $s_0$'s fibre algebra is unramified, or the
  prime lies in the finite set $R_0$ where $s_1$ was made split. So a
  local choice exists even at primes found only after the pencil is
  fixed, and Krasner/Hensel keeps it under small perturbation. Away
  from the exceptional primes the reduced fibre has at most one double
  point. So inertia is trivial or a single tame transposition (2 is
  exceptional and kept split), the local discriminant exponent is
  $\le1$ and the field discriminant is odd and squarefree. Inertia
  generates the group (Minkowski), and a transitive group generated by
  transpositions is $S_d$. Disjointness: the intersection with a
  prescribed Galois field is unramified at every finite prime once that
  field's ramified primes are on the split list, so it is trivial.
  Distinct finite $u$-values make $u(P)$ generate $\mathbb Q(P)$.
  Correct.
* **§6, consequence.** Given $f$, pick $d$ in the prescribed degree set
  above the threshold for the curve (2) of $f$, and apply §5 with the
  real arc through $O$. Then $\mathbb Q(P)$ is totally real, of degree
  $d$, with odd squarefree discriminant and split at $S_d$. One real
  embedding of $u(P)$ in $P_{\rm Alg}$ gives the point of §3 over that
  real field. The witnesses lie in $K\otimes\mathbb Q(u(P))$ because
  $\mathbb Q(P)=\mathbb Q(u(P))$. The excluded finite set is
  Galois-stable, so every conjugate avoids it. Correct.

**Chain status (corrected).** The implication *point test of §8.3
for eligible totally real $S_n$ inputs of odd squarefree discriminant
in an unbounded set of odd degrees $\Rightarrow P_{\rm Alg}=\mathbb R_{\rm alg}$*
is now audited at every step, including the reduction to that input
class (Global Factors §§3–6). The only steps taken on trust are the
guarded offset readout (Projective Offsets §2 / Global Factors §7.2)
and the cited Sparse Degrees audit. The point test remains the only
missing mathematical step.
