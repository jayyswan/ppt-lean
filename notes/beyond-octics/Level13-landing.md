# Level 13 and the twelfth-power trick

2026-12-26 · Claude Code (Opus 5.5) · beyond octics, full $P$

**Outcome.** The modular route of [Level 11](Level11-sextic.md) does not
carry over to level 13, in the scope tested.

- **Free vanishing never reaches $e_6$** [proof-review]. For a form of
  even weight with trivial character on $\Gamma_0(\ell)$, at any prime
  $\ell$, the valence formula never forces $e_6=0$ (§2). So Atkin's free
  route to $X^{\ell+1}=$ sextic stops at $\ell=11$. At level 13 the
  criterion forces at most $\{1,2,3,5\}$ among $e_1,\dots,e_7$ in every
  weight up to 72 [exact].
- **No fixed-weight Tschirnhaus change of weight 4 or 6 lands**
  [exact]. No nonzero form in $M_4(\Gamma_0(13))$ or $M_6(\Gamma_0(13))$,
  with complex coefficients, has $e_1=\dots=e_7=0$ (§3). Weight 8 is
  undecided at the memory limit. In every weight the system is
  overdetermined about twofold [heuristic].
- **Per curve, level 13 is the general degree-14 problem** in signature
  (2 real, 6 pairs). That is three traces beyond the four now available.
  The break point is stated in §4.

13-division over $P$ stays open. (T)$_{13}$ and G1 are unchanged.

## 0. Question, mechanism and failure tests (written before computing)

**Question.** [Level 11 by a sextic](Level11-sextic.md) works because
Atkin's generator of the level-11 field has $e_1=\dots=e_5=e_7=0$, which
is the drawable endpoint $X^{12}=$ sextic. Level 13 has degree 14. Its
analogue $X^{14}=$ sextic needs $e_1=\dots=e_7=0$. Can a level-13
generator be pushed onto that endpoint by a Tschirnhaus change over $P$?

**Uniform statement.** "For every elliptic curve $E$ over $P$, the
level-13 field of $E$ contains an element with $p_1=\dots=p_7=0$ and
coordinates in $P$." A positive answer gives 13-division for every curve
over $P$, by the argument of Level 11 §4 with 13 in place of 11, provided
the fibre bound of §3 there still holds.

**Mechanism under test.** Atkin's sparseness is *free*: the elementary
symmetric functions of the translates of a form on $\Gamma_0(\ell)$ are
level-one modular forms, and vanish when the valence formula leaves them
no room. The test is whether this free vanishing, alone or with a
Tschirnhaus change of bounded weight, reaches $e_1=\dots=e_7=0$ at
$\ell=13$.

**What each outcome changes.**
- *A free or fixed-weight generator with $e_1=\dots=e_7=0$:* 13-division
  over $P$, uniformly, by one sextic crossing.
- *Free vanishing provably stops short, and fixed-weight changes are
  overdetermined with no solution:* the modular route to $X^{14}=$
  sextic is closed in that scope. Level 13 then becomes the general
  degree-14 problem in signature (2 real, 6 pairs), which is three traces
  beyond the four that [Sextic reach](Sextic-reach.md) provides.

**Failure tests.**
1. A weight and cusp divisor on $\Gamma_0(13)$ whose free vanishing
   includes $e_6$ would refute the lemma of §2.
2. An exact characteristic polynomial whose vanishing pattern differs
   from the lemma's prediction would refute its sharpness.
3. A nonzero solution of the fixed-weight system in §3 would refute the
   expected negative answer, and would give 13-division.

Time box: one hour of computation. Used: about ten minutes of machine
time; weight 8 was stopped at the memory limit, not the time box. Backends:
PARI/GP 2.17.3 for all exact algebra; python-flint 0.9 (FLINT `nmod_mat`)
for the Macaulay ranks, because the systems (up to 1.5 MB) are too large to
pass to the Wolfram tools.

## 1. The level-13 field

$X_0(13)$ has genus zero. Its Hauptmodul $t=13\,\eta(13\tau)^2/\eta(\tau)^2$
satisfies
\[
 j=\frac{(t^2+5t+13)(t^4+7t^3+20t^2+19t+1)^3}{t},\qquad
 j-1728=\frac{(t^2+6t+13)\,S(t)^2}{t},
\]
with $S=t^6+10t^5+46t^4+108t^3+122t^2+38t-1$. [Exact]
[level13_jmap.gp](scripts/level13_jmap.gp) checks both against
$q$-expansions to 59 terms and checks the polynomial identity
between them. So the level-13 field over $\mathbb Q(j)$ is
$K=\mathbb Q(j)[t]/(G(t)-jt)$ with $G$ the numerator above. Only the
linear coefficient moves with $j$.

The cusp $\infty$ is $t=0$ (width 1) and the cusp $0$ is $t=\infty$
(width 13). The two elliptic points of order 3 are the roots of
$t^2+5t+13$, and the two of order 2 are the roots of $t^2+6t+13$.

**Signature.** Over real moduli the equation has exactly two real roots.
The argument of [Level 11 §Side facts](Level11-modular.md) carries over:
for $\tau=it$ the roots are $j(13\tau)$ and $j((\tau+k)/13)$, and complex
conjugation sends $k$ to $13-k$. So level 13 is degree 14 in signature
(2 real, 6 pairs). The Galois group over $\mathbb Q(j)$ contains
$\mathrm{PSL}(2,13)$. Its smallest faithful action has degree 14, so no
smaller resolvent exists.

**Endpoints in degree fourteen.** The only drawable degree-14 endpoint
in the catalogue ([engines front](../algebraic/ledger/FRONTS/engines-and-ppt-primitives.md))
is $X^{14}=$ sextic, a `power_law` against a `poly_graph`. It needs
$e_1=\dots=e_7=0$. The four-odd-traces endpoint is degree 12 only. Its
degree-14 analogue would need the graph of a septic, which is not a
primitive.

## 2. Free vanishing [proof-review, exact]

Let $g\ne0$ be a holomorphic form of even weight $w$ and trivial character
on $\Gamma_0(\ell)$, $\ell$ prime. Let $a=\operatorname{ord}_\infty g$ and
let $b$ be its order at the cusp $0$ in the local parameter $q^{1/\ell}$.
The $\ell+1$ translates $g|\gamma$, $\gamma\in\Gamma_0(\ell)\backslash
\mathrm{SL}_2(\mathbb Z)$, have $q$-orders $a$ (once) and $b/\ell$
($\ell$ times). Their elementary symmetric function $e_k$ lies in
$M_{kw}(\mathrm{SL}_2(\mathbb Z))$. Let $\sigma_k$ be the sum of the $k$
smallest translate orders. Then $\operatorname{ord}_\infty e_k\ge\lceil
\sigma_k\rceil$, since the exponents are integral.

A nonzero level-one form of weight $W$ has order at most
$m(W)=\dim M_W-1$ at the cusp.

**Criterion.** If $\lceil\sigma_k\rceil>m(kw)$, then $e_k=0$. Call such
$e_k$ *free*. This is exactly how Atkin's equation arises: at $\ell=11$,
$w=2$, $a=b=1$, the free set is $\{1,2,3,4,5,7\}$, the support gap of
[Level 11 (1)](Level11-sextic.md) [exact, control in
[level13_free.gp](scripts/level13_free.gp)].

**Proposition (free vanishing stops at $e_6$).** If $12\mid kw$, then
$e_k$ is not free. In particular $e_6$ is never free.

*Proof.* The valence formula on $X_0(\ell)$ gives
$a+b\le w(\ell+1)/12$. The mean of the $\ell+1$ translate orders is
$(a+b)/(\ell+1)\le w/12$. The $k$ smallest orders sum to at most $k$
times the mean, so $\sigma_k\le kw/12$. When $12\mid kw$,
$m(kw)=kw/12$ (attained by $\Delta^{kw/12}$), so
$\lceil\sigma_k\rceil\le m(kw)$. For $k=6$ and even $w$, $6w/12=w/2$ is
an integer. $\square$

So the free route to $X^{\ell+1}=$ sextic needs $e_1,\dots,e_{\ell-6}$
free, which includes $e_6$ once $\ell\ge13$. **The free route ends at
$\ell=11$.** Atkin's level 11 is the last prime where it works.

**Level-13 table [exact].** [level13_free.gp](scripts/level13_free.gp)
lists, for every even $w\le72$ and every cusp divisor $(a,b)$ allowed by
the valence budget, the free subsets of $\{1,\dots,7\}$. The maximal ones
repeat with period 12 in $w$:

| $w \bmod 12$ | 2 | 4 | 6 | 8 | 10 | 0 |
|---|---|---|---|---|---|---|
| maximal free set in $1..7$ | $\{1\}$ ($w\ge14$; none at $w=2$) | $\{1,2,5\}$ | $\{1,3\}$ | $\{1,2,4\}$ | $\{1,2,3,5\}$ | none |

**The criterion is sufficient but not sharp [exact].** For each
$w\le12$, $a\le2$ and every admissible $b$ (112 cases), the script takes
the corresponding $R=g/(E_4^XE_6^Y)$ as an explicit rational function
of $t$ and computes $e_1,\dots,e_7$ exactly over $\mathbb Q(j)$.
Every free $e_k$ vanishes. Two cases vanish further:

- $w=6$, $R=t/S(t)$: $e_1=e_3=e_5=0$ (the criterion gives $e_1,e_3$).
  Note $R^2=t(t^2+6t+13)/(j-1728)$.
- $w=10$, $R=t^2/\big((t^4+\dots+1)S(t)\big)$: $e_1=e_2=e_3=e_5=0$
  (the criterion gives $e_1,e_2,e_5$).

So the free sets above are lower bounds, and §3 tests whole spaces
directly, not divisors.

## 3. Uniform landing at fixed weight [exact]

**Test.** Is there a nonzero $g\in M_w(\Gamma_0(13))\otimes\mathbb C$
with $e_1=\dots=e_7=0$? This is the Tschirnhaus change over
$\mathbb C$ with coefficients independent of the curve. It is the form
Atkin's generator has.

**Equations.** Write $g=E_4^XE_6^Y R$ with $4X+6Y=w$. Then $R$ runs over
$N(t)/\mathrm{Den}(t)$, with $\mathrm{Den}$ a fixed product of the
elliptic and ramification factors and $\deg N\le\deg\mathrm{Den}$. The
dimensions agree with $\dim M_w(\Gamma_0(13))=1+2\lfloor w/4\rfloor
+2\lfloor w/3\rfloor$, and every such $R$ gives a holomorphic $g$, so
this is the whole space. Then $e_k(R)=h_k/(E_4^{kX}E_6^{kY})$ with
$h_k\in M_{kw}$. Write $h_k=E_4^\delta E_6^\varepsilon\Delta^nP(j)$ with
$\deg P\le n=\dim M_{kw}-1$. So $e_k(R)$ vanishes identically iff it
vanishes at $\dim M_{kw}$ distinct values $j\ne0,1728$.
[level13_uniform.gp](scripts/level13_uniform.gp) uses $\dim M_{kw}+2$
values, with $G-jt$ squarefree at each, and computes the $e_k$ exactly
as polynomials in the coefficients of $N$. It then reduces them modulo
$p=1000003$ and restricts to the kernel of the linear equations ($e_1$).

**Decision.** [level13_macaulay.py](scripts/level13_macaulay.py) computes
the rank of the Macaulay matrix in degree $d$. If the rank is full, the
ideal contains every monomial of degree $d$, so the projective variety
is empty. Full rank modulo $p$ implies full rank over $\mathbb Q$. The
equations have $p$-integral coefficients, and the reduction of the
linear part is harmless, since the full ideal modulo $p$ then contains
all monomials of degree $d$ in the original variables. So emptiness
modulo $p$ proves emptiness over $\mathbb C$.

| $w$ | $\dim M_w$ | variables after $e_1$ | equations | result |
|---|---|---|---|---|
| 4 | 5 | 4 | 25 | **empty**: full rank at $d=8$ (165 columns) |
| 6 | 7 | 6 | 30 | **empty**: full rank at $d=9$ (2002 columns) |
| 8 | 9 | 8 | 34 | undecided: deficiency 1116 at $d=7$, 1288 at $d=8$. $d\ge10$ exceeds the machine's memory |

At $w=4$ the quadric is the square of a linear form, so one coordinate
dies at once. At $w=6,8$ the quadrics have full rank.

**Count in every weight [heuristic].** The unknowns number about $7w/6$.
The equations number $\sum_{k\le7}\dim M_{kw}\approx7w/3+7$. Imposing
cusp orders lowers both by the same proportion. The system is therefore
overdetermined about twofold in every weight. Atkin's case works only
because all its equations are free. At level 13, free vanishing alone
can never do it, by §2.

## 4. Per curve: the break point

A Tschirnhaus change **over $P$** may depend on the curve. Then the
question is whether $V(p_1,\dots,p_7)\subset\mathbb P(K)$, a variety of
dimension six, has a point with coordinates in $P$, for the specific
degree-14 field of signature (2, 6).

- P is Euclidean, so the trace form on the trace-zero hyperplane,
  of signature $(7,6)$, has $P$-rational isotropic subspaces of
  dimension 6. That handles $p_1,p_2$.
- [Sextic reach](Sextic-reach.md) and the real-octics argument it cites
  give $p_1=\dots=p_4=0$ for every degree $\ge10$ with enough nonreal
  pairs and a real slot.
- The endpoint needs $p_5,p_6,p_7$ as well. The finish used for level 11's
  open signature question (a $P$-line followed by a binary septic) is
  not available. Lines in $V(p_1,\dots,p_6)\subset\mathbb P^{13}$ have
  expected dimension $24-27<0$.

**Break point.** Three traces, $p_5,p_6,p_7$, on a $P$-rational point
of the four-trace locus, for degree 14 in signature (2, 6). This is the
general D14 question for that signature, restricted to the
$\mathrm{PGL}(2,13)$ family. No property of the modular family used here
makes it easier.

## 5. Scope, and what would change it

- **Closed, in scope:** free vanishing for trivial-character forms at
  every prime level beyond 11 (§2), and the whole spaces $M_4$, $M_6$
  at level 13 (§3).
- **Not tested:** weight $\ge8$ spaces (weight 8 undecided); forms with
  poles at the cusps; forms with a character or a multiplier. For
  example $\eta(\tau)^{11}\eta(13\tau)$ has weight 6 and orders
  $(1,6/13)$, which the criterion would make free at $e_1,e_3,e_5,e_7$.
  But it carries the quadratic character $(13/\cdot)$, so its translates
  are defined only up to sign. Only the polynomial in $X^2$ is
  well-defined, and it has no free vanishing.
- **Routes that remain:** a new degree-14 endpoint with fewer conditions;
  the offset tower of [Offset inverse §§7–8](Sextic-offset-inverse.md),
  whose auxiliary field is open; or geometry specific to
  $\mathrm{PSL}(2,13)$ (Klein-type invariants) that would supply the
  three missing traces.
- If a landing were found, the fibre bound of Level 11 §3 would still
  have to be checked at 13: a Galois-stable set of at most four lines.
- Wall status, (T)$_{13}$, G1, $M$ and $M_8$ are unchanged.
