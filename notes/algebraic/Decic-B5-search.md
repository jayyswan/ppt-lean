# Re-target (c): rational points on $W_K$ for totally real decics (2026-12-17)

> **Assessment (added 2026-12-17, same session, after review with the user).** This note is a
> **per-field benchmark, not progress on the wall or on the decic row.**
> - Each point closes one field. The search cost grows like $\mathrm{disc}^4$ (§2), so it cannot reach a positive
>   proportion of fields.
> - The 14 fields were chosen by root discriminant, which is a search-cost proxy with no structural meaning.
> - The only uniform continuation (§5 step 1) is degree-specific, and its payoff is conditional on Colliot-Thélène.
>
> The facts below stay `[exact]` with the scope stated. The "positive outcome" and "what this moves" language
> has been corrected in place. Degree-specific fronts are paused (`ledger/INDEX.md` §3 note); next session:
> `PLAN-wall.md`.

P8 re-target, option (c) of the Session-124 checkpoint (`ledger/IDEAS.md` Lead D). Options (a) and (b)
are closed (`Q5-fano-scheme.md`, `Cubic-type-rows.md`, `Row-census-2.md`). The original wording of (c)
named "$A_9/S_9$, or decics". This note takes the decic branch over $\mathbb Q$, because it has a
one-step closing row with no rationality gap and no recorded search.

**Mechanism tested.** Row B5 for decics (`S63.4`, digest `02` §2.5; `S73.2`). Let $K$ be a totally real
decic field and $W_K=\{\operatorname{Tr}u=\operatorname{Tr}u^3=\operatorname{Tr}u^5=0\}\subset\mathbb P(K)\cong\mathbb P^9_{\mathbb Q}$.
One $\mathbb Q$-point $u\ne0$ of $W_K$ with $\mathbb Q(u)=K$ puts every real embedding of $K$ in $P$,
by one crossing of a rational quintic graph with a cubic Bézier (§1).

**Falsifiable test.** Search the trace-zero lattice of $\mathcal O_K$ for $\operatorname{Tr}u^3=\operatorname{Tr}u^5=0$
on the smallest totally real $S_{10}$ decics. The test fails if the points are too sparse to find.
A heuristic count (§2) predicted the first point near trace norm $\sqrt{\operatorname{Tr}u^2}\approx 50$.

**Outcome: the search finds points (per-field only).** $W_K$ has small rational points on most of the smallest totally real $S_{10}$ decics. That puts those fields in $P$ and says nothing beyond them.
- **14 of the 18** totally real $S_{10}$ fields in LMFDB with root discriminant $\le16$ now have an
  exactly verified point of $W_K(\mathbb Q)$, so **these 14 fields lie in $P$** (§3) `[exact]`. One
  example: for `10.10.653113904957.1`, $\operatorname{Tr}u^2=64$ and $R(T)=T^3-4T$.
- The other 4 have no point up to the search bounds of §3. This is **not** a negative result: no local
  obstruction is visible (§3.2), and the heuristic count (§2) expects
  under one point within the radius searched first.
- All 18 other totally real decics with $\mathrm{rd}\le16$ in LMFDB are imprimitive, so they lie in $P$
  by the Lean octic theorem (Lemma 3) `[Lean]`. Subfield degrees: `scripts/DB5_imprimitive_rd16_out.txt`.
- So 32 of the 36 totally real decic fields with $\mathrm{rd}\le16$ in LMFDB are in $P$. Before this note,
  the ledger recorded no closed member of the row "$\mathbb Q$, totally real, $A_{10}/S_{10}$" of
  `INDEX` §2 apart from the Engine S specials of `C1`. (The row's status is unchanged: individual members
  were never the obstacle.)
- No $A_{10}$ field was reached: the smallest totally real $A_{10}$ decic in LMFDB has a lattice
  covolume about 114 times larger, beyond this search (§5).

Labels: `[exact]` exact over $\mathbb Q$ (PARI/GP); `[Lean]` machine-checked in `Pptc/`; `[proof]`
complete argument here; `[numerical]` floating point only; `[heuristic]` a count, not a proof.

## 1. The closing row

**Lemma 1 (B5 for decics)** `[proof]`. Let $K$ be totally real of degree 10 and $u\in K$ with
$\mathbb Q(u)=K$ and $\operatorname{Tr}u=\operatorname{Tr}u^3=\operatorname{Tr}u^5=0$. Then every real
embedding of $K$ lies in $P$.

*Proof.* Newton's identities with $p_1=p_3=p_5=0$ give $e_1=e_3=e_5=0$, so
$$\chi_u(T)=E(T^2)+R(T),\qquad E(X)=X^5+e_2X^4+e_4X^3+e_6X^2+e_8X+e_{10},\quad R(T)=-e_7T^3-e_9T,$$
with rational coefficients. The ten roots $t_i$ of $\chi_u$ are real and distinct, and $t_i\ne0$
because $\chi_u(0)=e_{10}=N(u)\ne0$. Pick a rational interval $[l,r]$ with $0\notin[l,r]$ that
contains $t_i$ and no other root. The curve $t\mapsto(t^2,-R(t))$ on $[l,r]$ is a cubic Bézier with
rational control points $C(l)$, $C(l)+\tfrac{r-l}{3}C'(l)$, $C(r)-\tfrac{r-l}{3}C'(r)$, $C(r)$
(`cubic_bezier`). Its crossings with the graph $Y=E(X)$ (`poly_graph`, rational, degree $5\le6$) are
the parameters $t\in[l,r]$ with $\chi_u(t)=0$. The map $t\mapsto t^2$ is injective on $[l,r]$, so
there is exactly one crossing, and `inter_x` gives $t_i^2\in P$. Then $t_i=\pm\sqrt{t_i^2}\in P$, with
the sign of $l$. Finally, $\theta=V(u)$ for a polynomial $V\in\mathbb Q[T]$ (because $\mathbb Q(u)=K$), so every
conjugate $\theta_i=V(t_i)$ lies in $P$. $\square$

This is the decic twin of the nonic B5 recipe that put the Voight $S_9$ nonics and the `9T33` $A_9$
nonic into $P$ (digest `08` §1.1). The constructors are `poly_graph`, `cubic_bezier`, `inter_x` and
field operations, all in `Pptc/Defs.lean`. It is a full-toolkit ($P$) construction: it says nothing
about $M$ or $M_8$.

**Lemma 2 (generation)** `[proof]`. If $K$ is primitive (no subfield other than $\mathbb Q$ and $K$),
every $u\in W_K(\mathbb Q)$ generates $K$. If $u\in\mathbb Q$ then $\operatorname{Tr}u=10u=0$, so $u=0$,
which is not a projective point. $\square$

**Lemma 3 (imprimitive decics)** `[Lean]`+`[proof]`. A totally real decic $K$ with a subfield $k$ of
degree 2 or 5 is in $P$. Here $k\subset P$ has degree $\le5$, and $K=k(\theta)$ with $[K:k]\le5$. Both
steps are covered by the Lean theorem that every real algebraic number of degree $\le8$ over $P$ is in
$P$ (`Pptc/Octic/Main.lean`). $\square$

So for totally real decics, only the primitive fields need Lemma 1.

## 2. Search method and heuristic

**Lattice.** $\Lambda_0=\{u\in\mathcal O_K:\operatorname{Tr}u=0\}$ has rank 9, with the positive
definite form $\operatorname{Tr}u^2$ (totally real) and covolume $\sqrt{\det}$. Its LLL basis is
computed in `scripts/DB5_setup.gp`.

**Congruences** `[proof]`. For $u\in\mathcal O_K$ and a prime $p$, $\operatorname{Tr}(u^p)\equiv(\operatorname{Tr}u)^p\pmod p$.
(In the Galois closure, $(\sum\sigma u)^p\equiv\sum(\sigma u)^p$ mod $p$, and both sides are rational
integers.) On $\Lambda_0$ this gives $3\mid\operatorname{Tr}u^3$ and $5\mid\operatorname{Tr}u^5$, which
makes each condition 3 and 5 times likelier than for a random integer.

**Heuristic count** `[heuristic]`. Both equations are homogeneous of odd degree. The expected number
of lattice points with $\operatorname{Tr}u^2\le R^2$ on $W_K$ is about
$$N(R)\approx\frac{15\,I}{2\operatorname{covol}(\Lambda_0)}\,R,\qquad I=\int_{S^8}\delta(p_3)\,\delta(p_5)\,d\omega\approx3\times10^3$$
(Monte Carlo on the trace-zero unit sphere of $\mathbb R^{10}$, `scripts/DB5_heuristic_mc.py`; the
estimate is still drifting with the bin width, so only the order of magnitude counts). The growth is
linear in $R$, as for any index-1 Fano 6-fold. For the smallest field ($\operatorname{covol}\approx2.27\cdot10^6$)
this predicts the first point near $R\approx50$.

**Search** (`scripts/DB5_wk_line.c`). Fincke–Pohst enumeration of the projection of $\Lambda_0$
orthogonal to the shortest basis vector $b_0$, up to radius $R$. On each line $u_0+tb_0$,
$\operatorname{Tr}(u_0+tb_0)^3$ is a cubic in $t$. Its rational roots $t=p/q$ have $q\mid\operatorname{Tr}b_0^3$
(rational root theorem); they are found in floating point and tested at the primitive integral vector
$qu_0+pb_0$. So the search covers a cylinder, unbounded along $b_0$. Every hit is then re-verified
exactly in PARI (`scripts/DB5_verify_batch.py`). Fields with no hit are retried with each other basis vector
as the line direction (`scripts/DB5_rescue.py`), or with many random short directions at small radius (`scripts/DB5_multidir.py`). Logs: `scripts/DB5_search_log.txt`, `scripts/DB5_batch_results.txt`.

## 3. Results

### 3.1 Fields closed (14)

Each row: the LMFDB label, root discriminant, $\operatorname{Tr}u^2$ of the point found, the prime $p$
at which $f$ mod $p$ has a 7-cycle (with $f$ irreducible and $d_K$ not a square this certifies
$S_{10}$, as in §4), and the odd part $R(T)$ of $\chi_u$. The coordinates of $u$, the full $E(X)$ and
all checks are in `scripts/DB5_verify_out.txt`. Every row passed all six checks `[exact]`:
$\operatorname{Tr}u=\operatorname{Tr}u^3=\operatorname{Tr}u^5=0$; $\chi_u$ irreducible; 10 real roots;
$\chi_u=E(T^2)+R(T)$; $V(u)\equiv x\bmod f$; the $S_{10}$ certificate.

| field | rd | $\operatorname{Tr}u^2$ | 7-cycle prime | $R(T)$ |
| --- | --- | --- | --- | --- |
| `10.10.513087549389.1` | 14.83 | 276 | 97 | $-9458T^3+76308T$ |
| `10.10.653113904957.1` | 15.19 | 64 | 11 | $T^3-4T$ |
| `10.10.769611580061.1` | 15.44 | 3618 | 43 | $151040T^3-9835159040T$ |
| `10.10.820298081773.1` | 15.54 | 6024 | 11 | $129298010T^3-87040979596T$ |
| `10.10.841363028173.1` | 15.58 | 2018 | 29 | $-18759643T^3+1238600863T$ |
| `10.10.872351958893.1` | 15.63 | 5102 | 31 | $277517596T^3-767819884T$ |
| `10.10.913378895261.1` | 15.71 | 126 | 13 | $916T^3-2990T$ |
| `10.10.925108450304.1` | 15.73 | 204 | 47 | $1302T^3-17654T$ |
| `10.10.928565973197.1` | 15.73 | 130 | 113 | $-789T^3+19163T$ |
| `10.10.950202516997.1` | 15.77 | 2950 | 31 | $134666601T^3-4713653163T$ |
| `10.10.995293579409.1` | 15.84 | 1468 | 43 | $1393462T^3-131701160T$ |
| `10.10.1071443843101.1` | 15.96 | 522 | 17 | $47744T^3+668032T$ |
| `10.10.1086015136753.1` | 15.98 | 5076 | 7 | $558409464T^3-6137308170T$ |
| `10.10.1092599165069.1` | 15.99 | 622 | 13 | $-26166T^3+809295T$ |

The point sizes are bimodal. Seven fields have a point with $\operatorname{Tr}u^2\le622$, well inside
the heuristic radius. The other seven have $\operatorname{Tr}u^2$ between 1468 and 6024; finding them took
$R=55$–$80$, or a rotated direction (`820298081773`, 7th rotation at $R=55$; `1086015136753` only at
$R=80$).

### 3.2 Fields not closed (4)

No point of $W_K(\mathbb Q)$ was found within these bounds. "Cyl $R$" is the line search of §2 with
the shortest basis vector as direction and projected radius $R$; "rot" means the other 8 basis vectors
as directions; "multi" means 600 random primitive directions with entries in $[-2,2]$ at $R=22$.

| field | rd | $d_K$ | searched |
| --- | --- | --- | --- |
| `10.10.901040998181.1` | 15.68 | $31\cdot1877\cdot1933\cdot8011$ | cyl $R=80$; rot $R=55$; multi |
| `10.10.943765631693.1` | 15.76 | prime | cyl $R=80$; rot 1–7 $R=55$ |
| `10.10.958265834381.1` | 15.78 | $17\cdot56368578493$ | cyl $R=80$ |
| `10.10.983479472873.1` | 15.82 | $1567\cdot627619319$ | cyl $R=80$ |

**No local obstruction visible** `[numerical]` (`scripts/DB5_localdens.gp`, 20,000 samples each). The
Monte Carlo $p$-adic densities $\sigma_p=\lim p^{2k}\Pr(p^k\mid\operatorname{Tr}u^3,\operatorname{Tr}u^5)$ on
$\Lambda_0$ are the same for closed and open fields:

| field | status | $\sigma_2$ ($k=3$) | $\sigma_3$ ($k=2$) | $\sigma_5$ ($k=2$) | $\sigma_7$ ($k=1$) |
| --- | --- | --- | --- | --- | --- |
| `513087549389` | closed | 1.42 | 2.97 | 4.19 | 1.06 |
| `653113904957` | closed | 1.37 | 2.75 | 5.47 | 0.98 |
| `913378895261` | closed | 1.46 | 3.11 | 5.03 | 0.99 |
| `820298081773` | closed | 1.35 | 2.91 | 5.69 | 1.04 |
| `901040998181` | open | 1.52 | 2.86 | 3.91 | 1.04 |
| `943765631693` | open | 1.35 | 3.03 | 4.81 | 1.01 |

The discriminants of the 4 open fields are squarefree, so each ramified prime has a single ramified
quadratic place. I did not prove local solubility at those primes. For a squarefree $d_K$ the
reduction mod $p$ is mild, and I expect smooth $\mathbb F_p$-points to exist, but this is `[unchecked]`.

**Heuristic check.** With $\sigma_2\sigma_3\sigma_5\approx20$ in place of 15, §2 gives about $0.8$
expected points of norm $\le70$ for a field with $d_K\approx9\cdot10^{11}$. The ball search therefore
misses some fields, as observed. The "multi" count for `901040998181` (0 hits where the cylinder
formula suggests several) says the small points are lumpier than a Poisson count, so the heuristic
should not be trusted below $R\approx100$.

## 4. Worked example: the smallest totally real $S_{10}$ decic

$K=$ LMFDB `10.10.513087549389.1`, the totally real decic of smallest discriminant with group $S_{10}$:
$$f=x^{10}-4x^9-2x^8+23x^7-11x^6-40x^5+30x^4+21x^3-18x^2+1,\qquad \operatorname{disc}f=460181\cdot1114969=d_K .$$

**Galois group** `[exact]` (`scripts/DB5_s10cert.gp`). $f$ is irreducible, and mod 97 it factors with
degrees $1+1+1+7$, so $G$ is transitive and contains a 7-cycle. A transitive group of degree 10 with a
7-cycle is primitive: a block system with blocks of size 2 or 5 would have the 7-cycle fix every block,
which is impossible. Jordan's theorem ($p=7\le n-3$) gives $A_{10}\subseteq G$. The discriminant is not
a square, so $G=S_{10}$.

**The point.** In the LLL coordinates of `scripts/DB5_setup.gp`, $x=(-2,0,-1,1,-2,0,1,0,2)$, i.e.
$$u=5x^9-15x^8-22x^7+85x^6+17x^5-144x^4+20x^3+74x^2-16x-4\bmod f,$$
with $\operatorname{Tr}u=\operatorname{Tr}u^3=\operatorname{Tr}u^5=0$ and $\operatorname{Tr}u^2=276$ `[exact]`.

**The drawing.**
$$\chi_u(T)=T^{10}-138T^8+4720T^6-51409T^4-9458T^3+163980T^2+76308T-823 ,$$
irreducible with 10 real roots, and $\chi_u(T)=E(T^2)+R(T)$ with
$$E(X)=X^5-138X^4+4720X^3-51409X^2+163980X-823,\qquad R(T)=-9458T^3+76308T .$$
Draw $Y=E(X)$ and, for each $i$, the cubic Bézier $C(t)=(t^2,\ 9458t^3-76308t)$ on $[l_i,r_i]$:

| $i$ | $t_i\approx$ | $[l_i,r_i]$ |
| --- | --- | --- |
| 1 | $-9.633115$ | $[-241/25,-963/100]$ |
| 2 | $-5.452367$ | $[-273/50,-109/20]$ |
| 3 | $-3.170108$ | $[-159/50,-317/100]$ |
| 4 | $-2.120503$ | $[-213/100,-53/25]$ |
| 5 | $-0.499135$ | $[-1/2,-49/100]$ |
| 6 | $0.010546$ | $[1/100,1/50]$ |
| 7 | $2.528102$ | $[63/25,253/100]$ |
| 8 | $3.500298$ | $[7/2,351/100]$ |
| 9 | $5.184489$ | $[259/50,519/100]$ |
| 10 | $9.651793$ | $[193/20,483/50]$ |

Each interval isolates one root and avoids 0 `[exact]`. The single crossing gives $t_i^2$, and
$t_i=\operatorname{sgn}(l_i)\sqrt{t_i^2}$. Then $\theta_i=V(t_i)$, where $V\in\mathbb Q[T]$ has degree 9 and common
denominator $2\cdot13\cdot242229259360516077685391$, and $V(u)\equiv x\bmod f$ `[exact]`. The
coefficients of $V$ are in `scripts/DB5_worked_out.txt`. So all ten roots of $f$ are in $P$.

## 5. Scope and what this moves

**What is proved.** The 14 fields of §3.1 lie in $P$ `[exact]`: each has an exact point of
$W_K(\mathbb Q)$ and an elementary $S_{10}$ certificate, and Lemma 1 turns the point into a drawing. With
Lemma 3, every totally real decic field in the LMFDB table with $\mathrm{rd}\le16$ is in $P$ except the
4 fields of §3.2. I did not verify that LMFDB's table of totally real decics is complete up to
$\mathrm{rd}=16$ (its completeness page sat behind a browser check). So the statement is about the
LMFDB list, not about all such fields.

**What this moves (corrected).** Nothing structural.
- `INDEX` §2, row "10 | $\mathbb Q$, totally real, $A_{10}/S_{10}$" stays **OPEN**. Individual members were
  never in doubt as a matter of principle; the row asks for all of them. The search confirms that row B5
  is drawable and that $W_K$ has small points on small fields. Both were expected, because $W_K$ is a
  Fano 6-fold of index 1.
- P8 re-target (c) was spent here. The result is a decic counterpart of the Voight benchmark, not M-P0
  (no exotic group), and it does not touch PSL(2,8) or $A_9$. P8 is paused.

**What it does not do.**
- Nothing for $M$ or $M_8$: the construction uses a rational quintic graph and a cubic Bézier.
- Not uniform: this is a per-field search. A proof that every totally real primitive decic has a
  $W_K(\mathbb Q)$ point is exactly the open problem.
- Nothing for $A_{10}$. The smallest totally real $A_{10}$ decic in LMFDB, `10.10.6645000909765625.1`
  ($\mathrm{rd}\approx38.2$), has $\operatorname{covol}\Lambda_0=\sqrt{10\,d_K}\approx2.6\cdot10^8$, about 114 times
  the smallest $S_{10}$ field. By §2 its first point is expected near trace norm $10^3$–$10^4$, far past
  this search (cost $\sim R^8$). Not run.
- Nothing for decics over $P$ ($A_{10}$ $r=2,6,10$; $S_{10}$ $r=4,8$).

**Next steps (demoted 2026-12-17: none of these is a wall item; do not pick them up except as a test of a
uniform claim in `PLAN-wall.md`).**
1. **Local solubility of $W_K$ for every decic.** This is the decic analogue of `B5-Local`, which is
   proved for the nonic $V_A$. With it, Colliot-Thélène's conjecture would give *every* totally real
   primitive decic in $P$ `[conditional]`, matching the nonic picture. The densities of §3.2 suggest
   no obstruction at $2,3,5,7$; the ramified primes and the singular points of $W_K$ (the 126
   "$(5,5)$-block" points $\pm(1^5,(-1)^5)$ over $\bar{\mathbb Q}$, where both gradients vanish on the
   trace-zero space) need the same care as in `nonic-b5.md` §6.
2. **The 4 open fields of §3.2:** a longer search, or a smarter one (lines inside
   $X_3=\{p_1=p_3=0\}$ through a known rational point, where $p_5$ becomes a binary quintic).
3. **$A_{10}$:** look for totally real $A_{10}$ decics of smaller discriminant (none below
   $\mathrm{rd}\approx38$ in LMFDB), or a structured source of $W_K$-points.
