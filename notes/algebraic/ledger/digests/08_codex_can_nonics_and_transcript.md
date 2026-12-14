# Digest 08 — Codex Session `2026-12-12_can`: nonics, octics, offsets, and the cleaned transcript

Source workspace: `notes/imports/codex-2026-12/workspaces/2026-12-12_can/outputs/`
Source transcript: `notes/imports/codex-2026-12/transcripts/08_rollout-2026-12-12T12-04-10-01a26b36-4df6-7de3-a366-e18ae0416d89.md`
(180 messages; working directory `C:\Users\jason\Documents\Codex\2026-12-12\can`; token counter at end ≈ 1.39 M)

Status tags used below:

- `[PROVED]` — complete mathematical argument in the note, subject to review.
- `[VERIFIED]` — exact integer/rational arithmetic check passed (SymPy/PARI), reproducible script named.
- `[REVIEW]` — geometric or approximation argument written out but explicitly "a proof for review", not machine-checked.
- `[CONDITIONAL]` — depends on an unproved global conjecture (Colliot–Thélène / Hilbert irreducibility hypothesis).
- `[OPEN]` — stated gap, no construction.

All of this work assumes the **full PowerPoint toolkit** of `Pptc/Defs.lean` (power laws, rational sextic graphs, P-valued Béziers, affine transforms, offsets, arc operations, `poly_graph`, `cubic_bezier`, `restrict`, `inter_x`, `inter_y`, text warps). That authorization is a **transcript-only user decision** — see §3, item 4.

---

## 1. Nonic & Octic Results (`a9`, `nonic-b5`, `nonic-levels`, `voight-nonics`, `real-octics`, `quartic-descent`)

### 1.1 `a9.md` — the totally real $A_9$ benchmark, actually solved

**The polynomial.** The PowerPoint field $P$ contains the *entire splitting field* of

$$f(X)=X^9-16X^7-8X^6+69X^5+57X^4-61X^3-61X^2-8X+1 .$$

Identified as LMFDB **9.9.11729467378561.1**, the totally real **9T33** entry in Klüners–Malle's table. Galois group $A_9$, degree 9, totally real. `[VERIFIED]`

**Cost model.** Each original root individually costs: one crossing of a *rational quintic graph* with a *rational cubic Bézier*, one signed square root, and rational arithmetic. **No new curve operation is required.** `[VERIFIED]`

**Exact witness.** Generator change

$$U(X)=\frac{78X^8-69X^7-1186X^6+414X^5+5045X^4+71X^3-5131X^2-540X+251}{25},$$

$$H(T)=\operatorname{Res}_X\bigl(f(X),\,T-U(X)\bigr),$$

$$E(Z)=Z^5-1846Z^4+823997Z^3-119035908Z^2+3839687737Z-6597358650,$$

and the certificate is the *polynomial identity over $\mathbb Q$*

$$(T-18)\,H(T)=E(T^2)-11639538\,T^3+4041291835\,T .$$

Equivalently: $\chi_U$ of the companion matrix of $f$ (order-9 determinant).

**Drawing recipe.** Draw $y=E(x)$; on a rational interval isolating the wanted root of $H$ and avoiding $18$ and $0$, use the cubic Bézier

$$C(t)=\bigl(t^2,\;11639538\,t^3-4041291835\,t\bigr),$$

with the four Bernstein controls $C(l)$, $C(l)+(r-l)C'(l)/3$, $C(r)-(r-l)C'(r)/3$, $C(r)$. The unique crossing gives $t^2$; the interval fixes $\operatorname{sgn} t$. The inverse polynomial $V$ comes from expanding $1,U,\dots,U^8$ modulo $f$ and solving for $X$ in increasing powers of $X$; then $V(t)$ is the original root.

**$A_9$ proof (elementary, no computation).** $\operatorname{disc}(f)=(5^5\cdot37\cdot151\cdot613)^2$. Squarefree factor degrees mod $3,19,53$ are $9$, $1+1+7$, $2+3+4$ ⟹ transitive and even, contains a 7-cycle, and a 3-cycle (fourth power). A $3\times3$ block system cannot carry an order-7 element ⟹ primitive. The normal closure of a 3-cycle is full $A_9$ (triple-support connectedness argument). `[PROVED]`

**Disjointness from earlier work.** The resulting $A_9$ extension is disjoint even from the compositum of the **six earlier Voight examples**, with arbitrary solvable extensions and bounded-degree steps through degree 8 on top. Group argument: a direct product of copies of $S_9$ cannot surject onto $A_9$ (images of factors would be normal, no single factor surjects); for a finite tower take normal closures successively; degree-$\le 8$ kernels are subgroups of products of $S_8$'s, which have no $A_9$ quotient since $|A_9|>|S_8|$; solvable kernels are harmless. So surjection to $A_9$ factors through the initial group, and simplicity gives disjointness. Consequence: **none of the nine roots was obtainable from those earlier examples by those extra steps.** `[PROVED]`

**How the witness was found.** B5 trace criterion for $u\in K$, $s=\operatorname{Tr}(u)$: require $\operatorname{Tr}(u^3)=s^3$ and $\operatorname{Tr}(u^5)=s^5$. Newton's identities on adjoining the slot $-s$ give a sparse decic; here $s=-18$. Search acceleration: for a direction $v$ in the eight non-constant coordinates put $Z=9v-\operatorname{Tr}v$, $q=\operatorname{Tr}(Z^2)/9$, $c=\operatorname{Tr}(Z^3)/9$ (both integers); the first equation becomes $c=80s^3-3qs$. Tabulate admissible $s\in[-140,140]$ by the congruence mod 9 and this cubic mod 73; put the trace-zero basis direction innermost. **Search**: centred Euclidean radius 76, $1{,}978{,}955{,}449$ directions up to sign (including zero); found $q=29988$, $s=-18$. **Explicitly no completeness claim**; floats used for discovery only. `[VERIFIED]`

**Scope caveat (important).** This "does not establish membership in the field generated using just real trinomials and octics." It is an existence result for **one** independently chosen field. `[OPEN]` for uniformity.

### 1.2 `nonic-b5.md` — the local theorem for the whole nonic problem

**Setup.** $K$ *any* degree-9 number field, $A=K\times\mathbb Q$, $p_j(y)=\operatorname{Tr}_{A/\mathbb Q}(y^j)$,

$$V_A=\{p_1=p_3=p_5=0\}\subset\mathbb P(A),\qquad \dim V_A=6 .$$

**Local theorem.** `[PROVED]` + `[VERIFIED]` For *every* place $v$ of $\mathbb Q$, $V_A$ has a smooth $\mathbb Q_v$-point. **Wild ramification included. No restriction on the Galois group or discriminant.**

**Reduction to the nonic (§1).** Write $y=(u,-\operatorname{Tr}u)$; the equations on the nine rational coordinates of $u\in K$ are

$$\operatorname{Tr}(u^3)=(\operatorname{Tr}u)^3,\qquad \operatorname{Tr}(u^5)=(\operatorname{Tr}u)^5 . \tag{$\ast$}$$

If $K$ has a proper nontrivial subfield it is a tower of two cubics and the embedding is accessible; otherwise any projective rational solution of $(\ast)$ generates $K$, since $9a^3=(9a)^3$ with $a\in\mathbb Q$ forces $a=0$.

Newton's identities give

$$(T+\operatorname{Tr}u)\,\chi_u(T)=E(T^2)+R(T),\qquad \deg E=5,\quad R(T)=aT^3+bT,$$

with **rational** coefficients. Cross the rational quintic graph $Y=E(X)$ with the cubic Bézier parametrizing $(t^2,-R(t))$ on a suitable rational interval; take the signed square root of the first coordinate; recover $u$ by linear algebra. Constructors in `Pptc/Defs.lean`: `poly_graph`, `cubic_bezier`, `restrict`, `inter_x`.

**Essential restriction.** "The restriction to a rational quintic graph is essential. A point with arbitrary reachable coefficients need not provide such a graph."

**Test field $q_3$** (from `notes/algebraic/D0.md`):

$$X^9-4X^8-148X^7+461X^6+6268X^5-13296X^4-81715X^3+88440X^2+151202X+1 .$$

Nine real roots (Sturm); factor degrees $9$, $1+8$, $2+7$ at $41,29,11$ ⟹ transitive, doubly transitive (8-cycle), transposition (7th power) ⟹ $S_9$. "No rational B5 generator for it is claimed."

**Local reduction (§2).** Gradients of the three equations have rows $1,3y_i^2,5y_i^4$; three distinct squared values give rank 3. Splitting off a quadratic algebra reduces the cubic test to

$$[w]_B=[w^3]_B=0, \tag{2}$$

and the only partitions of 8 needing a real test are

$$(8),\;(7,1),\;(5,3),\;(4,4),\;(4,3,1);$$

the full 9-dimensional test $(\ast)$ only needs

$$(9),\;(6,3),\;(5,4),\;(3,3,3).$$

These index **all products of local fields**, not only unramified splitting types.

**Primes $p\ge 11$ (§3, tame).** Degrees 4,5,7,8 factors handle (2); Chevalley–Warning on the trace-zero hyperplane over the residue field for unramified odd degree 5 or 7; Hasse–Weil + Hensel for $e=3,f=3$ via a smooth plane cubic $\operatorname{Tr}_{U_3/k}(\xi a^3)=0$; Chevalley–Warning for unramified 9 since $3+5<9$. A **deformation with six nonzero slots** ($A_k=C\times D'$, $\dim 6,4$, $C\ni\epsilon$ with $\epsilon^2=d\in k^\times$, $[\epsilon]_C=0$) sets

$$y=\bigl(\epsilon+\lambda^3 s v+\lambda^6 h,\;\lambda^2 t w-3\lambda^6 h/2\bigr),$$

which at order $\lambda^6$ gives

$$18dh+3bs^2+ct^3=0,\qquad 30d^2h+10dbs^2=0,\quad\Longrightarrow\quad ct^3=3bs^2,$$

with $r=3b/c$, $t=r$, $s=r$; nonzero Jacobian in $(h,t)$, so the IFT gives smooth points. This closes $(3,3,3)$ and $(6,3)$. `[PROVED]`

**Finite certificates (§4).** PARI/GP `padicfields` flag 1, products up to reordering:

| prime | reps in degrees 1–9 | cubic tests (2) | two-equation tests $(\ast)$ |
|---:|---|---:|---:|
| 2 | 1, 7, 2, 59, 2, 47, 2, 1823, 3 | 3717 | 219 |
| 3 | 1, 3, 10, 5, 2, 75, 2, 8, 795 | 95 | 1775 |
| 5 | 1, 3, 2, 7, 26, 7, 2, 11, 3 | 107 | 203 |
| 7 | 1, 3, 4, 5, 2, 12, 50, 8, 7 | 101 | 85 |

Line test for (2): $w=a-[a]/8$, scalar polynomial $R(z)=64[a^3]-24[a][a^2]+2[a]^3=64[w^3]$. Plane test for $(\ast)$: $R(z)=\operatorname{Res}_Y(F,G)$; a simple $k$-root gives a smooth $k$-point because corank exactly one at a simple root of the resultant.

Checker verifies $v_p(R(t))\ge 2m+1$ and $v_p(R'(t))=m$; largest $m=33$. **All 6,302 certificates passed**, integer arithmetic, Hensel applies even at singular reductions. Reproduction: `check_b5_local.py` + `b5-fields.jsonl` + `b5-certs.jsonl`; regenerate with `b5-generate.gp` (PARI 2.17.3) in a fresh directory. `[VERIFIED]`

**Geometry (§6).** `[REVIEW]` Over $\mathbb C$ a singular point has at most two distinct squares; $p_1=p_3=0$ forces positive/negative multiplicity balance (determinant $ab(b^2-a^2)$) ⟹ rank-deficient locus has dimension $\le 1$ ⟹ complete intersection, normal, integral, anticanonical = hyperplane class. klt is verified by general linear sections (inversion of adjunction, Kollár Thm 1.93) with four cases: two distinct nonzero squares (rank 6, unchanged after quotienting the radial vector); $2h$ entries $\pm1$ with $1\le h<5$ (Du Val, $xy+z^l$); $h=1$ (discrepancy $3-3=0$, smooth projective cubic surface as tangent directions); five $+1$'s and five $-1$'s (quadric nonsingular, discrepancy $5-2-3=0$). Zhang ⟹ rationally connected. Brauer: SGA 2 factoriality + Grothendieck–Lefschetz + Hamm–Lê ⟹ $\operatorname{Pic}(\overline U)=\mathbb Z H$, permutation lattice, $\mathrm{Br}(X)/\operatorname{im}\mathrm{Br}(\mathbb Q)=0$.

**The conditional statement.** Local points everywhere ⟹ Brauer–Manin set nonempty ⟹ **Colliot–Thélène for rationally connected varieties** would give $X(\mathbb Q)\neq\varnothing$, whose image solves $(\ast)$, which solves **every primitive totally real nonic**. `[CONDITIONAL]` Only the Hasse-principle part for these twists is needed; it is not proved. `[OPEN]`

### 1.3 `nonic-levels.md` — eight special levels of the target polynomial

**Theorem.** `[PROVED]`(§1–4) + `[CONDITIONAL]`(§4, Hilbert irreducibility) Let $K$ be *any* totally real field of degree 9. One can choose a generator with monic rational minimal polynomial $f$ and exhibit eight distinct real **solvable** numbers $r_1<\cdots<r_8$ such that

- every real solution of $f(t)=r_i$ is in $P$, by a **single Bézier crossing per requested root** after solvable operations;
- the numbers of real solutions, in order, are $1,3,9,9,9,9,1,1$, with $r_4<0<r_5$;
- the eight values form **one Galois orbit**; over their splitting field the eight nonics have joint splitting group $S_9^{\,8}$;
- the splitting field of the resulting **degree-72** polynomial can be taken disjoint from any prescribed finite Galois extension of $\mathbb Q$, including the normal closure of $K$.

Thus: **four independent, completely real, full symmetric nonics on the same polynomial map as the target, with precisely the same first eight power sums as the target.**

**Engine: a quartic followed by a quadratic.** Centre to kill $s_8$; in $f(t+h)=\sum s_i t^i$ set

$$a=\tfrac{s_8}{3},\quad b=\tfrac{s_7}{3}-a^2,\quad X=t^3+at^2+bt,\quad u=s_6-a^3-6ab,$$
$$v=s_5-3a^2b-3b^2-2au,\quad w=s_4-3ab^2-(a^2+2b)u-av,$$
$$j=s_3-b^3-2abu-bv,\quad k=s_2-b^2u-aj,\quad H=s_1-bj .$$

Then $f(t+h)=G(X)+(vX+k)t^2+wt^4+Ht$ with $G(x)=x^3+ux^2+jx+s_0$. The apparently weight-eight $H$ has degree $\le 4$ in $h$.

With $R(x)=4wG(x)-(vx+k)^2$ and $Y=2wt^2+vX+k$:

$$4w\bigl(f(t+h)-r\bigr)=Y^2+R(X)-4wr . \tag{1}$$

Choose $c$ a real root of $R'$ and $r=R(c)/(4w)$; then $R(x)-4wr=4w(x-c)^2(x-d)$ and the second curve is rationally parametrized: $x=d-m^2/(4w)$, $y=m(x-c)$. Both parametrizations have degree $\le 3$ ⟹ Bernstein form, compact rational intervals, rational isolating rectangle. Candidate levels are the roots of

$$L(r)=\operatorname{Res}_h\bigl(H,\operatorname{disc}_x(R(x)-4wr)\bigr), \tag{2}$$

degree 8, separable. Each level belongs to exactly one quartic–quadratic pair ⟹ conjugation fixes the pair ⟹ **solvability of the splitting field of $L$**.

**Exact examples.** `check_nonic_levels.py` (SymPy) on the repository's totally real $\mathrm{PSL}_2(8)$ nonic and on $q_3$: the octics (2) are irreducible with 8 and 4 real roots, zero is not a root, level polynomial has 8 real roots; exact order and position of zero verified by rational interval arithmetic. `[VERIFIED]`

**Galois verification (§3).** $B=C_2^4\rtimes S_4$ on four pairs; degree-72 polynomial is $L(f(t))$; group embeds in $G=S_9^8\rtimes B$ and equals it. Five-step proof: (i) $L$-types $8$, $1+1+6$, $1^6+2$ ⟹ four-cycle + three-cycle + a switch ⟹ level group $B$; (ii) simple residue roots give $f-r$ types $9$, $1+8$, $2+7$ ⟹ $S_9$ per level; (iii) the product-of-eight-discriminants sign character is nontrivial (two primes of type 8 with opposite quadratic characters of $\operatorname{Res}(L,D)$); (iv) square-class relations form an invariant binary subspace, any nonzero one contains the all-ones vector, excluded by (iii); (v) subdirect product of nonabelian simple groups is a product of diagonals (Goursat), and no two factors can be coupled because an odd-in-one-factor element acts outer there and inner elsewhere, while $C_{S_9}(A_9)=1$. `[VERIFIED]` by script.

**The one missing operation (§5).** `[OPEN]` For every $\eta>0$ a single crossing of a cubic Bézier with the **positive branch**

$$y=\sqrt{x^3+x^2+\epsilon},\qquad 0<|\epsilon|<\eta,$$

in a short interval around an ordinary point suffices for any totally real nonic field, with all drawing parameters (including $\epsilon$) real solvable, either sign of $\epsilon$ prescribable. **The toolkit does not give this graph as a primitive.**

Split model: $X=t^3-3t$, $Y=X/20+t^2/50+t/40+1/5$, $f_*=X^3+X^2-Y^2$; nine distinct real roots; simple root $h=-5/8$ of $H$ with $w=-1/2500$; completing the square recovers exactly $X^3+X^2-Y^2$ up to translation of the cubic coordinate and sign of the square root. Locally $f(t+h)=g(X)-Z(t)^2$ with $g=R/(4w)$, $Z=Y_{(1)}/\sqrt{-4w}$; at the local minimum $g(c+s)=s^3+bs^2+e$ with $b>0$ near 1, giving $x=(X-c)/b$, $y=\pm Z/b^{3/2}$, $\epsilon=e/b^3$. At the model $Y>0$ at all nine roots ($|t|<2$, $X\ge-2$, $Y\ge 1/5-2/20-2/40>0$). At $\epsilon=0$ the graph is $(m^2-1,\,m(m^2-1))$, a legal Bézier; a nonzero perturbation gives a smooth cubic for small enough $\eta$. "**No limiting argument supplies the exact missing intersection.**"

**Sharper form (§6).** `[PROVED]` One can require all coefficients of the Bézier and of

$$d\,y^2=x^3+x^2+\epsilon,\qquad d>0 \tag{3}$$

to lie in **one** totally real solvable octic field $F=\mathbb Q(\epsilon)$ with normal closure disjoint from the target, where $\epsilon$ has a conjugate $-4/27-\epsilon$ in $F$, either sign, arbitrarily small nonzero modulus. Split seed: roots of the nonic are the integers below divided by $10^8$:

$$-144801096,\;-109882503,\;-86323776,\;-48902358,\;-15899886,\;49515441,\;81669641,\;133349376,\;141275162 .$$

`check_normalization` certifies eight distinct real levels; the *sixth* lies between $0.026$ and $0.029$ with no critical value between $0$ and $0.029$; it comes from a local minimum $c$ of $g=R/(4w)$ with $w<0$; subtracting it makes that level exactly zero while all roots stay real and distinct. Then

$$r'=r+\tfrac{4b^3}{27},\qquad \epsilon=\frac{r}{b^3}=\frac{4r}{27(r'-r)},\qquad d=-\frac{1}{4wb^3},$$

and $\mathbb Q(\epsilon)=\mathbb Q(r)$ with eight distinct conjugates; in fact $\epsilon+2/27$ is a square root of an element of the totally real quartic $\mathbb Q(h)$. "The unresolved step is to perform their crossing using only the actual rules. Passing to the singular limit, or taking the accessible roots at the other levels, does not justify it."

### 1.4 `voight-nonics.md` — every totally real field with $|D_K|^{1/[K:\mathbb Q]}\le 14$

**Theorem.** `[PROVED]` given Voight's enumeration. Let $P$ be the PowerPoint field. Every embedding of every totally real number field $K$ with $|D_K|^{1/[K:\mathbb Q]}\le 14$ has image in $P$; same for the compositum of their normal closures. In particular the **six primitive nonics** in this range give six **linearly disjoint** totally real $S_9$ splitting fields inside $P$.

**Coverage.** Voight, *Enumeration of totally real number fields of bounded root discriminant* (corrected version), Thm 2 + nonic table: **1,229 fields**, all of degree $\le 9$; **11 nonics**; **5** have a cubic subfield (two cubic steps); every degree through 8 is covered by `Pptc/Octic/Main.lean`.

**Explicit certificates** ($U$ coefficients listed from the constant term; $\alpha$ a root of Voight's polynomial; $s=\operatorname{Tr}u$):

| $D_K$ | $U$ coefficients | $s$ |
|---:|---|---:|
| 9685993193 | 2, −1, −15, −1, 23, 0, −9, 0, 1 | 2 |
| 11779563529 | 11, 12, −74, −30, 120, 14, −52, −3, 6 | 4 |
| 16898785417 | −9, −29, 32, 66, −41, −40, 19, 7, −3 | −2 |
| 18625670317 | 2, 11, −13, −21, 8, 9, −1, −1, 0 | −2 |
| 18756753353 | −2, −10, 24, 31, −30, −21, 13, 4, −2 | −4 |
| 20370652633 | −27, −25, 243, 136, −465, −175, 226, 37, −26 | 2 |

Smallest field, worked out completely:

$$f(X)=X^9-9X^7+24X^5-2X^4-20X^3+3X^2+5X-1,$$
$$u=\alpha^8-9\alpha^6+23\alpha^4-\alpha^3-15\alpha^2-\alpha+2,$$
$$(T+2)\chi_u(T)=T^{10}-11T^8+43T^6-70T^4-T^3+40T^2+3T-2,$$

so the two curves are $Y=X^5-11X^4+43X^3-70X^2+40X-2$ and $(t^2,t^3-3t)$. Concretely, restrict the Bézier to $-1/3\le t\le-1/4$ (one root there by Sturm); read $t=-\sqrt X$; the smallest root of $f$ is

$$-1+3t-6t^2-10t^3+14t^4+6t^5-7t^6-t^7+t^8 .$$

**Independence.** Checker verifies $(1,8)$ and $(2,7)$ factorizations at two unramified primes per row ⟹ transitivity + 8-cycle ⟹ double transitivity, and the 7th power is a transposition ⟹ $S_9$. The six polynomial discriminants are **pairwise coprime**, so each successive splitting field meets the previous compositum in a field unramified at every finite prime of $\mathbb Q$, hence $\mathbb Q$ by Minkowski ⟹ group $S_9^{\,6}$. `[VERIFIED]`

**Verification.** `check_voight.py` (Python ≥3.10 + SymPy): irreducibility, real root counts, polynomial discriminants, both trace equations, (1), generation, inverse polynomial identity, all **54 requested embeddings**; `--draw` regenerates `nonic-controls.txt`. `[VERIFIED]`

**Explicit scope limits.** "It does not establish the claim with the MathOverflow operations and octics alone. Nor does it establish that every totally real nonic is reachable." No uniform bound on search distance.

### 1.5 `real-octics.md` — four coefficients with real octic roots

Let $F\subset\mathbb R$ contain every real root of every polynomial of degree $\le 8$ over $F$; $M_8$ = closure of $L$ under the original trinomial operations *and* arbitrary real octic roots, coefficients allowed to depend on earlier answers.

**Theorem.** `[PROVED]` + `[REVIEW]` Let $E$ be a finite étale $F$-algebra of degree $n\ge 9$ with $E\otimes_F\mathbb R\cong\mathbb R^r\times\mathbb C^s$, $r\ge 1$, $s\ge 3$. There is a generator $z$ of $E$ with

$$\operatorname{Tr}(z^j)=0\qquad(1\le j\le 4),$$

and such generators over $F$ are **dense** on a nonempty real open part of the trace locus (and can avoid any proper algebraic subvariety of it). Newton then gives $X^n+c_5X^{n-5}+\cdots+c_{n-1}X+c_n$; in degree 9, $X^9+aX^4+bX^3+cX^2+dX+e$ — **both** degree-9 signatures with $\ge 3$ pairs.

**Key idea.** Hilbert's degree-nine construction uses a line on a cubic surface; here we find the line on the *common trace quadric and cubic* first (pencil of degree 5, intersection of degree $\le 6$), then an isotropic plane through the line; on that plane the cubic leaves a residual conic, and conic ∩ quartic costs at most 8.

**Explicit real line.** Trace pairing $\langle x,y\rangle=\operatorname{Tr}(xy)$, $p_i=\operatorname{Tr}(x^i)$, $V=1^\perp$, signature $(r+s-1,s)$. Two conjugate pairs carry $P$'s entries $1+i,1-i,-1+i,-1-i$; a disjoint block of five carries the roots of $T^5-T-b$ in $Y$ ($b=1$ for $s\ge4$; $b=1/4$ for $s=3$, giving three real roots and one pair). Then $p_4(P)=-16$, $p_5(P)=0$, $p_4(Y)=4$, $p_5(Y)=5b$; $R=P+\sqrt2\,Y$ has $p_4(R)=0$, $p_5(R)\ne0$, $\operatorname{Tr}(R^3P)=-16$. An open independence condition $\{1,P,Y,P^2,PY,Y^2\}$ is imposed by an explicit tangent deformation (nonzero derivative of the exterior product).

**Transversality.** $Z=R^2$ lies in $V$, is $\perp U=\langle R,P\rangle$, $p_2(Z)=p_4(R)=0$. On the plane $x=R+uP+vZ$ the trace cubic is divisible by $3v$; residual conic

$$G(u,v)=\operatorname{Tr}\bigl((R+uP)^2Z\bigr)+v\operatorname{Tr}\bigl((R+uP)Z^2\bigr)+v^2\,p_3(Z)/3,$$

with Jacobian $\begin{pmatrix}2A&p_5(R)\\4A&4p_5(R)\end{pmatrix}$, determinant $4A\,p_5(R)\ne0$. `check_octics.py` gives pre-deformation determinants $-1280\sqrt2$ and $-320\sqrt2$. `[VERIFIED]`

**Descent.** Only two facts needed: real points of a nonsingular indefinite quadric over $F$ are dense; an isolated real solution of a projective system over $F$ with Bézout bound $\le 8$ is defined over $F$. Degree chain: 2 (null directions), 3 (first cubic), 5 (pencil), 6 (second point), 2 (plane), **8** (final conic ∩ quartic). `[REVIEW]`

**Effect (§5).** Every quintic from earlier work is solved directly over $M_8$; genus-five canonical curves are degree 8 so a transversal hyperplane section suffices. $M_8$ has no nontrivial real extension of degree $\le 8$ inside $\mathbb R$. **Boundary**: for a *trickier* signature, an irreducible degree-9 polynomial with 1 or 3 real roots still needs $X^4,X^3,X^2$ removed; and a **totally real** irreducible nonic has positive definite trace form, so even $p_2=0$ is impossible for a nonzero element — the first new totally real symmetric target is degree 9. The sign-selection strategy passes to a degree-18 extension with 2 real embeddings and 8 nonreal pairs, where four vanishing power sums hold; reaching the degree-18 trinomial needs vanishing through power 16. `[OPEN]`

### 1.6 `quartic-descent.md` — six traces for totally real targets using only real quartics

**Theorem.** `[PROVED]` + `[REVIEW]` Let $F\subset\mathbb R$ be closed under real roots of equations of degree $\le 4$. Let $K=F(y)\subset\mathbb R$ be totally real of degree $d\ge 9$ over $F$ with a distinguished embedding. Then there exist $A,W\in K$ with $W$ **positive** at that embedding and **negative** at every other, such that

$$P(X)=N_{K/F}\bigl((X-A)^2-W\bigr)=X^{2d}+\sum_{j=0}^{2d-7}a_jX^j$$

is irreducible with exactly **two real roots**, and the given $y$ is the value of the same polynomial over $F$ at either real root.

Applies to the **original field $M$** of MO 518307 without adding the octic operation. "It does not yet give a trinomial. For a totally real nonic the tail still starts at $X^{11}$."

**Real approximation lemma (§1).** $Q,H,C$ forms over $F$ in eight variables of degrees $2,2,3$; $Q$ of signature $(7,1)$; the pencil of $Q,H$ has determinant with eight simple roots and contains a real nonsingular member of signature $(4,4)$; $R$ a common real projective zero with independent differentials. Then $F$-points approximate $R$ arbitrarily closely. Proof in three parts: $B=F(i)$ contains all roots of all degree-$\le4$ polynomials over it (square roots by real/imaginary formulas; cube roots by real cube root of the modulus plus the triple-angle cubic; then cubic and quartic formulas); $B$-points of $S=\{Q=H=C=0\}\subset\mathbb P^7$ are dense in the complex points (maximal isotropic 3-space on the quadric, split quadric surface over $B$, bihomogeneous $(3,3)$ restriction); a real plane through $R$ with an ellipse meeting the cubic in two simple real points and a nonreal pair; then reconstruct the plane over $F$ from the conjugate pair $P,\overline P$ via

$$\lambda'=\frac{b_H(P',\overline P')}{b_Q(P',\overline P')}\in F,$$

removing the known quadratic factor so the last intersection has degree $\le 4$.

**Certificate (§2).** Starting values for the totally real case: $A_1=0$, $W_1=1$; $A_j=\cos((j-1)\pi/d)$, $W_j=-\sin^2((j-1)\pi/d)$ — the roots of $X^{2d}-1$. Certificate:

$$A=(-9,-6,-3,0,1,2,3,5,7,0,\dots,0),\qquad W_i=0\ (i>9),$$

solving for the first two $W$ coordinates and using the next seven as variables, gives $\det(H-tQ)=(-64/9)f(t)$ with

$$f(t)=1831631t^8-2124726t^7-94399733t^6+180379728t^5+846683793t^4-1801577646t^3-550294479t^2+1414756692t+51744420,$$

leading coefficient nonzero mod 7 and discriminant $\equiv 4 \pmod 7$. `check_six_traces.py`. `[VERIFIED]`

**Uniform version (§3).** For signature $r+2s=d$ with one distinguished real embedding put $k=\max(0,9-r-s)$, $D=d+k$, $T=K\times F^k$; then $y$ is recovered from either real root of a separable $X^{2D}+\sum_{j=0}^{2D-7}b_jX^j$ with exactly two real roots. $d\ge17$ always gives $k=0$; if $k>0$ the $k$ known nonreal quadratic factors must be retained.

**Boundary (§4).** "For either method we need to get beyond the remaining coefficients to obtain an allowed trinomial. No solution of the unrestricted closure problem is claimed."

### 1.7 Cross-cutting table

| result | object | degree / size | group | status |
|---|---|---|---|---|
| `a9` | one explicit totally real field | 9 (degree-72 free) | $A_9$ | solved, verified |
| `nonic-b5` | $V_A=\{p_1=p_3=p_5=0\}$ | dim 6, 6,302 local certs | any | local proved; global `[CONDITIONAL]` |
| `nonic-levels` | 8 levels of one nonic | 9 / 72 | $S_9^8\rtimes B$ | proved; job 0 `[OPEN]` |
| `voight-nonics` | $|D_K|^{1/9}\le14$ | 6 × 9, 54 embeddings | $S_9^6$ | proved given Voight |
| `real-octics` | 4 vanishing traces | $n\ge9$, $s\ge3$ | — | proved, `[REVIEW]` |
| `quartic-descent` | 6 vanishing traces | $2d$, tail from $X^{2d-7}$ | — | proved, `[REVIEW]` |

---

## 2. Offset & Translated-Offset Nonics (`offset-nonics`, `translated-offset`)

### 2.1 `offset-nonics.md` — one cubic offset plus a conic

Base field $P$ with the repository's theorem that it contains all real roots of polynomials over itself through degree 8. Uses the **full toolkit**.

**Result.** There is a test for a monic nonic $f$ over $P$: are its roots nine of the intersections of a particular offset construction? **Real existence suffices.** The extra tenth root and all curve parameters are recoverable in $P$, even when a real representation was given with arbitrary real parameters. Ordinary case: only a **sextic and a cubic** as root steps for the parameters; exceptional case: a **septic**. The final crossing is essential.

**The offset curve.** Start from the cubic Bézier $(u^3-3u,\,3u^2)$ — speed $3(1+u^2)$, left unit normal $(-2u,\,u^2-1)/(1+u^2)$ (a Pythagorean-hodograph cubic). Offset by $-3c_0/2$, add $3c_0/2$ to the second coordinate, divide that coordinate by 3, put $u=t/\sqrt r$, $r>0$, $c_0=c/r^2$, scale coordinates by $r^{3/2},r$. With $s=t^2$, $z=s+r$:

$$x=t\Bigl(s-3r+\frac{3c}{z}\Bigr),\qquad y=s+\frac{c}{z}.$$

This is a rational curve of degree five with two simple complex poles and a triple pole at infinity (`HANDOFF.md`). For any specified real parameter a short rational interval in $u$ makes the cubic injective, so the offset constructor applies to the whole short Bézier and can simultaneously isolate a root of the crossing polynomial.

**The conic.** $x^2+(Ay+B+rA)x+Q(y)=0$, $\deg Q\le 2$, coefficients in $P$; smooth real branches are drawable by diagonalization, scales, translations and the repository's affine transformations (prototypes: circle, parabola, positive branch of $XY=1$). A real degenerate conic costs at most quadratic steps. **In the irreducible nonic case a split conic is impossible since each line gives degree at most 5.**

**The test.** Write $(t-w)f(t)=F(s)+t\,O(s)$ with $O(s)=As^4+Bs^3+Cs^2+Ds+E$, all five letters affine in the extra root $w$; $F$ monic of degree 5. Require $r>0$, $c\ne0$ and

$$C=4Ac-6Ar^2-Br,\quad D=4Acr-8Ar^3+3Bc-5Br^2,\quad E=3A(c^2-r^4)+3Br(c-r^2). \tag{1}$$

With $F(z-r)=\sum_{j=0}^5e_jz^j$ the two remaining conditions are

$$e_0=c^2e_4,\qquad e_1=c\,(e_3+3c). \tag{2}$$

*Derivation.* Multiply the conic by $z^2$; the odd coefficient after removing $t$ is $((s-3r)(s+r)+3c)\bigl(A(s(s+r)+c)+(B+rA)(s+r)\bigr)$, which expands to (1). For the even part use $R(z)=(z-r)(z-4r+3c/z)^2$, which satisfies

$$R(z)-R\bigl(c/z\bigr)=(z-c/z)^3 .$$

Then $F(z-r)/z^2-R(z)$ is invariant under $z\mapsto c/z$ exactly when (2) holds, and its Laurent degrees lie in $[-2,2]$, so invariance makes it a quadratic in $z+c/z=y+r$ — this supplies $Q$ by linear algebra over the field of parameters. Both implications are exact.

**Recovery.** If $f$ is reducible over $P$ all real roots are already available; else $f=f_0(s)+t f_1(s)$ with $f_0,f_1$ coprime, so $O=f_0-wf_1$ never vanishes identically. If $A=0$ then $w$ is the coefficient of $t^8$ in $f$, (1) forces $B\ne0$ and gives $r=-C/B$, $c=(D+5Br^2)/(3B)$. If $A\ne0$, eliminate $c=(C+6Ar^2+Br)/(4A)$, form $J,K$ (e.g. $J=-8A^2r^3+2ABr^2+(4AC+3B^2)r-4AD+3BC$), and

$$\operatorname{Res}_r(J,K)=-16384\,A^8\,S(A,B,C,D,E),$$

with $S$ homogeneous of degree 6. So $w$ solves a **sextic** unless $S$ vanishes on the whole pencil, in which case $r$ solves the **cubic** $J=0$. `check_offset.py` verifies symbolically. `[VERIFIED]`

**Exceptional pencil (§3).** If $S\equiv0$: $O/A$ factors into two monic quadratics with root-pair data $U=2r$, $V=3(c-r^2)$, $W=-2r-B/A$, $Z=V/3-rW$, so $6Z=2V-3UW$; transitivity on four letters (orbit graph is a matching, a 4-cycle or complete) forces the same relation with pairs exchanged, hence $Z=V$ and $3UW=-4V$; comparing coefficients,

$$C=\tfrac{2VA}{3},\quad D=VB,\quad E=V^2A,\qquad\text{so }4AE=9C^2 .$$

$V=3C/(2A)$ is a constant $v\in P$ (nonzero by irreducibility) and $b=B/A$ is an invertible fractional-linear function of $w$. The reduced $J,K$ are, up to scalars,

$$(4r-3b)(3br+6r^2-2v),\qquad(15br+30r^2+22v)(3br+6r^2-2v);$$

if the common factor is nonzero then $3b=4r$ and $50r^2+22v=0$ — only a **quadratic**; otherwise $b=2v/(3r)-2r$, $c=r^2+v/3$, $w$ is a quotient of quadratics, and the first condition of (2) has degree **at most 7**. All real solutions still have parameters in $P$.

**Full-dimensional family (§4).** $r=1$, $c=10$, hyperbola

$$\bigl(x+50(y-7)\bigr)\bigl(x+40(y-10)\bigr)+x=0,$$

crossing at $t=0$ leaves

$$f_*(t)=t^9+90t^8+1996t^7-839t^6-29942t^5+3899t^4+113892t^3-18095t^2-53271t+4077,$$

nine real roots; factor degrees $9$, $1+8$, $2+7$ at $11,23,7$ ⟹ $S_9$. Rank: with $d=1+t^2$, $X=t((t^2-3)d+3c)$, $Y=t^2d+c$, $N=d^2\operatorname{conic}(X/d,Y/d)$, the eleven vectors

$$X^2,\;XY,\;Y^2,\;Xd,\;Yd,\;d^2,\;\partial_cN,\;N',\;tN',\;t^2N'-10tN,\;f_*$$

are independent, determinant $8941856672986214552640000$; evaluating at the nine retained roots has kernel spanned by $N,f_*$, so the map to nine retained roots has full rank. Hence a rational parametrization of inputs with a marked extra crossing; vary $c$, four normalized conic coefficients, the marked parameter, and three projective parameters.

**Independent fields.** $f_\lambda=f_*+\lambda((t^2-3)d+30)d$, $\Delta(\lambda)$ squarefree of degree 14; impose $\lambda$ real-small and $\equiv 0$ at $7,11,23,31$; then a Schur-type argument produces a fresh prime with a simple root of $\Delta\bmod p$ and odd valuation, giving new discriminant fields ⟹ linearly disjoint splitting fields.

**B5 exclusion (§5).** Here "B5" means a crossing of a rational quintic graph up to affine transformations with $(t^2,at^3+bt)$, allowing terms of degree $\le 1$ in $t^2$ to be transferred between curves. For ten entries with $m_j=\sum y_i^j$, B5 needs $m_1=m_3=m_5=0$, and depressing the quintic gives

$$B_3=\frac{m_2^2-10m_4}{40},\qquad B_2=-\frac{m_2^3-15m_2m_4+50m_6}{300},$$

with $B_3<0$ for ten real entries with at least nine distinct (strict Cauchy–Schwarz on squares), and $B_2^2/B_3^3$ affine-invariant, hence required rational.

Certificate for **every monic rational nonic $\equiv f_*\pmod{31}$**: with $g(z)=\prod(z-t_i)$ and $z\ne t_i$,

$$y_i=\delta_i+h,\quad \delta_i=\frac{9g(z)}{z-t_i}-g'(z),\quad y_{10}=-9h,$$

$$L_3=p_3+3p_2h-720h^3,\qquad L_5=p_5+5p_4h+10p_3h^2+10p_2h^3-59040h^5 .$$

The resultant in $h$ has degree $\le 105$ in $z$ with leading coefficient nonzero mod 31 (which also excludes the affine case at infinity); $g^3$ divides it automatically (Bézout/order argument near $z=t_i$); the quotient $M$ has degree **78**, unit leading coefficient at 31; all eligible poles are roots of $M$, integral at every place above 31. With

$$U=m_2^2-10m_4,\quad V=m_2^3-15m_2m_4+50m_6,\quad I=V^2/U^3,$$

the checker verifies $U$ is a unit and $\gcd(M,I^{31}-I)=1$; hence no residue of $I$ lies in the prime field, while a rational $I$ would reduce into it. `[VERIFIED]`

**Scope of that exclusion (precise).** It concerns a **single fractional-linear transformation of the nine input roots, plus a freely chosen tenth entry**, applied to every monic rational nonic congruent to $f_*$ at 31. "It does not concern changing to a different primitive element by a general higher-degree polynomial." `[PROVED]` within that scope.

**Status.** Section 1–3 give a proved inverse (sextic + cubic, exceptional pencil handled); §4 gives an infinite family of disjoint $S_9$ nonics drawn by legal toolkit operations. The open gap: for each target one needs a *reachable* choice of generator satisfying the two residual equations — "the real inverse function theorem alone cannot do this." `[OPEN]`

### 2.2 `translated-offset.md` — one explicit determinant

**Local theorem.** `[PROVED]` + `[REVIEW]` + `[VERIFIED]` There is an open neighbourhood $\mathcal U$ of $f_*$ in the real coefficient space of monic nonics and an explicit integer polynomial $\mathcal D$ such that on $\mathcal U$

$$\mathcal D(f)=0\iff \text{a translate of the parameter admits the real offset construction},$$

with a **simple** zero at $f_*$, transverse to a projective change of parameter. On that patch the translation and curve data are **rational functions of the input coefficients** — no root extraction at all in the smooth nondegenerate case. Hence *every* $f\in\mathcal U$ with coefficients in $P$ and $\mathcal D(f)=0$ has **all nine roots in $P$**.

$\mathcal D$ has **weight 1638** under scaling of the roots and defines the irreducible closure of the translated family over $\mathbb C$.

**Matrix construction.** For $N(t)=F(t^2)+tO(t^2)$ of degree $\le 10$, let $L(N)$ be the column of

$$\begin{pmatrix}
C-4Ac+6Ar^2+Br\\
D-4Acr+8Ar^3-3Bc+5Br^2\\
E-3A(c^2-r^4)-3Br(c-r^2)\\
e_0-c^2e_4\\
e_1-c(e_3+3ce_5)
\end{pmatrix}$$

(the last form carries $e_5$ because nonmonic $N$ is allowed — this is the monic-form $e_1=c(e_3+3c)$ of `offset-nonics` generalized; no contradiction). Put

$$\alpha=L\bigl(tf(t+h)\bigr),\qquad \beta=L\bigl(f(t+h)\bigr),$$

so $\alpha-w\beta=0$ is exactly the translated crossing with extra root $w$; all ten minors $G_{ij}=\alpha_i\beta_j-\alpha_j\beta_i$ must vanish.

Weights: $h,r,c\mapsto 1,2,4$; $f_i\mapsto 9-i$. $\alpha$ has weights $(5,7,9,10,8)$; $\beta$ has $m_i-1$. Then $M(f)$ has **888 columns** (monomials in $h,r,c$ of weight $\le 31$) and **1801 rows** (each $G_{ij}$ times monomials of weight $\le 31-(m_i+m_j-1)$); entries at most quadratic in the input coefficients.

**Row selection.** Solution at $f_*$ is $h=0$, $r=1$, $c=10$, $w=0$ with monomial vector $v$. Let

$$\dot f=9tf_*-t^2f_*'-90f_*,$$

the derivative of $(1+ut)^9f_*(t/(1+ut))$ at $u=0$ after monic normalization (roots $t_i/(1-ut_i)$). Replace the constant column of $M(f_*)$ by $(dM_{f_*}[\dot f])v$, reduce mod 31, sort rows by increasing total weight (stable), pick the first available pivot per column, and keep the 888 corresponding rows of the **unmodified** matrix; call the determinant $\mathcal D(f)$. Then the modified matrix has 888 pivots mod 31, $\mathcal D(f_*)=0$, $d\mathcal D_{f_*}[\dot f]\ne0$, $\operatorname{rank}M_0(f_*)=887$, and the weight is 1638. "The number 31 in the cutoff and the prime 31 play independent roles." `check_translation.py`. `[VERIFIED]`

**Descent (§3).** Normalize the conic coefficient of $x^2$ to 1; its other five coefficients, $r,c,h$ and the marked root $w$ satisfy one constraint (conic through the marked point, solvable for the constant since $w^2+r\ne0$) ⟹ eight free parameters and a rational map to $f$ (divide by $t-w$, undo the translation). On the image the kernel of $M_0(f)$ recovers $h,r,c$ (constant component 1, read the three linear monomials; the other 887 columns are independent at the example), $w=\alpha_i/\beta_i$, then the conic via §2 of the offset note. So the parameter map has rank 8 and its image is a relative neighbourhood of $f_*$ in the smooth eight-dimensional $\mathcal D=0$ manifold.

**Application to an arbitrary totally real nonic.** Approximate the nine ordered roots of $f_*$ by one element of the target field in a rational basis; let $f_u$ be the monic normalization of $(1+ut)^9f(t/(1+ut))$; for close approximation $\mathcal D(f_u)=0$ has a **unique nearby real solution** in a fixed small interval about 0, by transversality. **If that one number belongs to $P$, the whole construction works** and the original generator is recovered inverting the fractional-linear map. "This is a scalar reduction. The determinant may have high degree in $u$, and real existence of the parameter does not prove reachability." `[OPEN]` — one scalar.

**Weight 1638 is intrinsic (§4).** Over $\mathbb C$, substitute binary forms $f_i=F_{9-i}(a,b)$; the number of parameters $[a:b]$ on the hypersurface $H$ (with multiplicity) is its weight. On $\mathbb P^5$ with coordinates $[a:b:h:R:C_0:w]$ (using $r=R^2$, $c=C_0^4$) the five equations have degrees $5,7,9,10,8$. Exceptional loci ($r=0$, $c=0$, $w^2+r=0$, $\beta=0$) each drop dimension to $\le 7$ and are avoided generically. At infinity ($a=b=0$, $f=t^9$) the highest-weight parts of the minors have 36 independent columns mod 31 and $h^{20},r^{10},c^5$ lie in their ideal, so the only projective point is $w=1$; the lowest-degree parts there are $-\beta_i$ of degrees $4,6,8,9,7$ with no common nonzero zero, giving local length $4\cdot6\cdot8\cdot9\cdot7=12096$. Bézout: $5\cdot7\cdot9\cdot10\cdot8=25200$; finite part has eight lifts per parameter ($2$ for $R$, $4$ for $C_0$). Hence

$$\frac{25200-12096}{8}=1638 .$$

`[PROVED]` (with the mod-31 block check `[VERIFIED]`).

**Section 6: the projective parameter has generic degree $\ge 2430$.** `[PROVED]` + `[VERIFIED]` $\mathcal D$ is translation-invariant and homogeneous of total degree $W=1638$ in the nine roots; let $d$ be its degree in one root. Substituting $x_i/(1-ux_i)$: at each pole $1/x_i$ the order is exactly $d$; at infinity (add $1/u$ to every transformed root) the order is $2W$; the reduced numerator has degree $9d-2W$. `check_pole.py` (python-flint) substitutes $(t-v)g(t)$ mod 31 with $g$'s ascending coefficients $(1,9,13,5,-5,3,12,-1,1)$, forms $A+vB+v^2C$ from values at $0,\pm1$ ($A$ invertible), takes the characteristic polynomial of $\begin{pmatrix}-A^{-1}B&-A^{-1}C\\I&0\end{pmatrix}$ — which is $z^{1776}\det(A+z^{-1}B+z^{-2}C)/\det A$ — and finds order 1142 at zero, so $d\ge634$ and

$$9\cdot 634-3276=2430 .$$

**Consequence:** the determinant **cannot** be treated directly as an octic. "It does not exclude specializations, solvable towers or mixed operations."

**Status.** Local theorem proved with computer-assisted ranks; a single explicit scalar obstruction to uniformity. "No Lean formalization is claimed."

### 2.3 Summary of the offset pair

| item | `offset-nonics` | `translated-offset` |
|---|---|---|
| curves | cubic Bézier offset (deg 5) + conic | same, plus translation $h$ of parameter |
| engine | sextic in $w$ + cubic in $r$ (septic in exceptional) | one $888\times888$ determinant, weight 1638 |
| example | $f_*$, $r=1$, $c=10$, $S_9$, 9 real roots | same, $h=0$, $w=0$ |
| family | infinite, 9-dim, disjoint $S_9$ fields | whole 8-dim translated locus near $f_*$ |
| obstruction | no simultaneous fractional-linear B5 for the family | projective degree $\ge 2430$ |
| gap | reachable generator with the two residual equations | reachable scalar $u$ with $\mathcal D(f_u)=0$ |

---

## 3. Transcript-Only Findings & User Decisions (from `08_*.md`)

These are present in the cleaned transcript but **not** in `outputs/HANDOFF.md` or in the individual notes.

**1. Opening instruction (turn [1]).** "Can you continue the work from *Continue real-root closure research*? I want you to attempt to make real progress towards a positive or negative answer to the original question. **not just stronger restrictions like the last few sessions have established.**" This is the standing anti-pattern the user rejects: another necessary-condition or bounded-tower obstruction is not progress.

**2. The octic offer (turn [15]).** "Would you like to start considering the extra ability that the problem mentions at the end (namely, taking real roots of octics where the coefficients are real reachable numbers?)" — the user *initiated* the $M_8$ variant; it was not the agent's idea.

**3. Standing goal text (turns [81], [89], [90]).** The literal objective in force for most of the session:

> "Prove or disprove https://mathoverflow.net/questions/518307/is-the-closure-of-the-real-solvable-numbers-under-real-roots-of-xn-ax-b-r. Allow yourself to also use the degree-8 real-root-taking.
> Additionally, allow yourself to use the full toolkit in `C:\dev\Powerpoint\lean\pptc`."

**4. THE toolkit authorization (turn [87]) — most important user decision in the transcript.** After asking "Why focus on the totally real nonic?" and getting the answer that it is the first natural case surviving octics, the user wrote:

> "Ok, go ahead and work on the nonic then. (there may be useful notes in `C:\dev\Powerpoint\lean\pptc\notes`, btw. **this contains the true full toolset, and you may use the full toolset that is present in this repo**."

Two consequences the notes depend on: (a) every result after turn [91] uses the full `Pptc/Defs.lean` toolkit, not the MathOverflow operations; (b) the *original* MO question remains a separate, stricter target. Late in the session the user still expected any delivery to distinguish the two. The agent's own framing at [88]: "I'll keep results for the full toolset separate from claims about the MathOverflow question."

**5. The relevance test adopted after the pasted review (turns [73]–[80]).** The user pasted a critique from another agent: "It kind of seems like all the progress has been in ways that don't actually get us closer to the ultimate goal." The agent agreed and recorded two specific corrections (see §5), and adopted an explicit relevance test: judge an approach by whether it **acquires an actual missing root with the permitted operations**. Everything labelled "diagnostic" in the notes descends from this.

**6. "Are these actually useful?" (turns [141]–[142]) — a second, sharper pushback, transcript-only.** After the `nonic-levels` write-up the user asked: "are these actually useful? reductions to something that may be equally as hard? just want to make sure." The agent's answer is a concession worth preserving verbatim in substance: *the smooth cubic crossing could be just as hard as the original nonic; I have not found a reason it should be easier; the four shifted equations can be solved while the target stays completely independent; I would count those as diagnostic results, not evidence that we are close to a solution.* **This concession is not in `nonic-levels.md` and not in `HANDOFF.md`.** It directly motivated the pivot to the $A_9$ benchmark at turn [143], which produced the one unambiguous positive result of the session.

**7. The budget-allocation decision (turns [171]–[176]) — the session's decisive direction change.** "should we still be using all of our budget to look at nonics? do you think this will give us insight into solving the full problem?" Answer: **No.** Stated reasons: the two-square argument "depends on matching degrees in a way that breaks above degree ten", and the offset construction "uses extra tools outside the original question." The agent then committed: "I'll prioritize methods that address arbitrary degrees from here, returning to nonics only when they provide a meaningful test of a general approach." `HANDOFF.md` reflects this as the top entry, but the *reason* (degree-matching breakdown above 10) is transcript-only and is the actionable part.

**8. Near-miss detail not in the notes (turn [135]).** For the two-ordinary-Bézier level construction the shift test finds **four real shifts for $q_3$ and eight for the $\mathrm{PSL}_2(8)$ example — and neither list contains zero.** That is exactly why those constructions "miss the requested roots" and why §5/§6 of `nonic-levels.md` had to be introduced. The counts are nowhere in `nonic-levels.md`.

**9. Origin of the missing primitive (turns [130]–[132]).** The plane-cubic-through-nine-conjugate-points idea, reduced by a quartic to an exact test for the two-Bézier construction in a **fixed** parameter, with the residual error being "a single constant under a square root." This is the direct ancestor of the $y=\sqrt{x^3+x^2+\epsilon}$ gap and explains why the agent judged it "the most promising next target". Not in the notes as provenance.

**10. Late-session breakthrough attempt, unfinished at message [180] — no output file exists.** Turns [178]–[180], the last three messages of the session:

- [179] "I found a way to keep the auxiliary polynomial sparse as its degree grows. For a fixed target, the candidate has the form $F(t,t^N)$ with $F$ fixed" — i.e. sparse, not literally trinomial, but with *fixed coefficients* as the exponent grows.
- [180] "I found a way to force the full symmetric group using three primes. One prime gives a cycle covering nearly all the roots, another rules out small factors, and the third gives a transposition. This would keep the nonzero coefficients fixed while the exponents grow and retain the original target in the last trinomial step. I'll verify the local arguments and test an explicit example."

**This is the most important transcript-only open thread**: a candidate route that would (i) keep coefficient complexity bounded while degrees go to infinity, (ii) force $S_n$ unconditionally by a three-prime Frobenius argument, and (iii) keep the target alive into the final trinomial step. The session ends mid-verification; nothing was written down. Contrast with `sparse-degrees.md`, which chooses *one auxiliary per degree* and leaves coefficient reachability open.

**11. Explicit self-assessment rules the agent committed to (turns [142], [167], [172], [176]).** Three are quotable and should govern future work:

- "I'd judge the next approach by whether it gets an actual missing root using the permitted operations."
- "That could still be difficult, so I wouldn't interpret this as being one-third of the way to a proof."
- "The missing step is obtaining those auxiliary roots using the permitted operations. That remains substantial, and I wouldn't characterize this as a solution."

**12. Bookkeeping numbers appearing only in the transcript.** The $A_9$ search "examined about 1.98 billion candidates" (matches `a9.md`'s 1,978,955,449); the offset matrix was first built with **816 columns, rank 815** before being upgraded to **888** (turn [115]–[116]) — the transcript records the failed intermediate, the notes only the final. The `check_translation.py` "column count first tried" is thus 816.

---

## 4. Ruled-Out Mechanisms & Exact Scopes

Recorded with the *precise* hypothesis, because several of these have been mis-quoted as broader than they are.

**4.1 No B5 crossing after a single fractional-linear reparametrisation, for a whole congruence class.**
`offset-nonics` §5. Hypotheses: (i) a **single** Möbius transformation of the nine given roots; (ii) an arbitrary freely chosen tenth entry; (iii) any monic rational nonic $\equiv f_* \pmod{31}$ with nine distinct real roots; (iv) B5 allowing affine transformation of both curves and transfer of terms of degree $\le 1$ in $t^2$. Conclusion: impossible, by $\gcd(M,I^{31}-I)=1$ with $M$ of degree 78. **Not ruled out:** general higher-degree polynomial changes of generator; different rational graphs not reachable by affine maps; algebraic-coefficient graphs. `[PROVED]` in scope, `[VERIFIED]`.

**4.2 The offset family is genuinely outside B5.** The infinite family of §4 of `offset-nonics` satisfies neither B5 nor any of its fractional-linear changes of parameter. Scope: "the given generator and transformations applied simultaneously to its nine conjugates." `[PROVED]`.

**4.3 $A_9$ is out of reach of the earlier six Voight fields plus solvable and $\le8$-degree towers.** Group-theoretic: $S_9 \times S_9 \not\twoheadrightarrow A_9$; $\le 8$-degree kernels lie in products of $S_8$'s; $|A_9|>|S_8|$. Scope: those specific six fields, plus solvable steps, plus bounded-degree steps through degree 8, plus normal closures and composita. `[PROVED]`.

**4.4 Four of the eight levels cannot recover the target.** `nonic-levels` §3–4: the degree-72 splitting field can be made disjoint from the normal closure of $K$; a normal closure of a tower using only solvable operations and roots through degree 8 has a filtration with solvable or $S_8$-subgroup sections, excluding $A_9$. So arithmetic on those roots alone gives nothing about the target. This is the mechanism-level reason the level construction is **not** a solution. `[PROVED]`.

**4.5 No direct four-trace reduction in a totally real nonic.** `real-octics` §5: a totally real irreducible nonic has positive definite trace form, so $p_2(z)=\operatorname{Tr}(z^2)=0$ is impossible for $z\ne0$. Hence $p_1=p_2=p_3=p_4=0$ cannot hold inside the degree-9 algebra itself; the reduction must pass to a degree-18 algebra (2 real + 8 nonreal pairs), where the six-trace method gives vanishing through power 16 only. **The gap for that strategy is exactly coefficients of $X^{11}$ down to $X^2$.** `[PROVED]` as an obstruction to that route.

**4.6 A split conic cannot serve the offset construction.** `offset-nonics` §1: in the irreducible nonic case each line of a degenerate conic contributes degree $\le 5$, so ten crossings are impossible. `[PROVED]`.

**4.7 The translated-offset determinant is not an octic in disguise.** `translated-offset` §6: generic degree in the projective parameter $\ge 2430$ (from $d\ge634$, $W=1638$). This kills the "just take an octic root of it" route. `[PROVED]` + `[VERIFIED]`.

**4.8 A rational quintic graph is not implied by reachability.** `nonic-b5` §1: "The restriction to a rational quintic graph is essential. A point with arbitrary reachable coefficients need not provide such a graph." So the B5 route cannot be relaxed to "solve $(\ast)$ over $P$". `[PROVED]` as a statement about the construction, not about $P$.

**4.9 Local solubility is not the obstruction.** `nonic-b5`: $V_A$ has smooth $\mathbb Q_v$-points at every place, including wildly ramified ones, and $\mathrm{Br}(X)/\operatorname{im}\mathrm{Br}(\mathbb Q)=0$. So **no local or Brauer-type obstruction exists** for the B5 system of any degree-9 field. Any negative answer must come from elsewhere. `[PROVED]` + `[VERIFIED]`.

**4.10 Non-monotonicity of the target, for the level construction.** `nonic-levels` §5: the four constructible nonics share the target's **first eight power sums** and are on the *same* polynomial map, yet cannot yield the target. Therefore "matching moments" or "same map" is not sufficient evidence of progress. `[PROVED]`.

---

## 5. Retractions / Corrections & Caveats

**5.1 Correction accepted from an external review (turn [74], [80]).** The `arbitrary-traces` qualitative result holds **using real radicals alone**, i.e. already over $L$, which is not real closed. This was an overstatement in the earlier note and was corrected at the top of `arbitrary-traces.md`. Consequence: fixed-$k$ vanishing over $L$ is *not* evidence about real closedness.

**5.2 Dimension typo in `local-traces.md`** — corrected (recorded in `HANDOFF.md`; the correction itself is a transcript artifact).

**5.3 First group drop $\ne$ first acquisition of a root.** The claim that the first tower step changing the target's Galois group must produce a target root is **false**; a first intersection can give a degree-six field fixed by a dihedral subgroup of $A_5$ while all five target roots remain one orbit. Recorded in `decisive-curves.md`; stated in turns [74], [80].

**5.4 A sign-free point on the decisive curve is insufficient.** A point on the labelled pair curve must additionally satisfy the real-root condition that recovers the target; the five roots of the degree-45 pair-sum resolvent can represent overlapping pairs, so a candidate must also pass the quadratic-product identity (turn [78]). This killed a proposed search.

**5.5 Reconciliation, not contradiction: $e_1=c(e_3+3c)$ vs $e_1-c(e_3+3ce_5)$.** `offset-nonics` (2) is stated for monic $F$; `translated-offset`'s $L(N)$ must allow a **nonmonic** $N$ of degree $\le 10$, so the third term becomes $3c\,e_5$. They agree when $e_5=1$. Any implementation of the checker should use the `translated-offset` form when $N$ may be nonmonic.

**5.6 Search completeness.** `a9.md`: "There is no completeness claim about the search." Float estimates used for discovery only; the certificate is the integer identity. `voight-nonics`: "There is no uniform bound here on how far one must search, or a proof of existence outside this range."

**5.7 Optimality.** `a9.md`: "I make no claim that the tabulated minimum is proved optimal." The field is 9T33 in Klüners–Malle; the note does not assert minimality.

**5.8 What is Lean, and what is not.** Nothing in this session is Lean-formalized. `nonic-b5` §6: "The geometry is a proof for review, not a Lean proof." `offset-nonics`: "The arguments about the toolkit, field extensions, density and reduction are mathematical proofs for review. No Lean formalization is claimed." `translated-offset`: "It does not certify the geometric arguments or infer accessibility of arbitrary real roots of the determinant." `real-octics`: "The script does not verify the geometric arguments."

**5.9 Explicit negative self-assessments to preserve.**
- `nonic-levels` §0: "Neither conclusion resolves the nonic problem or the original MathOverflow question." §6: "Passing to the singular limit, or taking the accessible roots at the other levels, does not justify it."
- `real-octics` §0: "This note does not resolve real closedness." §5: the bounded-degree operations "cannot finish the full problem on their own."
- `quartic-descent` §0: "It does not yet give a trinomial."
- `voight-nonics` §0: "It does not establish the claim with the MathOverflow operations and octics alone. Nor does it establish that every totally real nonic is reachable."
- `offset-nonics` §6: "Nothing here implies closure under all real nonics or a solution with trinomials and octics alone."
- Transcript [142], [167], [176]: the reductions "may be equally hard"; "I wouldn't interpret this as being one-third of the way to a proof"; "I wouldn't characterize this as a solution."

**5.10 Cross-reference caveat for the `nonic-levels` theorem.** The theorem is stated for *any* totally real degree-9 $K$ but its proof of uniformity (§4) uses Hilbert irreducibility *with real approximation* on top of an open region certified numerically for two specific inputs. It is a `[CONDITIONAL]`/`[REVIEW]` uniformity claim, not a uniform construction; the *values* $r_i$ depend on $h,c$ and are only guaranteed to exist in an open set.

**5.11 Cross-reference caveat for `nonic-b5` §6.** The complex-analytic geometry (klt by general linear sections, Brauer vanishing by quasi-projective Lefschetz) is written to be checkable but is the least independently-audited part of that note. The **local theorem is separate and unconditional**; the Colliot–Thélène implication depends on §6.

---

## 6. Open Questions & Concrete Next Steps

Ordered by how much of the session's structure each would unlock. Each is phrased as a decision-relevant question with the exact object attached.

**6.1 The B5 global point (highest leverage for the MO question).** Produce a nonzero rational point on

$$V_A=\{p_1=p_3=p_5=0\}\subset\mathbb P(K\times\mathbb Q),\qquad \operatorname{Tr}(u^3)=(\operatorname{Tr}u)^3,\ \operatorname{Tr}(u^5)=(\operatorname{Tr}u)^5,$$

for the $q_3$ nonic — or prove one cannot exist. Local solubility and trivial Brauer obstruction are already established, so any obstruction is global and non-Brauer. `[OPEN]`. A weaker but equally decisive target: show that *some* reachable algebraic solution still yields a rational quintic graph (i.e. relax "rational coefficients" to "coefficients with rational symmetric functions" and prove the graph is defined over $\mathbb Q$).

**6.2 The smooth cubic crossing.** Perform, with actual toolkit primitives, one crossing of a cubic Bézier with

$$y=\sqrt{x^3+x^2+\epsilon},\qquad 0<|\epsilon|<\eta,\ \epsilon\in\mathbb Q(\epsilon)\text{ with }\epsilon+\tfrac{2}{27}\text{ a square in }\mathbb Q(h).$$

The $\epsilon=0$ case is a legal Bézier $(m^2-1,\,m(m^2-1))$; any limiting or singular-limit passage is explicitly not a proof. Sub-questions: (a) is there a toolkit primitive whose real image covers this graph? (b) can the *same* octic $F$ be chosen so that a truncated Bézier approximates the branch and then a rational arc operation corrects the residual constant? `[OPEN]` — the agent called this "the most promising next target I found".

**6.3 The translated-offset scalar.** For a target nonic, find $u\in P$ with $\mathcal D(f_u)=0$ and $r>0$, where $f_u$ is the monic normalization of $(1+ut)^9f(t/(1+ut))$ and $\mathcal D$ is the 888-row determinant of weight 1638. Known: a locally unique real $u$ exists (transversality), and generic degree in $u$ is $\ge 2430$. Needed: one arithmetic or geometric input that makes that root accessible. Useful sub-question: compute the *actual* degree in $u$ for the specific $q_3$ input — if it is small (say $\le 8$), the octic operation closes the argument outright. `[OPEN]`

**6.4 Recover the missing productive thread from turns [178]–[180].** Formalize and test the claim that a fixed-coefficient sparse auxiliary $F(t,t^N)$ can be forced to have Galois group $S_n$ by three primes (a near-full cycle; a small-factor exclusion; a transposition), with the target surviving into the final trinomial step. This is the only late-session idea that is simultaneously all-degree, coefficient-bounded, and target-preserving, and it was never written down. `[OPEN]` — first action: re-derive the three-prime argument and check it on one explicit small instance.

**6.5 One totally real $A_9$ or $S_9$ splitting field via $M_8$ alone.** I.e. an actual special imprimitive trinomial over *reachable* coefficients. This is the cleanest falsifiable target: it would either give a genuine unconditional positive step for the octic variant, or produce the first real evidence that $M_8$ misses a totally real nonic. `[OPEN]`

**6.6 Uniform generation of the Voight certificates.** Six of six primitive nonics in Voight's table admitted rational B5 generators; a seventh independent example ($A_9$) did too. Question: is the set of degree-9 fields admitting a rational B5 generator *open and dense* in a natural real/adelic topology? If so, a uniformity argument via Hilbert irreducibility may be within reach; if not, the seven successes are misleading. `[OPEN]`

**6.7 Close the six-trace gap in degree 18.** `real-octics` + `quartic-descent` give $X^{18}+a_{11}X^{11}+\cdots$. The remaining work is removing $X^{11},\dots,X^2$ (ten coefficients). Concrete sub-question: does the seventh trace in the degree-18 algebra admit a $(2,2,3,3)$ system with a *reachable* real point, using the two extra real slots as padding? `[OPEN]`

**6.8 Audit list, in priority order.**
1. `nonic-b5` §6 — klt via inversion of adjunction (four singularity cases) and the quasi-projective Lefschetz Brauer argument. This is the only link between an unconditional local theorem and a headline conditional statement.
2. `translated-offset` §4 — the length computation $25200$, $12096$, division by 8, and the mod-31 infinity block. Weight 1638 is load-bearing for §6's 2430.
3. `quartic-descent` §1 — the complex approximation lemma, especially the isotropic 3-space existence and the real ellipse deformation.
4. `real-octics` §1–3 — the tangent deformation imposing $\{1,P,Y,P^2,PY,Y^2\}$ independent, and the rank-four split member from a signature $(2,2)$ pencil.
5. `offset-nonics` §4 — the rank-8 map and the $8941856672986214552640000$ determinant; and the `816 → 888` column upgrade recorded only in the transcript.
6. `nonic-levels` §4 — Hilbert irreducibility with real approximation in the twisted family; the uniformity claim is the weakest link in that theorem.

**6.9 Method-level lesson to carry forward.** Three separate times the session's "progress" was a reduction whose difficulty was unestablished, and each time the user's question forced a reclassification to "diagnostic". The durable rule extracted at turn [142] and honoured afterwards: **an approach counts only if it acquires an actual missing root with the permitted operations.** Any future digest should tag results against that test explicitly rather than by novelty.

---

### Companion artifacts (for the record)

| file | content |
|---|---|
| `a9.md`, `check_a9.py`, `a9-drawings.txt` | $A_9$ construction, exact identity, nine isolating intervals, controls |
| `nonic-b5.md`, `check_b5_local.py`, `b5-fields.jsonl`, `b5-certs.jsonl`, `b5-generate.gp` | local theorem, 6,302 certificates, PARI generation |
| `nonic-levels.md`, `check_nonic_levels.py` | eight levels, degree-72 group, octic normalization |
| `voight-nonics.md`, `check_voight.py`, `nonic-controls.txt` | six $S_9$ fields, 54 embeddings |
| `real-octics.md`, `check_octics.py` | four vanishing traces, degree $\le 8$ |
| `quartic-descent.md`, `check_six_traces.py` | six vanishing traces with real quartics |
| `offset-nonics.md`, `check_offset.py` | offset + conic, sextic/cubic inverse, B5 exclusion |
| `translated-offset.md`, `check_translation.py`, `check_pole.py` | the 888×888 determinant, weight 1638, degree $\ge 2430$ |
