# Lead C: the smooth cubic $dy^2=x^3+x^2+\epsilon$ against drawable genus-1 curves

IDEAS Lead C, Front 1 (`ledger/FRONTS/totally-real-nonics.md`). 2026-12-14, Claude Code (Opus 5.5).
Backend: Wolfram for every number (`scripts/C_smooth_cubic.wl`). Labels: `[exact]`, `[proof-review]`,
`[count]` (Jacobian rank at a random point), `[Heuristic]`.

**Question** (`nonic-levels.md` §5–§6). Every totally real nonic field reduces to one crossing of a
cubic Bézier $B$ with $E_\epsilon: dy^2=x^3+x^2+\epsilon$. Here $d>0$, $|\epsilon|$ is small with
either sign available, and all data lie in a totally real solvable octic field $F$. $E_\epsilon$ is
not drawable. Can a drawable genus-1 curve, such as an ellipse offset, stand in for it?

**Verdict.** Partly yes, but the step that is left is not new.
1. *Abstractly yes, for $\epsilon<0$ only.* There $E_\epsilon$ is $F$-isomorphic to an ellipse offset
   whose axis ratio solves a sextic over $F$. For $\epsilon>0$ no ellipse offset is isomorphic to it,
   even over $\mathbb R$. The reduction lets us choose $\epsilon<0$.
2. *As embedded curves, no.* An isomorphism of curves does not extend to the plane. It carries the
   nine target points $D=B\cap E_\epsilon$ to nine conjugate points of the offset $O$, but $B$ does
   not come along. What is left is to find a **drawable partner through nine conjugate points of $O$**.
   That is exactly the open problem of `D3.md` §5 (R5 and its partner condition). Lead C is a special
   case of it and has no forcing mechanism of its own.

Lead C is therefore **closed as subsumed by D3 §5**. The counts in §3 are the new information.

## 1. Isomorphism classes `[exact]`

- **Ellipse offsets.** Take the ellipse $(A\cos\theta,B\sin\theta)$ with $B=1$ and $A=a$, and set
  $t=\tan(\theta/2)$. For every $d$, the offset at $d$ is birational to
  $w^2=q(t)=t^4+(4a^2-2)t^2+1$, since the unit normal needs only $\sqrt{\text{speed}^2}$. So the
  offset distance does not change the curve; it changes only the embedding.
  - $j(O_a)=256(\lambda^2-\lambda+1)^3/(\lambda^2(\lambda-1)^2)$ with $\lambda=a^2$, the Legendre
    $j$-invariant.
  - $J=-64(a^2-2)(a^2+1)(2a^2-1)$.
  - $q>0$ on $\mathbb R$, so $O(\mathbb R)$ has two components. $j$ covers $[1728,\infty)$, with
    minimum $1728$ at $a^2=\tfrac12$.
  - $a^2=0.36$ and $a^2=0.64$ give the same $j=2198.22$ with opposite signs of $J$. Since the
    Jacobian is $Y^2=X^3-27IX-27J$, both real forms (signs of $a_6$) occur. This is the same as
    D3's parabola-layer curve $D_b$.
- **The target.** $j(E_\epsilon)=-256/(\epsilon(4+27\epsilon))=-64/\epsilon+432+O(\epsilon)$, and
  $\operatorname{disc}(x^3+x^2+\epsilon)=-\epsilon(4+27\epsilon)$.
  - $\epsilon\in(-4/27,0)$: three real roots, two components, $j>1728$. The depressed form has
    $a_6=2/27+\epsilon>0$ for small $|\epsilon|$, which matches the branch $a^2<\tfrac12$
    ($-27J>0$).
  - $\epsilon>0$: one real root, one component, $j<0$. **No ellipse offset matches, even over
    $\mathbb R$.** The same holds for D3's $D_b$, which also has $j\ge1728$.
- **Over $F$** `[proof-review]`, by D3 §3's argument. Both curves have $F$-points ($t=0$ on $O$; the
  point at infinity on $E_\epsilon$). Also $F^\times/F^{\times2}=\{\pm1\}$. So equal $j$ and equal
  real form give an $F$-isomorphism $\iota:E_\epsilon\to O_a$. It is built from a real root $a^2$ of
  the sextic $j_{\rm Leg}(a^2)=j(E_\epsilon)$, together with Nagell reduction, a positive square root
  and a translation. All of these are $F$-operations, and $F\subset P$ since $P$ is closed under
  degree $\le 8$.

## 2. Why the isomorphism does not finish the job `[proof-review]`

$\iota(D)$ is nine conjugate $K_F$-points on $O_{a,d}$ (any $d$), and the toolkit can draw $O_{a,d}$.
To read a point of $\iota(D)$ we still need a second drawable curve $C$ through all nine. A drawable
curve over $F$ through one conjugate passes through all of them, and `restrict` then isolates one
crossing. $B$ cannot serve as $C$, because $\iota$ is a map of curves, not of planes. Mapping $B$
along with the points requires an extension of $\iota$ to the plane whose restriction to $B$ is again
a cubic Bézier. Mod the nonic, that is the partner condition below and nothing more. The available
freedom is:

- $d$, the offset distance (1 parameter, keeping the abstract curve);
- translation by $T\in O(F)$, which is dense in $O(\mathbb R)$ (1 parameter);
- discrete choices: $[-1]$, the branch of the sextic, and $nD_1+T$ in place of $D_1$.

The joint affine maps of $O$ and $C$ add nothing, because every partner family below is
affine-invariant.

## 3. Partner counts

Here "codim" means the codimension, among 9-point configurations, of "the nine points lie on one
member of the family". A count below 2 would leave a curve of solutions in the $(T,d)$-plane for a
fixed generator.

| Partner family | Members (as sets) | Codim for 9 points | vs 2 free $(T,d)$ | Linear in partner? |
|---|---|---|---|---|
| Conic | 5 | 4 | short by 2 | yes |
| Affine image of a $P$-quartic graph | 6 `[Heuristic]` | 3 | short by 1 | linear after fixing 1 direction |
| Cubic Bézier | 6 `[count]`: rank 15 of 18 | **3** | short by 1 | no |
| Affine image of an ellipse offset | 8 `[count]`: rank 17 of 18 | **1** | 1-dim solution curve $\Sigma_\tau$ | no |
| Affine image of an offset Bézier | 9 `[Heuristic]` | 0 | 2-dim, finite partner fibres | no |

- **The short rows** need the generator $\tau$ of $K$ to move, as in D3 §4. That gives a hypersurface
  in $\tau$-space whose degree comes through the level octic, the $j$-sextic and $\iota$. There is
  no sequential structure.
- **Ellipse-offset partner.** $O_{a,d}$ is itself a member through all nine points. A second member
  is needed, which means a second ellipse offset meeting $O$ at the nine points. That partner is an
  octic with an $8\times8$ incidence, so $\Sigma_\tau$ has very high degree.
- **The 0-codim rows** need an $F$-rational point in a 0-dimensional scheme of high degree.

None of these has one of PLAYBOOK §1's forcing mechanisms. The only linear partner families are the
conic and the quartic graph, and they are the most over-determined. This is the "linear support"
shape that cost H1's families their conditions `[Heuristic]`.

## 4. What would change the verdict

- A drawable genus-1 curve whose **plane embedding** is cubic. There is none: the only
  $P$-constructible plane cubics are rational (D3 §6).
- A partner family that is linear in its parameters and has at least 7 effective members, which
  would make "nine conjugates on it" a linear-algebra condition with at most 2 conditions. The
  toolkit's linear families are $\mathbb{Q}$-graphs of degree $\le 6$ (rational coefficients, so no
  $F$-freedom), $P$-quartic graphs (5) and conics (5). None is large enough.
- A low-gonality (at most 8) component of $\Sigma_\tau$ (Theorem G). It has not been computed; it
  needs homotopy continuation, as in D3 §6.

## 5. Reproduction

`notes/algebraic/scripts/C_smooth_cubic.wl` has blocks 1–4 for §1 and §3 (Wolfram). The output
values are quoted inline above.
