# What sections can detect on the offset curves

2026-12-29 UTC · Codex · Front 4 · [proof-review] except §4 as marked

## 1. The test

[Global factors §8.4](Wall-Global-Factors.md) reduces acquisition in full
$P$ to one affine point of (11) over $\mathbb Q$, or in the odd case
one affine point of (13) over an eligible real cyclic field $J$ with
coordinate degree at least $2(n+1)$. The proper models have two
rational points at infinity. Consider **finite étale descent** over the
specified number field, allowing nonabelian groups and covers ramified
at infinity.

Could local points surviving any requested finite list suffice? A
positive answer for (11) would give all the desired roots. A negative
test must exhibit genuine failures of affine existence **within this
family** while allowing arbitrarily many covers. We vary the permitted
positive multiplier and keep the other data fixed. No instance search
is needed.

## 2. Most multipliers fail over any fixed finite list of fields

Use $b$ for the multiplier denoted $M$ in §8.4, to distinguish it
from the trinomial field. Write $L=1+\delta Z^2$. Both curves have form
\[
             W^2=L^d H(b/L)
\]
with $d$ even. For (11) take $(d,H)=(nk,R_0)$ and for (13) take
$(n+1,D)$. Fix the admissible generator, tests and $\delta$, with
$n\ge11$. Any positive integer multiple of $\delta^3$ works as a
parameter in the reduction. In (13) increasing these valuations keeps
the same local tests and $D(b)>0$.

**Proposition [proof-review].** Fix any finite list of totally real
number fields, possibly just $\mathbb Q$. Among the admissible
$b\le X$, at most $O(\sqrt X)$ give even one affine point over any
field on the list. The constant depends on the fixed data and fields.

Indeed, an affine point over $F$ gives
\[
            u=b/L(z)\ne0,\qquad v=w/L(z)^{d/2},\qquad v^2=H(u).
\]
There is no zero of $L$ in $F$. This last curve is **independent of**
$b$ and has smooth projective genus $\lfloor(\deg H-1)/2\rfloor\ge2$
by squarefreeness. [Faltings' theorem](https://antsmath.org/ANTSVIII/files/elkies.pdf#page=1)
gives only finitely many $u$ over $F$. For each such $u$ we need
\[
                       z^2=\frac b{\delta u}-\frac1\delta .
\]
Only totally positive $u$ occur. A fixed integer clears denominators
of the right side for every integral $b$, so all $z$ lie in a fixed
fractional ideal. In the real embeddings these $z$ lie within bounded
distance of finitely many segments parametrized by
$(\pm\sqrt{b}/\sqrt{\delta\,\sigma(u)})_\sigma$ for $0\le b\le X$.
Indeed $|\sqrt{x-y}-\sqrt{x}|\le\sqrt y$ for $x\ge y\ge0$.
The ideal embeds as a lattice, so covering each segment with
$O(1+\sqrt X)$ balls of fixed radius gives the assertion. Each $z$
determines $b$.

This does not rule out one good choice per input, varying the
generator, or a field depending on $b$. The bound is ineffective.

## 3. Every finite list of tests still passes

**Lemma [proof-review].** Let $C/F$ be a smooth projective geometrically
integral curve over a number field with an $F$-point $O$, and let
$U$ be the complement of a finite set containing $O$. For every finite
list of torsors on $U$ under finite étale $F$-groups, there is one
adelic point of $U$ surviving them all. At any fixed finite list of
places its local points can be taken arbitrarily close to $O$. The
adelic point may depend on the list of torsors.

Take their product torsor $Y$ under $G$. Use a local parameter $t$ at
$O$ and make the auxiliary change $s^e=t$, where $e$ is divisible by
all geometric ramification indices of $Y$ there. The normalized base
has a smooth rational point $O'$ above $O$ with uniformizer $s$
(the equation is Eisenstein locally). By
[Abhyankar's lemma](https://stacks.math.columbia.edu/tag/0EXT) the
normalized pullback of $Y$ is finite étale near $O'$ since the residue
characteristic at this point of the curve is zero. The group action
extends by normalization and the torsor identity extends over $O'$
by finite étaleness. Let $T$ be the fibre torsor there.

Twist by $T$, i.e. use the scheme of equivariant isomorphisms from
$T$ to the torsor. It has a rational point above $O'$ given by the
identity. Use the component through that smooth point. It is
geometrically integral because the unique geometric component through
the point is Galois invariant. On a nonempty open it maps to the
twist of the **original** $Y$ over $U$. Over every completion we can
move off the boundary near the smooth point. At almost all finite
places we can choose integral points of that open by good reduction,
the Weil bound for curves after deleting finitely many points, and
Hensel lifting. Their images give the required adele and simultaneous
twists. This argument uses the auxiliary change to prove local
solubility only.

For (13) choose $J$ of degree at least $2(n+1)$. At a completely
split prime, require all the local $z$ values to be distinct. This
is possible because the local choices vary independently through
infinitely many values near infinity. Thus even this local analogue
of primitivity can be imposed. **No positive separation is fixed**
as the list grows.

Combining §§2–3, a density-one set of permitted multipliers has no
affine point over the fixed fields, yet passes every requested finite
list, even chosen after seeing $b$. This is stronger here than
everywhere local solubility. It does not concern a fixed adele passing
all torsors, all twists of a prescribed kind, or tests with fixed
bounds on denominators. It is independent of the new Lean claims.

## 4. What the section claim would change

[The proper statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L29493-L29501)
concerns number fields and sections of the full arithmetic fundamental
group of a proper curve of genus at least two.
[The open statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L35066-L35083)
expressly allows cuspidal sections. The two points at infinity already
give sections of the proper curve. Passing to the open curve still
requires a **noncuspidal** section. These statements do not assert
that one exists over a chosen field or apply directly over
$\mathbb Q^{\rm solv}$, $P_{\rm Alg}$, $M_8$ or $M$.

**Conditional use [conditional on the classical section conjecture,
proof-review].** Fix $F$, $b$ and a compact closed restriction on the
local coordinates at finitely many finite places of the proper model.
At one place require $z$ finite and $|z|_v\le B$. For (13), at a
split prime require at least $2(n+1)$ bounded coordinates pairwise
separated by a fixed positive $p$-adic distance. Then **either** an
$F$-point meeting the restrictions exists **or** some finite list
of torsors on the proper curve rules them out.

Indeed the modified adelic space of the proper curve is compact, and
each finite descent condition is closed. For a given torsor only
finitely many twists can lift everywhere, since possible fibre classes
are unramified outside a fixed finite set by properness and spreading
out, then use Hermite–Minkowski. Each twist has compact adelic image.
Hence surviving all finite lists with the same restrictions gives one
tuple surviving every finite descent. By [Harari–Stix](https://arxiv.org/abs/1005.1302)
as summarized in [Betts–Stix, pp. 1–2](https://arxiv.org/pdf/2204.13674#page=2),
this tuple comes from a Selmer section. The proper section conjecture
makes it a global point, with the specified finite localizations.
Distinct values in the split factors certify the lower bound on
coordinate degree. No effective bound on the needed torsors follows.

**Unconditional distinction [proof-review].** Betts–Stix Theorem B
already makes the projection of the full finite descent locus to
each finite place **finite** here, since the fields are totally real.
A sufficiently small punctured neighborhood of either infinity
therefore excludes that projection, while §3 passes each finite list
arbitrarily close to infinity. This is the precise loss in letting the
local witnesses change with the tests. The open problem remains to
supply one point for a suitable preparation, or to keep the local
bounds and field fixed while meeting arbitrarily many tests.
