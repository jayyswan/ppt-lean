# Crossing test for the level-13 pencil

2026-12-28 UTC · Codex · beyond octics · full $P$

**Test before computation.** For arbitrary real $j\in P$, use the pencil
$F_j=A B^3-jt=C S^2-(j-1728)t$ of
[Level 13 landing §1](Level13-landing.md). Try to obtain a real level
parameter without removing seven coefficients. The cubic Bézier
against a quintic or sextic gives $H(U(t))=V(t)$ with $U$ monic
cubic, $V$ at most quadratic. For a quintic outer graph multiply
$F_j$ by a free linear factor, so the entire moving term is absorbed
by $V$. The top two coefficients force the quadratic and linear
terms of $U$, after translating its constant to zero. For a sextic
outer graph four spares are possible. Check whether the factor
can be chosen so the composition persists as $j$ varies. Also try
a change to a modular coordinate in which the input is sparse.
Success needs a real branch, legal graph settings, and a way to
recover a kernel from the crossing. If the residual coefficient
equations already generate the unit ideal, abandon that particular
coordinate. A failure on the direct pencil does not address other
coordinates or the general degree-fourteen question. One hour of
compute for proof checks.

## Outcome [exact, proof-review]

The two quintic attempts fail. For a monic degree-15 candidate
$R=(t-z)F_j$ write $U=t^3+a t^2+b t$ and $R_i=[t^i]R$.
Comparing the highest terms forces
\[
     a=R_{14}/5,\qquad b=(R_{13}-10a^2)/5 .
\]
Subtract $U^5$ and then the unique multiple of $U^4$ killing
degree twelve. Nothing else can affect degrees eleven and ten.
For the direct pencil those coefficients, up to nonzero factors,
are
\[
 \begin{split}
  &7z^4+52z^3+182z^2+52z+182,\\
  &7z^5-3510z^4-26130z^3-94120z^2-22490z-60632.
 \end{split}
\]
Their gcd is one for every $j$. For a second coordinate use
$t=Y/X,\ J=X^{12}$ in [Sutherland's Weber table at 13](https://math.mit.edu/~drew/WeberModPolys.html).
Dividing by $X^{14}$ gives
\[
 t^{14}-Jt^{13}+13(t^{12}+t^2)+52(t^{10}+t^4)
      +78(t^8+t^6)+64t/J+1 .
\]
At $J=2$ the analogous two residuals preserve their degrees
in $z$ and are coprime. Their resultant therefore does not
vanish identically in $J$. This rules out a generic linear
spare in that coordinate, with exceptional values left open.

For a sextic outer graph on the direct pencil, a **fixed**
monic quartic spare $D$ cannot work at even two distinct $j$.
Again the top two coefficients of $D F_j$ fix the normalized
cubic $U$ independently of $j$. Subtraction would express
a nonzero multiple of $tD$ of degree five as a polynomial
in $U$ plus a polynomial of degree at most two, impossible
by degree. A quartic spare depending on $j$ is untested.

[Exact replay](scripts/level13_crossings.py) checks the two
direct factorizations, residual gcds, and a planted crossing
$t F=(t^3+2t^2+3t)^5-jt^2-t$ passing at $z=0$. These tests
only concern divisibility by the whole pencil polynomial in
the chosen coordinates and the stated spare degrees. They
leave 13-division over $P$ open.
