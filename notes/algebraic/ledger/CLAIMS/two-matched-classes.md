# Two matched classes at a centered ellipse

- **Field / scope** Real settings $K\subseteq P$, distinct positive shifts, signed sums of $(t,-b)/\sqrt{t^2+b}$, $X=t^2>0$ and a centered axis-aligned ellipse.
- **Tags** [proof-review]. [exact] four-cycle expansion in [polynomial replay](../../scripts/WALL_hidden_crossings.py). [interval] signed crossing in [circle replay](../../scripts/WALL_two_class_circle.py).
- **Source** [Hidden Crossings §§2–3,7](../../Wall-Hidden-Crossings.md).

For any represented nonidentity product class in $K(X)$ let its
graph have $v$ incident vertices and $r$ components. A single edge
is impossible. Otherwise $[K(X):K]\le v2^{v-r-2}$. A difference
coming from just two size-two classes gives degree at most eight,
including in towers with additional terms missing that difference.

For every irreducible rational quintic with at least two real
roots, every prescribed real root admits a transverse two-class
unit-circle readout with ten shifts per class over a setting
field of power-of-two degree. This uses auxiliary octics.
Independently §3.3 gives 22 specified shifts via degree at most
five and square roots for $X^5-80X^3+1024X-2$ at $0<X<1$.
The target still has degree five over the settings by local
control at 2. All weights are nonzero and the actual point
$(x,y)$ returns $X=y/(1+x)$. This uses the guarded offset
construction of [Offset Audit §1](../../Wall-Offset-Audit.md)
[proof-review]. The example tests signs and field control.
Neither construction saves square witnesses over a single
interpolating block.
