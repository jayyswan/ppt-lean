# Isolated offset cycles · Drawable fields outside the full cosine criterion

- **Scope** Full $P$, fixed $b_i=1296^i$, degree $n=k2^{k-1}$.
- **Status** [proof-review], [Inertia Cycles §§5–7](../../Wall-Inertia-Cycles.md), [exact replay](../../scripts/WALL_inertia_cycles.py).

For each $k\ge13$ infinitely many totally real $S_n$
fields drawn by reciprocal offsets have both single
cycles of the [cosine exclusion](inertia-cycles.md).
At distinct sufficiently large primes isolated cycles
of lengths $2\le r\le(k+1)/2$ can be imposed together.
The proof removes an order-$r$ base point and keeps
the residual section simple. For the displayed inputs,
evaluation at the negative shifts recovers the weights
before the full norm check. The largest root needs
only the fixed parameter crop $[1/2,1]$ and two singleton
intersections after the offsets.

A separate $k=7$ replay checks all 449 coefficients,
the isolated cycles and $S_{448}$ by modular arithmetic.
The polynomial is chosen within the offset family.
This gives no algorithm for matching an arbitrary field.
