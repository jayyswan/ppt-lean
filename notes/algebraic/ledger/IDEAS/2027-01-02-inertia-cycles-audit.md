# 2027-01-02 · Front 5 · Two inertia cycles and offset comparison

[Inertia Cycles](../../Wall-Inertia-Cycles.md) [proof-review].

1. Check §2 first. The inertia element must fix all the
   first branches in the expansion, and the two valuation
   cases must retain multiplicities even with poles.
   Check the reduction at zero in the degree-12 example.
2. For §3 check the extension of the inertia action to the
   series field and arbitrary finite calculations, including
   discarding the prime-to-$r$ part of the acting element.
   There is no claim about arbitrary real solvable constants.
3. For §5 independently verify the base point calculation
   after order-$r$ subtraction and the transfer from simple
   residual **points** at the prime to distinct global
   abscissae. Check the signs of the unit normal and the
   distance derivative in §6. [Replay](../../scripts/WALL_inertia_cycles.py)
   tests the separate case $k=7$ by exact arithmetic.

**Completed in scope.** The moving full-degree cosine
proposal over abelian constants fails for prescribed
fields in general. A first algebraic specialization
can change this. The radical of §4 absorbs all the
test cycles, so further tame matching alone is **paused**.
The unsolved step is global acquisition after a
preparation depending on the input.
